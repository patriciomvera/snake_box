import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 12416589993) (lf 50033081278475) (lf 62129454243881)) (node (node (lf 5436219409) (lf 117661569302606) (lf 5436219409) (lf 5436219409)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 63228563054643)) (node (lf 84628054252200188107210760) (lf 1499191) (lf 48934106488855) (lf 3490073)) (node (lf 2214830105) (lf 11658617006051033448476) (lf 53332555767837) (lf 3359063))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 5570256915) (lf 1753174) (lf 5570256915) (lf 5570256915)) (lf 1080961229026328744) (lf 8855446076609772716176) (lf 66528306159669)) (node (lf 7969822190145161560200) (lf 100617260679318) (lf 66526426882133) (lf 3162411)) (node (lf 123705863938193) (lf 1679561) (lf 6510338139) (lf 3440993))) (node (node (node (lf 221195) (lf 123155772080156) (lf 221195) (lf 221195)) (lf 4094009387) (lf 13758980237) (lf 62129722712109)) (node (node (lf 117110136316053) (lf 133056342933606) (lf 117110136316053) (lf 117110136316053)) (lf 102816619602099) (lf 133605361361107) (lf 1693419988130267192)) (node (lf 120407060603019) (lf 136901614297257) (lf 123709622509769) (lf 3359035)) (node (lf 30239724199943) (lf 127008023060679) (lf 15101305049) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 13960339658) (lf 1657386792527921232)) (node (lf 84023517546404981246148614) (lf 4094074931) (lf 7852466261) (lf 3195139)) (node (lf 121508719730843) (lf 103916399648939) (lf 12765570287955625001034) (lf 3342661)) (node (lf 819750800968704134) (lf 7047159881) (lf 57731273482311) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 12175328513094859710474) (lf 66528037642281)) (node (node (lf 114910844559497) (lf 128656685744206) (lf 114910844559497) (lf 114910844559497)) (lf 7583703085) (lf 123709085573321) (lf 1666395090623021106)) (node (lf 119307817394327) (lf 1396146674501828646) (lf 12617996332616565440534) (lf 3440927)) (node (lf 2214797329) (lf 103916332548252) (lf 123709890978005) (lf 3539287))) (node (node (node (lf 891803995751907463) (lf 123155503644696) (lf 891803995751907463) (lf 891803995751907463)) (lf 129205167038635) (lf 1053962173398212746) (lf 1630362445917470762)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 63228026200147) (lf 136905641320629)) (node (lf 50031738724379) (lf 3825655833) (lf 66526426882121) (lf 3522863)) (node (lf 123156108083344) (lf 1630279) (lf 6376087639) (lf 3162467))) (node (node (node (lf 5033385995) (lf 133051376877596) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 15906611405) (lf 132507057873101)) (node (node (lf 1677910035) (lf 133056611369066) (lf 1677910035) (lf 1677910035)) (lf 133603213615283) (lf 120410953375891) (lf 16712114361)) (node (lf 837755303000948874) (lf 1116994424628740264) (lf 136903762043033) (lf 3350935)) (node (lf 10846928735012546469894) (lf 118211393151111) (lf 15101206689) (lf 3375473))) (node (node (node (lf 139271) (lf 136351656640566) (lf 139271) (lf 139271)) (lf 3154468903) (lf 53331750412365) (lf 132507057856721)) (node (lf 118207768879239) (lf 4094074901) (lf 16443416787) (lf 3293443)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 121510733439179) (lf 3342663)) (node (lf 1384489) (lf 13490512009) (lf 1612345848116068390) (lf 3539321)))) (node (node (node (node (lf 188423) (lf 126453501706256) (lf 188423) (lf 188423)) (lf 58827026571307) (lf 113813212455051) (lf 136905372803303)) (node (node (lf 936845489248239752) (lf 1687630) (lf 936845489248239752) (lf 936845489248239752)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 133605898215603)) (node (lf 119307280490633) (lf 101717107957911) (lf 118211661586583) (lf 3195173)) (node (lf 6509830161) (lf 4094107681) (lf 121510733389981) (lf 3440987))) (node (node (node (lf 92919001325703) (lf 133051108442136) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 7315497035) (lf 129207851638955)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 63225475784723) (lf 63227757748243) (lf 136355885498548)) (node (lf 6107127819) (lf 8120639541) (lf 66526963769417) (lf 3309875)) (node (lf 1417385) (lf 47834057990151) (lf 778319) (lf 3424615))) (node (node (node (lf 11476885643) (lf 113261375242286) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 1695823) (lf 131957302051020)) (node (node (lf 5838675991) (lf 136355548954736) (lf 5838675991) (lf 5838675991)) (lf 133602945163411) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 981886983751221386) (lf 33539064487963) (lf 136903761928345) (lf 3506497)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 194620672491619) (lf 3539313))) (node (node (node (lf 647179) (lf 119859250413626) (lf 647179) (lf 647179)) (lf 96768768688294) (lf 62128917192783) (lf 16175145169)) (node (lf 819738705199775878) (lf 12148170901) (lf 14564368533) (lf 3482023)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 990912328639266970) (lf 3342667)) (node (lf 3288670217) (lf 15638143177) (lf 127008828350631) (lf 3359103)))) (node (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 132505178579089) (lf 1099011914909499570)) (node (lf 7969714099905612644488) (lf 101167352135846) (lf 118761685827734) (lf 3326245)) (node (lf 6509830169) (lf 175925887434784) (lf 1008927827197329564) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 102265050841116) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438154) (lf 7315628109) (lf 129758144315562)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 63225878437907) (lf 12470512453668838203410) (lf 66528306077785)) (node (lf 85232590957988797898440714) (lf 94300641405253634983526424) (lf 103972048137830297449857048) (lf 3424567)) (node (lf 1368103) (lf 12027736546106405347334) (lf 12986944728738600517712) (lf 3342697))) (node (node (node (lf 86321394720907) (lf 102266795671606) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 12322848423588720623686) (lf 1974385)) (node (node (lf 3691175943) (lf 2031736) (lf 3691175943) (lf 3691175943)) (lf 1089973376486105234) (lf 5973385299) (lf 1974497)) (node (lf 103914386186389) (lf 1414163272303001642) (lf 1794139) (lf 3195205)) (node (lf 100617059360903) (lf 5973286983) (lf 15705358563) (lf 3228021))) (node (node (node (lf 5301985287) (lf 131953878499386) (lf 5301985287) (lf 5301985287)) (lf 1450033) (lf 62128917192777) (lf 1085497268139327664)) (node (lf 963870385950048390) (lf 16443187381) (lf 9003002018649834406036) (lf 3162383)) (node (lf 270359) (lf 4094124077) (lf 1810525) (lf 3244369)) (node (lf 11879653543) (lf 1663051) (lf 127008761233574) (lf 3473791))))) (node (node (node (node (node (lf 141838208024582) (lf 95667175669776) (lf 141838208024582) (lf 141838208024582)) (lf 11879653513) (lf 58829174300683) (lf 66527500755017)) (node (node (lf 82209907429036952849055752) (lf 119860592590926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719377) (lf 123709085573325) (lf 1666395641519816786)) (node (lf 84122774184073) (lf 31339772796967) (lf 12617996333166656897094) (lf 3244315)) (node (lf 2214830097) (lf 103916399665309) (lf 53332555702301) (lf 3408215))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 981897982156300426) (lf 59930565173291)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (lf 1080961229026328720) (lf 1728595) (lf 1675403390463148084)) (node (lf 1269787) (lf 1515577) (lf 53332287348809) (lf 3244331)) (node (lf 123705863905425) (lf 1745097) (lf 6510338135) (lf 3490145))) (node (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (lf 7315234859) (lf 14832771277) (lf 62129722466349)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617462112403) (lf 120410819158163) (lf 1693419988130136120)) (node (lf 120409073885339) (lf 136901614297241) (lf 123709622509721) (lf 3391803)) (node (lf 56628540203047) (lf 118210990497927) (lf 15101305041) (lf 3309933))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349415) (lf 13960339654) (lf 1657386792527921200)) (node (lf 100615582834835) (lf 7852171315) (lf 7852499029) (lf 3227907)) (node (lf 121508719763613) (lf 103916399648923) (lf 12765570287955625000986) (lf 3162439)) (node (lf 1035923583082487942) (lf 14027399367) (lf 56631493189671) (lf 3375481)))) (node (node (node (node (lf 9799024774) (lf 117657408552976) (lf 9799024774) (lf 9799024774)) (lf 15637749897) (lf 12175328519691929477130) (lf 13282160193960348811304)) (node (node (lf 114910844690577) (lf 131955220676686) (lf 114910844690577) (lf 114910844690577)) (lf 3288670225) (lf 132505178595529) (lf 134706483716307)) (node (lf 101715094462601) (lf 1396146674501828630) (lf 119311441748167) (lf 3490079)) (node (lf 270361) (lf 103916332482716) (lf 123709890977997) (lf 3211609))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 1679437) (lf 1630362445917274154)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 63227623530515) (lf 134706483601589)) (node (lf 3959644179) (lf 8120639543) (lf 66526426882073) (lf 3211569)) (node (lf 368681) (lf 47834058006599) (lf 6376087631) (lf 3260771))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 14832738445) (lf 132507057873069)) (node (node (lf 47830433718291) (lf 136355146301546) (lf 47830433718291) (lf 47830433718291)) (lf 133602810945683) (lf 133605092909203) (lf 16712016089)) (node (lf 981870491076804746) (lf 1116994424494424216) (lf 123709622493337) (lf 3375425)) (node (lf 10847144907794660253702) (lf 127007486173319) (lf 1013430876934635680) (lf 3457393))) (node (node (node (lf 385041) (lf 1490998) (lf 385041) (lf 385041)) (lf 1360113478899417126) (lf 62127843434573) (lf 16175177937)) (node (lf 118209782161559) (lf 7852236853) (lf 14295916693) (lf 3326211)) (node (lf 8117288054694580748428) (lf 103366643826858) (lf 121510733373595) (lf 3162443)) (node (lf 3288670247) (lf 14564335817) (lf 1612345298024710182) (lf 3187075)))) (node (node (node (node (lf 319495) (lf 128652524994576) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 936845490254913676) (lf 119861129461846) (lf 936845490254913676) (lf 936845490254913676)) (lf 97318524526737) (lf 132505178595473) (lf 134156727894226)) (node (lf 119309428007061) (lf 101717107859607) (lf 118761685926086) (lf 3227941)) (node (lf 794657) (lf 4094042145) (lf 123709890928797) (lf 3490139))) (node (node (node (lf 110511187370119) (lf 136349643374616) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 5167996941) (lf 129758144512202)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 63228026183699) (lf 134706416484532)) (node (lf 6107389979) (lf 3825541145) (lf 53332287234073) (lf 3326259)) (node (lf 1482921) (lf 56630151012359) (lf 1843297) (lf 3457383))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 5436465227) (lf 131957302050988)) (node (node (lf 3691175955) (lf 1966192) (lf 3691175955) (lf 3691175955)) (lf 133603213598867) (lf 1089990970819895442) (lf 3129438)) (node (lf 1286173) (lf 33539064422427) (lf 9150593986187843240136) (lf 3522881)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 194621209362531) (lf 3391859))) (node (node (node (lf 5301985291) (lf 123157785346106) (lf 5301985291) (lf 5301985291)) (lf 11812593834) (lf 53331750412305) (lf 16175145137)) (node (lf 963853893275631750) (lf 16443154611) (lf 16443482325) (lf 3514795)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 120960977617050) (lf 3359055)) (node (lf 7046832169) (lf 14564270217) (lf 127558852821190) (lf 3383707)))) (node (node (node (node (lf 4765048839) (lf 1179664) (lf 4765048839) (lf 4765048839)) (lf 10994520702001000833034) (lf 120410416439435) (lf 1080992019110232232)) (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 123709085524113) (lf 133605831098546)) (node (lf 7969822190145161576596) (lf 101167352135830) (lf 118211594469526) (lf 3162407)) (node (lf 6509830161) (lf 175925887369248) (lf 1008927827197264028) (lf 3342685))) (node (node (node (lf 900812294115631238) (lf 113260167282716) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053944578930204810) (lf 14027432139) (lf 129207784521898)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 11289668611578937106450) (lf 120410953392339) (lf 66528305946681)) (node (lf 102814874558611) (lf 101717107974297) (lf 123709622509781) (lf 3506487)) (node (lf 30239724216359) (lf 118211393167559) (lf 12986944728738600517664) (lf 3391851))) (node (node (node (lf 95117487743115) (lf 113261912113206) (lf 95117487743115) (lf 95117487743115)) (lf 15906349229) (lf 114912858300615) (lf 62129722695761)) (node (lf 5838659591) (lf 1089973376620322962) (lf 6241820755) (lf 16644964576)) (node (lf 121506572230805) (lf 1414163272303001626) (lf 51133398278219) (lf 3227973)) (node (lf 127005875364007) (lf 7047028807) (lf 16242229475) (lf 3277173))) (node (node (node (lf 647215) (lf 133053390143546) (lf 647215) (lf 647215)) (lf 3288719405) (lf 53331750363153) (lf 1990771)) (node (lf 1253401) (lf 12685058197) (lf 1761367) (lf 3244303)) (node (lf 221207) (lf 4094124061) (lf 53332555817045) (lf 3342673)) (node (lf 12416524455) (lf 50033081294923) (lf 1908841) (lf 3506559))))) (node (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 58829979607051) (lf 66527500754985)) (node (node (lf 114908697043081) (lf 123159127523406) (lf 114908697043081) (lf 114908697043081)) (lf 7583703087) (lf 132505178595533) (lf 1666395641519816754)) (node (lf 119307280507029) (lf 31339772796951) (lf 12617996333166656897046) (lf 3359007)) (node (lf 270365) (lf 103916399599773) (lf 12839352759550854397980) (lf 3424599))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 1053955576194228362) (lf 58830516477995)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 1080961229026295952) (lf 50033618231379) (lf 1675405039931916340)) (node (lf 3959660571) (lf 3825655861) (lf 66526963769431) (lf 3309867)) (node (lf 123156108116120) (lf 1745101) (lf 6510338127) (lf 3514795))) (node (node (node (lf 614411) (lf 128653330300956) (lf 614411) (lf 614411)) (lf 4094042157) (lf 15906513101) (lf 1639370194860736556)) (node (node (lf 954862087519248530) (lf 1884262) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945179827) (lf 133604958691475) (lf 1693419987324829752)) (node (lf 120409073868947) (lf 136901614280857) (lf 136903762043081) (lf 3522875)) (node (lf 56628003266567) (lf 127007083520135) (lf 15101304993) (lf 3342701))) (node (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719403) (lf 13893189830) (lf 1657386792527724592)) (node (lf 118207768879251) (lf 4094107701) (lf 14564368595) (lf 3260675)) (node (lf 121506572181645) (lf 103916399583387) (lf 12765570287955624935450) (lf 3211591)) (node (lf 1035927981128999046) (lf 14564270279) (lf 1612345848116297798) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 120410416455883) (lf 13282196222757367775272)) (node (node (lf 792721505079361672) (lf 133054732320846) (lf 792721505079361672) (lf 792721505079361672)) (lf 7583703081) (lf 114912858284177) (lf 134706483716275)) (node (lf 119307280507017) (lf 1396146674501730326) (lf 119311441748119) (lf 3522847)) (node (lf 6509830169) (lf 103915929829532) (lf 123709890977949) (lf 3359067))) (node (node (node (lf 92918464454791) (lf 128653061865496) (lf 92918464454791) (lf 92918464454791)) (lf 102816082649227) (lf 5436448843) (lf 1630361895557480490)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 63228026216531) (lf 136905641074869)) (node (lf 6107127827) (lf 66524279136297) (lf 66526963769429) (lf 3162419)) (node (lf 434217) (lf 56630687899719) (lf 778331) (lf 3309923))) (node (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 15906480269) (lf 130307900154029)) (node (node (lf 1677910023) (lf 1917034) (lf 1677910023) (lf 1677910023)) (lf 102816619585683) (lf 133605361344659) (lf 16712016057)) (node (lf 981886983818403986) (lf 1531963) (lf 136903762026649) (lf 3440961)) (node (lf 10847144912192706764806) (lf 127008023044231) (lf 1859683) (lf 3482023))) (node (node (node (lf 647185) (lf 113262180548666) (lf 647185) (lf 647185)) (lf 97318524510375) (lf 53331750412361) (lf 16175177905)) (node (lf 118209782145171) (lf 12416622771) (lf 14832836821) (lf 3350935)) (node (lf 8117414157133615939732) (lf 103366643826842) (lf 120410684874907) (lf 3244363)) (node (lf 3825541159) (lf 15638077641) (lf 128108608643271) (lf 3219847)))) (node (node (node (node (lf 581639) (lf 131951059927056) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 120410282221707) (lf 132506789404841)) (node (node (lf 936845490254913672) (lf 123159664394326) (lf 936845490254913672) (lf 936845490254913672)) (lf 132503030849709) (lf 132506252353741) (lf 134156727894194)) (node (lf 119309428007049) (lf 100617327796375) (lf 118761685926038) (lf 3260709)) (node (lf 2214830097) (lf 3825606689) (lf 123709890863261) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 1245208) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654346) (lf 6241787981) (lf 129758144512170)) (node (node (lf 14161436819) (lf 131956428636256) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 12470404365078758055954) (lf 136355885252788)) (node (lf 50031738707987) (lf 8120639529) (lf 66526963769369) (lf 3359031)) (node (lf 1482925) (lf 56630687883271) (lf 53332555800657) (lf 3211625))) (node (node (node (lf 13624500363) (lf 136351119769646) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 5436465223) (lf 130307833036972)) (node (node (lf 5838659603) (lf 136355683172466) (lf 5838659603) (lf 5838659603)) (lf 837769598330101906) (lf 1089990970954113170) (lf 2040049)) (node (lf 51131384569883) (lf 32439015923739) (lf 9150562459341049888920) (lf 3547567)) (node (lf 100616656707719) (lf 1646665) (lf 194621209395299) (lf 3424627))) (node (node (node (lf 385031) (lf 126456320278586) (lf 385031) (lf 385031)) (lf 11812593830) (lf 62127843434513) (lf 132506789224625)) (node (lf 963870386017198226) (lf 12685090997) (lf 14832803989) (lf 3547567)) (node (lf 2214813719) (lf 1548349) (lf 120960977551514) (lf 3457359)) (node (lf 3825541129) (lf 15638012041) (lf 127558852821158) (lf 3408255)))) (node (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 10994736874783114616842) (lf 129206509461643) (lf 1117020816129196200)) (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 132506252353681) (lf 2007157)) (node (lf 7969822186296669536392) (lf 828762948696850582) (lf 1777753) (lf 3211559)) (node (lf 88521223381137) (lf 175925618933792) (lf 995415378645057692) (lf 3318163))) (node (node (node (lf 900812294652502150) (lf 117658213859356) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 14832738507) (lf 1941613)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 11289920813158069854226) (lf 133605092925651) (lf 66527500640313)) (node (lf 120407060603027) (lf 136901614297269) (lf 136903762043093) (lf 3522871)) (node (lf 56628003282983) (lf 127007486189767) (lf 12986944728738600452128) (lf 3457387))) (node (node (node (lf 112709673787531) (lf 117659958689846) (lf 112709673787531) (lf 112709673787531)) (lf 15906218125) (lf 114363102478534) (lf 62129722695729)) (node (lf 5838921751) (lf 1482805) (lf 7852433491) (lf 3162371)) (node (lf 103914386186381) (lf 1414163272302936090) (lf 51133398278171) (lf 3260741)) (node (lf 127005338427527) (lf 5973352521) (lf 16242262243) (lf 3309941))) (node (node (node (lf 9961593105863934033926) (lf 136351925076026) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 62125695688749) (lf 62128917192721) (lf 64329148555347)) (node (lf 48932092846103) (lf 16443220149) (lf 48934106587207) (lf 3490065)) (node (lf 1288081172622163990) (lf 4094074909) (lf 53332555817037) (lf 3162451)) (node (lf 11342766217) (lf 58829174317131) (lf 66528037642343) (lf 3539327))))) (node (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 12175256455500821782538) (lf 66528037642313)) (node (node (lf 114910844559501) (lf 126457662455886) (lf 114910844559501) (lf 114910844559501)) (lf 3288702993) (lf 114912858316945) (lf 1666395641519685682)) (node (lf 101715631349911) (lf 31339772698647) (lf 12617996333166656798742) (lf 3408159)) (node (lf 6509830173) (lf 103916332548268) (lf 12839366271999003951132) (lf 3490135))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 1053962173263995018) (lf 1630362445917470794)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 1080961228892078224) (lf 63227757764691) (lf 136905641320661)) (node (lf 6107144219) (lf 3825655849) (lf 53332287348761) (lf 3457327)) (node (lf 123156108116112) (lf 14228750536) (lf 794719) (lf 3539297))) (node (node (node (lf 2885902347) (lf 131951865233436) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 14027432077) (lf 1639371844329504812)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 102816485367955) (lf 133605361377491) (lf 16712114393)) (node (lf 120409073868939) (lf 136901614182553) (lf 119311441666201) (lf 3277117)) (node (lf 56628540137479) (lf 127008023109831) (lf 15101272273) (lf 3285391))) (node (node (node (lf 139275) (lf 131953610063926) (lf 139275) (lf 139275)) (lf 3288719399) (lf 1712209) (lf 1657386792259289136)) (node (lf 100615582834823) (lf 7852204085) (lf 14832804051) (lf 3285391)) (node (lf 121508719730837) (lf 102816351084699) (lf 12765570287405265141786) (lf 3293511)) (node (lf 1035927981531652230) (lf 15638012103) (lf 1612345848116297766) (lf 3449251)))) (node (node (node (node (lf 73735) (lf 123154966773776) (lf 73735) (lf 73735)) (lf 1400875) (lf 129206509478091) (lf 13282196226605859799080)) (node (node (lf 936836693155217544) (lf 136353267253326) (lf 936836693155217544) (lf 936836693155217544)) (lf 7583703057) (lf 132506252353743) (lf 134706483585203)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 119311441649815) (lf 3178789)) (node (lf 270353) (lf 4094107697) (lf 121510733455517) (lf 3391835))) (node (node (node (lf 110510650499207) (lf 131951596797976) (lf 110510650499207) (lf 110510650499207)) (lf 129205167055019) (lf 6241755211) (lf 130307900137643)) (node (node (lf 14161207443) (lf 1785946) (lf 14161207443) (lf 14161207443)) (lf 63225878454323) (lf 50033618214931) (lf 136355885498580)) (node (lf 3959644171) (lf 3825639449) (lf 53332287332377) (lf 3277107)) (node (lf 160532187676712) (lf 56630687948871) (lf 778327) (lf 3342691))) (node (node (node (lf 13624254603) (lf 100067235512366) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 8707854109071898132620) (lf 132507057627309)) (node (node (lf 3691192343) (lf 133057014022256) (lf 3691192343) (lf 3691192343)) (lf 133603213631667) (lf 981902380739747986) (lf 16711884985)) (node (lf 981886983818403978) (lf 33539064487979) (lf 123709622395033) (lf 3473729)) (node (lf 100617059377319) (lf 963883583378350214) (lf 63229100089443) (lf 3506545))) (node (node (node (lf 385035) (lf 117660227125306) (lf 385035) (lf 385035)) (lf 96768768688294) (lf 62127843434569) (lf 132507057660081)) (node (lf 118209782145159) (lf 12685058227) (lf 16443449557) (lf 3449251)) (node (lf 8117414157133615939724) (lf 103366643761306) (lf 120960977617098) (lf 3293515)) (node (lf 3825606697) (lf 14027399305) (lf 128108608413863) (lf 3416479)))) (node (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 129206375243915) (lf 136904835915977)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 123709085556881) (lf 134156727763122)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 972895731106496662) (lf 3309861)) (node (lf 6509830173) (lf 175925887434800) (lf 1008927827197329612) (lf 3178845))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 7748434236364146507923) (lf 133055940280416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610002451) (lf 12470512451469814947858) (lf 2039929)) (node (lf 50031738707979) (lf 8120639513) (lf 103972048106303450790821912) (lf 3408183)) (node (lf 12081004712) (lf 12027664488512367419398) (lf 53332287299617) (lf 3309929))) (node (node (node (lf 909820593553113227) (lf 1425454) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906250925) (lf 5302214727) (lf 131957301805228)) (node (node (lf 47832446984211) (lf 1982578) (lf 47832446984211) (lf 47832446984211)) (lf 1089971177462849682) (lf 1744981) (lf 2040033)) (node (lf 103914654638235) (lf 11584825526706189451290) (lf 9150593986187708924056) (lf 3178821)) (node (lf 127005875314855) (lf 5436416071) (lf 133606435250403) (lf 3178869))) (node (node (node (lf 647175) (lf 128655343566906) (lf 647175) (lf 647175)) (lf 11745444006) (lf 62128917192781) (lf 16174948529)) (node (lf 963870386017198214) (lf 12416622741) (lf 16443416725) (lf 3383707)) (node (lf 270363) (lf 4094124085) (lf 120410617757850) (lf 3490127)) (node (lf 7046897705) (lf 8560262142083443769480) (lf 127558852591782) (lf 3441023)))) (node (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 10994736881380184383498) (lf 129207314768011) (lf 1117024664621220008)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 8855378520966094717072) (lf 66528306159701)) (node (lf 7969822190145161576584) (lf 101167352037526) (lf 53332287348821) (lf 3309863)) (node (lf 123705863938201) (lf 178126521466952) (lf 1008927826794610844) (lf 3375457))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 15906480331) (lf 62129722712141)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 11289920815357093109778) (lf 118211795902611) (lf 1693419988130267224)) (node (lf 102814874558603) (lf 101717107875993) (lf 119311441764505) (lf 3211577)) (node (lf 56628540153895) (lf 113812943986823) (lf 12986944728738332016672) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 119858981978166) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 114363102478534) (lf 62129454063665)) (node (lf 47832446984199) (lf 3825639475) (lf 6241853525) (lf 3187075)) (node (lf 121506572230797) (lf 1414162721943142426) (lf 51133398212635) (lf 3293509)) (node (lf 127005875298439) (lf 7047094345) (lf 1892455) (lf 3342709))) (node (node (node (lf 1187857) (lf 1523770) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 101553310987325458780586000) (lf 64329148424243)) (node (lf 84628054252200188107210772) (lf 9002857885867424759956) (lf 48934106587159) (lf 3211543)) (node (lf 1318945) (lf 4094009373) (lf 53332555816989) (lf 3342675)) (node (lf 15637749927) (lf 58829979639883) (lf 62129454243913) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200a46dc4c70a25 0x116246ec28f050a 0xe9a46fc4710b4a 0x119c23048e187d6) (w 0x11941f1846091c7 0x239e1d485e491cb 0x1c12474c06b1021 0x23ae3a587058fe6)) (q (w 0x17f445c48ed82fa 0x14d441548ef9162 0x23ce3f9874a91e3 0x118247ac13302f9) (w 0x1bd43a948f7890e 0x22c247cc39d0ea7 0x1f92478c8c311e2 0x1d363a688fb8fce))) (q (q (w 0x17ca47ec13310e5 0x151c1d348ff8bae 0x1f943f387a09203 0x1f962d385be8f43) (w 0x17f435f49038326 0x241e382879e920b 0x1bde37b87f10da5 0x1e7a484c7f30fc5)) (q (w 0x241c481490b8fe6 0x1e7c3f987f0921b 0x24462df890f8da6 0x1c5a3a0c7f30e81) (w 0xe7c0d7875f0f3a 0x245637b87e29227 0x1bc43d949178d86 0x5f248cc5eb0f67)))) (q (q (q (w 0x2454482490d921a 0x24264848734922b 0x119248dc4190add 0x1444232491d8752) (w 0x2486191831a923f 0x1192491c1ff0c3d 0x131c2b749258792 0x24a621d88e0924f)) (q (w 0x10ec231492b88c6 0x1fc43f987c8925b 0x24be2fe86d30cce 0x24c6243848d074d) (w 0xb4434d85f10641 0x24d620883a69267 0x1f02386c6f50e19 0x6bc32287130fc2))) (q (q (w 0x1bf63d286fc926f 0x76449cc22f04ed 0x24f60e1826a9277 0xdba49fc46708c5) (w 0xb3c1b549418246 0x2516142839c9287 0x251e454857f108d 0x1bcc4a4c7fb0da5)) (q (w 0x211a4a6c70b1297 0xea4231494f86f6 0xe641bd883e92a3 0x2556071831a92a7) (w 0xc824abc0c70635 0x11724acc5eb0372 0x3a428c495b9262 0x24ae495846492bb))))) (q (q (q (q (w 0xc624afc41b08c9 0x25860eb85f70412 0x258e0c9818f101d 0x16fc4b2c6bd0ccd) (w 0x1d2c3cf87c9073a 0x25a60ee85f692cf 0x118a4b5c2d30015 0x1fac396496d8922)) (q (w 0x6bc15e870f0e5b 0x25c6195830892df 0x25ce1f385ef0c39 0x198a4bac2f90d69) (w 0xf24bbc2810c12 0xfac28c4979803e 0x12141d3497b87c6 0x9ca4bec3e307a2))) (q (q (w 0x2606112897f852a 0x1d2a4c1c2ed05a9 0x1f843ad49858e82 0x26260ed85f4930f) (w 0x1e8a4c5c33f022d 0x1d463a8898d8f4a 0x1f343ba498f8b7a 0x1dde3d287768eeb)) (q (w 0x16f2377c6ef0e71 0x5040054739920e 0x1fcc3c64991827a 0x1d0a4c9c79f0f1b) (w 0x265e38389958fde 0x2a4ccc99110e1 0x267609d899b827e 0x263c1cd49999332)))) (q (q (q (w 0x267e24483a6931f 0x267a4d0c3c708b9 0x1fdc369499f8b16 0x240629f89008fef) (w 0xc32393c6f10e4d 0x240a649a38646 0x120c1d3414d829e 0x26962d788a0829f)) (q (w 0x1b0a39ac7f30e69 0x1cd43a549a78e9a 0x1e2c3f687589353 0x1bcc39d49ab873e) (w 0x1e124d6c70b061a 0x26be38487858fce 0x1fcc3c049b18a0e 0x26ce37787088f03))) (q (q (w 0x1ca24dac0ab01f1 0x88c13947298dea 0x26e60ed8320936f 0x218442e852510d1) (w 0x26f63c0879e9377 0x22e2379c6f30e15 0x1c42385c8610656 0x1cfe0d7873f0fda)) (q (w 0x1c5415f86e70e5d 0x26fe3ab839e8dcf 0x1bb60d786ed0e31 0x1c661b6805106d5) (w 0x2a4e0c7510735 0x132428a49c3845a 0x271e1178638938b 0x9d24e4c5d70c69)))))) (q (q (q (q (q (w 0x1fcc3b949cb83b6 0x1fce3f7878e8ee7 0x175c34d47838f06 0x273e30888d2939b) (w 0x118a4e8c3c708c5 0x59c06249d38776 0x15ba4eac2fb09ea 0x76c2fb49d78836)) (q (w 0x276e0ed827693b3 0x1fc24eec37b1099 0x23ce369839b11e6 0xce24efc5fd0bd1) (w 0x173c45943398e7e 0x278617880c48e7f 0x278e42081271145 0x18da4f2c22d04e5))) (q (q (w 0x279e20782250c9a 0x193e242864f0cf1 0x27a629f84bf0a29 0xc6a3fdc7a50ff5) (w 0x12824f5c0e3059a 0x118c23283eb0876 0x1bc637887ca93db 0x1f2e126825b0c71)) (q (w 0x12824f7c4450cad 0x118a4f8c3a3074a 0xa0c1ce49f38796 0x27de251857693eb) (w 0x1f524fcc27904e9 0x13404647d58fce 0x27f61e4846293f7 0x27fe0d881b50691)))) (q (q (q (w 0x2292500c2cd06d9 0x1cda501c85f0386 0xfda502c7d30fde 0x1f8c3624a078412) (w 0xbb417a836c9413 0x283611082729417 0x1c3c507c7eb0db9 0x85c508c1af0006)) (q (w 0x1fbc3e94a138422 0x28560ac81168fa7 0x232a1f9c3f30075 0xaa418b4a178656) (w 0x1b7c36e80029433 0x1b7e1f183d28dbb 0x118250dc02508c5 0x8ea36fc4650dbe))) (q (q (w 0xcac419423b8496 0x85442a4a1d8652 0x1541b94a1f90fa 0x288e20684649443) (w 0x1d12512c48b074d 0x106449246f58dea 0x24960e185ea8e8b 0x18ea513c41d08c9)) (q (w 0x1192514c05100a6 0xcac1ce4a2b8832 0x28be1078276945b 0x15da518c22f04e5) (w 0x203a519c1450992 0x5142b94a3580d6 0x1ef63e687bc946f 0x9343e6c25304e5))))) (q (q (q (q (w 0x28ee0fc82729473 0x1eea51ec2b506b5 0x13a426847bb8fde 0x29062458462947f) (w 0x18b2521c29704e9 0x1bd41ac4a458b9e 0x1d5c3f5877c948f 0x1dae3f5876a8efb)) (q (w 0x15da4cfc589133d 0xf9c1064a498832 0xa0c40a420d87d2 0x984142885390a6) (w 0x214e46e88529497 0x118a46ec5c908c5 0x14ec1d34a4d877a 0x293e28d85150776))) (q (q (w 0x1504528c3bb0a31 0x295617c834a94a7 0x1ec252bc4c70aed 0xf1c23247b18fce) (w 0x29662c585748fcf 0x15ba52dc58b074d 0x9c28d4a5d8b16 0x13b41d34a5f8046)) (q (w 0x110c4bd851514c3 0x29961dd845c94c7 0x15ca533c05104e5 0x6d41534a698156) (w 0x29b629d851894d7 0x29be29d8541074d 0xc82538c3c90a35 0x139c1d34a738552)))) (q (q (q (w 0x29de2c48a5a94eb 0xa8e15281b10545 0xa96289856908bd 0x118253cc45b0a25) (w 0x1a743604a7b80a6 0x29fe118827694fb 0x78a0a7c489029d 0x2a0e18d8a8183f6)) (q (w 0x283c3ab4a858642 0x28423abc39f0006 0x1ad2155c2ab0566 0xb3c1904a0f85fa) (w 0x2a261918318950f 0x16ea545c2cf06e5 0xe942cd49c19382 0x11f42df45998b32))) (q (q (w 0x2a3602984648b37 0x14523e7c7a50f9d 0x24044ae4a8f898e 0x2a4e27986929523) (w 0x117254ac4c10ae6 0xf9428a4a978832 0x1ac4024a998a36 0x1b9c0d7484f909e)) (q (w 0x3b4077800a8dcf 0x9e413988529537 0x5f448385ba953b 0x15dc21e8572920f) (w 0x16bc068817c953f 0x2a8e167869a9543 0xc6a552c5f10bb5 0x1fbc3834aa78586))))))) (q (q (q (q (q (q (w 0x2aae48785ba9553 0x1584556c7f30fe9 0x10043ab4aaf8da6 0xf8c2fb4ab187f6) (w 0x14c2124ab387da 0xe6255ac5730ade 0xd5434449a7934e 0xfa401e43558c5a)) (q (w 0x26f42df4ab78042 0x2aa43c74ab98a0e 0xe7c4c387788f1f 0x12943ab498788fe) (w 0x152c1d34aa9895e 0x49c2b2454b8a9e 0x88c0db4abb87fe 0x2af60ee81d30016))) (q (q (w 0x2afe17982fd06d5 0x108a560c12502f9 0x146a561c3a70976 0x28ec13b4ac5878e) (w 0x1fd63fa86d29477 0xea4a5c94b0f25 0x1d243b84ac7840e 0x2b2600184090dd6)) (q (w 0x23da3d1c7cf0f45 0xb3c34a47cf881a 0x2b364d9830a9597 0x5f2567c4710cc1) (w 0x2a2a4d8c0dd1362 0x18542fa4ad18466 0x11b42df4ad383ae 0x2b5e0fc81e295ab)))) (q (q (q (w 0x1fee36987fb0f0d 0x253447a4ad98a0e 0x75419f831e929b 0x2b76060811c95b7) (w 0x186a3b0c761073d 0x1fe43694adf8daa 0x2b8624784608ff3 0x1fc63f8890b0b71)) (q (w 0x2b623c3c7a50f0d 0x8cc4b5490b81ba 0xb54004823495b3 0xd7c37a87fc95c7) (w 0x10740054ae58da6 0x1cf63aa873c95cf 0x1d56369830b0ffa 0x2ba628980250a29))) (q (q (w 0x2502575c1a30b95 0x1cf4187494186ea 0x2ba41e8851295db 0x9c012831e95df) (w 0xc6c01181e295e3 0x264c2de4af38632 0x4cc0c9856315eb 0x2be6222846095ef)) (q (w 0x5f2173c2e70d45 0x1e743ee4afb81ba 0x2bf61cf86a30ebe 0xc6a57fc5fd0bc9) (w 0x941904b01815e 0x2c160eb85f49607 0xb1434a4b078c32 0x1d6c1cf4b098d52))))) (q (q (q (q (w 0x17d401383ce8eb7 0x17e2586c5f31617 0x248c2fc4b0f8796 0x1fbc3fa49238be6) (w 0x1fbe1ae87438e86 0x1182588c2fd06d9 0x103c2304b13883a 0x4cc1af4b15829e)) (q (w 0x2c5658a83a6962f 0x186a52ec41314b9 0x4cc2b24b1983fe 0x141c4de85b89637) (w 0x146c0758556963b 0x1d7c1cf4b1f8a26 0x1a6c17986b48ebf 0x1fc43694b218d26))) (q (q (w 0x1df63be839e8fe3 0x15da3c9c7a50f25 0x3741854b23828e 0x2c9e05f84f8964b) (w 0x2aaa594c53b15dd 0x1542114b2b8326 0xd6a596c6350c66 0x2ab42b147438e86)) (q (w 0x162448d4aad8da6 0x2cc61d78458965f 0x2a599c3af11bd 0xf1c2894b35815a) (w 0x2ce659a8514966f 0x25e259dc3290739 0x29c4f0497983fa 0x27862798a0e814f)))) (q (q (q (w 0x23d24f4c0e513d1 0x39c56d48f58b5a 0x2ae62d18ab895b7 0x24322d1c5a31639) (w 0x1ba4001490d8b4e 0x1bae37580028dd3 0xa370c6e10005 0x1b9400146e38dc6)) (q (w 0x1b9638781ae8007 0x6ba387c711035d 0x1c540d747118e26 0x6be38b81ae8e27) (w 0xe7a38ac759073d 0x1ff4369439f8eba 0x1c063d287008da7 0x1d8a38bc7eb0f51))) (q (q (w 0x1fac37c47598fd6 0x1c6e3f5871a8df3 0x1b82390c7eb0e41 0x1fb438746e18fda) (w 0x1c563f687148e1f 0x1b8a3aec7e10fb1 0x1f8438846e38fc2 0x1d6e3f0875a8e23)) (q (w 0xa3b1c7c70f55 0x1f1c38940038f8e 0xe7e3e3839e8e27 0x1dba3b3c79d0ecd) (w 0x1e74374476f8f3a 0x1d7e3ce875e8dd3 0x1baa399c7490e65 0x7fc4b946eb8e92)))))) (q (q (q (q (q (w 0x1e762d78afa8e93 0x1d7a3d2c5af1215 0x14223d4c5290a42 0x1fcc3c2856702f6) (w 0x2cc23d5c7f50fee 0xc444c147c787fe 0x1f861bd83988fb3 0x1fae401806d10a1)) (q (w 0x1fb630186051225 0x1ff600380af1509 0xdcc1b6824d0471 0x214600480b31007) (w 0x1cc2485c6f70e95 0x103423049738dd2 0x2a4e2738a929307 0x2bee34a84e90d35))) (q (q (w 0x1d5a58ec0d50dd5 0xe721d5c3b10756 0x2d426743b19216 0x2cf60ef831e9663) (w 0x1d361ce874d0d89 0x24a59fc6eb0efd 0xaa44904b4184f2 0x2d161e6851a9687)) (q (w 0x2d1e4a486f302f9 0xe625a4c7530731 0x94432b4b4b9216 0x18cc5a7c63b169b) (w 0x255e154895696a3 0x1c3c305c7b50c15 0x1bac3b483b88f6b 0x2d4620c8b5096a7)))) (q (q (q (w 0x1ff25aac4a30a29 0x29406147fd816a 0x12da5abc17302de 0xffc557477d8efa) (w 0x1fc623887f0955f 0x1f125acc4a30ac1 0x6641cc4b5b8dda 0xea4251851296bb)) (q (w 0x134a46fc8df0ac2 0x2d7e28c8513015e 0x2d861e086130be5 0x2d825b1c3c10be5) (w 0xcec18d4b658bae 0x25761e6895c96cf 0x18ca5b4c5d71641 0xf0428c4b6b8bae))) (q (q (w 0x1afc17386c496db 0x1afe075851885cf 0x11625b7c3c10bed 0x1baa5b8c435085e) (w 0x2dce22c80450022 0x2dd60a0841f0ae9 0x16125bbc0af0015 0x18ca3ccc75b0f32)) (q (w 0x102a5bcc6490826 0x23a205c459008a 0x3bc5a24b7b8882 0x2df61d48518968b) (w 0x2dfe21c842f0c4d 0x144a3dcc6ed0f71 0x50452b4b818782 0x17e41f385f49707))))) (q (q (q (q (w 0x2dac21e8b2c970b 0xf3428c4b878bae 0xdbc17782d69713 0xf0c28c4b8b86e6) (w 0x1ce639c817c971b 0x8cc5c7c13f06dd 0x2e4e3a5839c9723 0x2e5607480e50015)) (q (w 0x13425cbc0b9016d 0x29745ccc5750166 0x2e6e1d2858b0826 0x140a5acc3f916b1) (w 0x128c2814b9d875e 0x214605a8850973f 0xf045af4ba189a2 0xb3c38c4ba38746))) (q (q (w 0x2e9e0638b54974b 0x2cc5d4c4250ae9 0x2eae55a84d10012 0x3125d6c2cf0631) (w 0x2ebe08f81210146 0x16462c8858f074d 0x18cc31d84491699 0x1c44391821c969b)) (q (w 0x243e48785bc9763 0x2ece205876b137d 0x7825dac2b90d0d 0x2ede2fa85f3004e) (w 0xc8418f82ed05b1 0x2eee191839c9773 0x1422494c4e51251 0x18ca5dec4b101aa)))) (q (q (q (w 0x14f41d34bbf8c92 0x14411a4bc18a8a 0x2f0e319863b0c9a 0x2d8a5e2c6170be5) (w 0xf945864b638c2e 0x15341d34bc78be6 0x110c4704bc98aa2 0x2e642b748e189da)) (q (w 0x2f2e09e85729733 0xdac1b780b105ad 0x1dc3758770979b 0xebc5de840b00e2) (w 0x1fdc3ea86828817 0x2f462fd85f2979f 0x3b45e9c2cd0641 0x2f5e17e86b297ab))) (q (q (w 0x23a5ecc035023d 0x12b45ce4bdb82fe 0x8a41b547fb8ff6 0x133434d4b9d859e) (w 0x1dcc3c688de97bb 0x237e1ba8b488ee7 0xe9a59ec0e71679 0xb3c1b64bdf8886)) (q (w 0x1aa4164869697c3 0x2f9602f808c97c7 0x2cc63498b310d29 0x11825f3c2cf15e5) (w 0xf1c2f94be98832 0x2fb6272891a97d7 0xe9a5f7c40d1731 0x94411a4bf1881e)))))))) (q (q (q (q (q (q (q (w 0xa44387872a97e7 0x2fde1fc846497eb 0x1dae4df876b0811 0x1a0c34482e30d49) (w 0x2fee1d28bee97f3 0xee25fec5910ae9 0x6628285030032 0x2ffe1d183bb16bd)) (q (w 0x11725f6c4ed17d9 0x103c5df4c01877a 0x1e863d085ba977f 0x300e144828d0dd9) (w 0x181630281bf0bcd 0x1b42602c41911c5 0x10f45304c078a1a 0x25243c985649813))) (q (q (w 0x132c07685149817 0x303e3538692981b 0x5142bb4c11897a 0x103c47b4c13899a) (w 0x28962428a24982b 0x154a532c48b14c9 0x23d260bc3a1074a 0x12f45124c1981ba)) (q (w 0x274a60dcb3713a2 0xbbc16a4c1d8916 0x30861698372983f 0x29d2611c49308c5) (w 0x1cbc15d4a75887a 0x1734107862c8e5f 0x309e1548688984b 0x1192614c75f0fb9)))) (q (q (q (w 0x130c2b94c2b8796 0x30be0ef8b0e985b 0x17da618c4cd1795 0x30d60ef8c338796) (w 0x289a61bc4e509a5 0x2bc59b4c39878e 0x2b1261dc3c70a32 0x248a61ec0b30156)) (q (w 0x2f1261fc5f307e2 0x11141d34bc5877a 0x1b1432f839c9883 0x263447d874b0b7e) (w 0x197e4a487f70dee 0x118a526ca4d074d 0x1e8c3334c43877e 0x311625685048f47))) (q (q (w 0xdb2623c4ad0a05 0x1e0c2844c4992d6 0xeec2894c4b8ac2 0xaec3998760989b) (w 0x313e22080628e67 0x248a628c1290ac5 0x6d432b4c538bae 0x8c5bb4c558d6a)) (q (w 0x9d40ee85d898af 0x10646154c59845e 0x31761e4851898b7 0x317e3728721043d) (w 0x28e417781f9036d 0xdbc1b9827704e6 0x18e4336827298c3 0x3196116836e98c7))))) (q (q (q (q (w 0x21a2633c5430a31 0xb940d74c69866e 0xdca635c249066a 0x175c31d4c6d845e) (w 0x1194243842698df 0x1464272892a98e3 0x31d653883c918e7 0x1c3c395806d0521)) (q (w 0x31e6249846098ef 0x31ee095812f0dd5 0x31f613d827f0dc9 0x31fe09681310dd1) (w 0x32062ca8593074d 0xe62641c4370c8d 0x6ba642c377065e 0xdca643c27b04fe))) (q (q (w 0x1a4a644c36f05de 0x216a645c4ef09ca 0xa6c1394c8d80da 0x32463378272991f) (w 0x133a649c5d71915 0x19dc1394c9589ca 0x28ec0f28276992f 0x26f64de89029933)) (q (w 0x9da64dc0451591 0x19ec5524c9d804e 0x296e2768a5a993f 0x8ee13a823b04ed) (w 0x32862ba80b30add 0x9d2651c42708c1 0x74c2fa4ca58536 0x32a63c08a08994f)))) (q (q (q (w 0x140a655c43b084d 0x108a3c1c5670f06 0x32b631d8635087e 0xdb2614cc2905cd) (w 0x80c55b4caf85a6 0x1d32658c08f0126 0x7923a6c2850bfa 0x175c5a74cb383fe)) (q (w 0xfc41d34b4f96d6 0x32d62eb8c93178e 0x32de16486a90d29 0x32e61b780b106d5) (w 0x5ac0b6825900c5 0x32f61de83a69977 0x2a65fc1b904ed 0xf2422f4cc18156))) (q (q (w 0x33160dc85f89987 0x1172663c7b10bcd 0x1a74368448b8916 0x332e1fc845c9993) (w 0x1462388c7110ed9 0x22ea3b6c51318ae 0x13b42b94ccd8b4e 0x33462218460999f)) (q (w 0x2f7a667cccf074d 0xf8c2bb857509ce 0xb525efc46508c2 0x334e34d869305e6) (w 0x118a66ac3430635 0x335e2328cab9956 0x24a623189290a31 0x146c28a83e507a1)))))) (q (q (q (q (q (w 0x1a6a66dc4c919b3 0xbcc34d4cdd898e 0x284266fc4c70d26 0xb5434d4ce18482) (w 0x2e2a671c4c719be 0xf946674ce5845a 0x333e28d8515153e 0xe74673c27904e5)) (q (w 0x33ae0ec823a99d3 0x2f7a676c1db063d 0x15464c4cef8836 0x33c62318461078e) (w 0x17cc2fc81ff03c1 0x33ce05c811a83c3 0xf2453884e50a31 0x33de249880e99eb))) (q (q (w 0x33e61428283116a 0x2fce31d8bf30c65 0x17e267dc3f10bed 0xf041d34cfd878e) (w 0x34061e381e099ff 0x6cc0fd82d90635 0x2842681cbb903c6 0x1a1a0e2c1c5037a)) (q (w 0x110c2504d05856a 0x34263e986869a0f 0xc22685c72904d5 0x106c0054d0d856a) (w 0x2cee1428b3a9a1f 0xf1c3f389291589 0x34461fc862c9253 0x344e1f883e70a31)))) (q (q (q (w 0x195a68ac61b0da1 0x14745be4d1784b6 0x346e01285f89a33 0x2c8c26884e70ae9) (w 0x347e013831e9a3b 0x22c2690c4e709a1 0x2bc34b4d238386 0x29061df8a409a4b)) (q (w 0x118a308c6110be9 0xef467d4d278042 0x29ce0dc8a729a53 0x1182695c3e507a5) (w 0x1a744d34d2d8922 0x34c61b383209a5f 0x34ce31a843f0c75 0x34d603d806b1011))) (q (q (w 0x348c4304d378122 0x34e606e85049a47 0x20ea52cc41314b1 0x211a69dc86d024a) (w 0x210269ec879024a 0x192c31a4d3f824a 0x18d468b836e9a83 0x291c3694d179a66)) (q (w 0x350e3748724948f 0xd94139421b8436 0x351e0ec82769a8b 0x35260ec80e70641) (w 0x352e34a8afb12e9 0x353610081fb04e9 0xdba3d0c7a10d85 0x2d42bb4d4f9472))))) (q (q (q (q (w 0x354e1e580289aa3 0x17e26aacb85079d 0x175c2fa4d578bae 0x356e17a836a9ab3) (w 0x9c26aec0b30d2d 0x133a6afc20103f6 0xcc08c4d6189ce 0x9dc112823a8067)) (q (w 0x353e1108d4e9ac7 0x222a6adc2ed1ab5 0x21326b2c47308fa 0xcec0db4d678afe) (w 0x76413a4d69867e 0x212c29a881c9ad7 0x22b429a88269adb 0x35c6689861c9adf))) (q (q (w 0x20e26b9cd63036d 0x11626bac8730afe 0x132c66c4d7787fe 0x15dc54f84249af3) (w 0x35f60ec83209af7 0xdb26bfc4bf074d 0x22ba6c0ca0b05ae 0x1fb44624d679ace)) (q (w 0xebc42d4d838d42 0x361e2e788629b0b 0x9da6c4c1d104e9 0x8bc6564d8b83ba) (w 0x3636117863a995b 0x16726c7c0231271 0x22ea6c8c3a10746 0x35746574d939ace)))) (q (q (q (w 0x145457480f09abb 0x365e0ee82749b2b 0x366614b81d104dd 0x366e24b849b074d) (w 0x6da6cec02304e9 0x368614c8d9f852a 0x18ca3e6c7cd06d5 0x16f26d1c63500aa)) (q (w 0x17f43314da588e2 0x6da6d4c2851b4f 0xdc08c429f853e 0x36b602981489b57) (w 0x23e26d7c3ff0ac9 0x50c2b948f984f2 0x2d7c00383d09b63 0x8543144db389a6))) (q (q (w 0xfc41f288fe9b6b 0x36e630c85f49b6f 0x2eda6ddc1b912e1 0x6c41128dbd8c3e) (w 0x17d410282749b7f 0x1c2674dc183a6 0x107c0054dc3879e 0x371e6a5831a9b8b)) (q (w 0xc7a6e4c31f05a9 0xe942114dcb8d9a 0x192430983a69b9b 0x374602981509b9f) (w 0xe261c481b50715 0xe2e0cc83290761 0x24662e789190ff1 0x302a625c4ad1895))))))) (q (q (q (q (q (q (w 0xfb430f41298252 0x149429588289817 0x20cc29388b89ba7 0x14d44124dd39ba6) (w 0x2d416c4dd5912a 0x1a3e179868f1baf 0x37661d183a5093d 0x37566e98dd5113d)) (q (w 0x14526edc3ff1199 0xf9c5774ddd8166 0x176434d4ddf8a26 0xc6405682d89bc3) (w 0x83c1374de3863e 0x379e11882729bcb 0x37a610281ff04e9 0x325e53d8051192d))) (q (q (w 0x37ae1d0842711c9 0x37b62bc85731b25 0x5ba6f7c3e90075 0x13c0324df18882) (w 0x37d605e81209be7 0x37de3b0806f0dd5 0x263a646cc8d1009 0x296a4c7c37b032e)) (q (w 0x13cc5eb4a5b8a82 0x313e0278c4e97af 0x34e258dc5ad1635 0x16a46224d398b5e) (w 0x35f60778d7c988b 0x1f1a55dc5ab1575 0x16bc5de47c78b56 0x37e62d38948977b)))) (q (q (q (w 0x33c23fdc5ab0ff5 0x16a43c14cf1800a 0x360e34f8d828f07 0x102a3d5c5b10f55) (w 0x1c07b440b8b62 0x16a462340f581ea 0x311e2a28bfe81ef 0x35726d2c5a51b49)) (q (w 0x246724d5d85a6 0x1fc62d287f099cb 0x312a557c5ab155d 0xdec47945a98b52) (w 0x1b8c37d807c9897 0x14c2b584269bf7 0x2bec35a86949bfb 0x38060ec8bb89bff))) (q (q (w 0x15ca701c0250bed 0x175c5854e058af2 0x173c2f34b0b91fe 0x382620c8bde9c0f) (w 0x32ca705c63f1225 0x206a659c0270bde 0x6da706c89108e6 0xbfa707c275039e)) (q (w 0x6e413a4e118712 0x38561d788c49c27 0xf4428c4e179122 0x386e6f583d29c33) (w 0xfe43c14e1d99ae 0x187a70fc4610752 0x2362710c5f5170a 0x176a711c8c50bfa))))) (q (q (q (q (w 0x17c0494e258d22 0x18cc02a82349c4f 0x1c740e44e298c6a 0x1ee63dc860c9c57) (w 0x2212716c3ad1551 0xc6223ac80f08ea 0x10644724e2f966a 0x18d469986569c63)) (q (w 0x22f42fe88ca9c67 0x35566aa85f89c6b 0x38de002841d0dbd 0x38e62ee86910aed) (w 0x22dc4518c451129 0x38f633a84609c77 0x25fa71fc3ff0c59 0x2ac0a54e418442))) (q (q (w 0x391621f86549c87 0xdb2723c44d00c9 0x34d43f54e498156 0x392e075831a8fd7) (w 0x1762726c2cf1a95 0xb3c5d68dff03ae 0x39462ca8a6e9c9f 0x1aca729c2c1036d)) (q (w 0x1c4c3a34e5589d2 0x13ac27482fe8e27 0xdbc029814a8e8f 0x3446224e579972) (w 0x396e2fe86c09cb3 0x35460a28d5106d9 0x2ba272ec4c70d25 0x3343754e5f898e)))) (q (q (q (w 0x39860a18574819b 0x394a731c41f1645 0x39961b9836f070a 0x399e1c182c106d1) (w 0xc6a734c0ab06e5 0x39ae1678bad0046 0x8c0ea8e530635 0x39be60187609cdb)) (q (w 0x145428d83e514c1 0x17641e685f694c3 0x39ce2b58e569ce3 0x1ace16782c10d65) (w 0xdaa733c13f1ccd 0x95c31a4e75859a 0x1c3c7154e779c66 0x39e61028e209c57))) (q (q (w 0x9d2500ca010015 0xfe42bb4e7b839e 0x39fe076831a9cfb 0x3812740c1db0631) (w 0x1542304e838946 0x3a1e15a830a9d0b 0x357e6ad8d5f036d 0x3a2619e8341036d)) (q (w 0x2932588cb111595 0xe9a526c5890b16 0x88465c49d393a6 0x221c0e1885a9d17) (w 0x3a3e16183189d1b 0x228a748c125107d 0xe9a749c88507fe 0x4cc74844998932)))))) (q (q (q (q (q (w 0x3a560f282749d23 0x3a5e06e80cf1049 0x3a6642c821510c9 0x217274dc1271071) (w 0x217674b881f01a2 0x3a5e0e180cf1055 0x203a74ec7f31575 0x204a0c4c189031a)) (q (w 0x342c3694e9f80d6 0x21a40e188c29a17 0x3a8e03588169d43 0x236a667c4c7199d) (w 0x377a1f8c3e707e2 0x17b4056800b0836 0x2a4c72f88db0d2e 0xfc41d38c0909e6))) (q (q (w 0x15cc54f8ccf14ae 0x3741864ddf898e 0x9ac0218ce09d4b 0x18ec712837299c3) (w 0x389659181470466 0x2a8a753c22f1475 0x304c26683730c62 0x1b245654c13828a)) (q (w 0x1ec4424ea99c9a 0x3ab636486969d57 0xe62757c2850735 0x39da758c3290316) (w 0xc7a336c6350cda 0xacc1874eb39cda 0xb44692831a9d6b 0x349659a8d249d6f)))) (q (q (q (w 0x2a226c44d0cad 0xcf40784eb981d2 0x3aee0048005068a 0x341271dc7871c75) (w 0x8041504d05895a 0x23c10182a09d7b 0x62c4154ebf8126 0xec619583b09d83)) (q (w 0x1452761c2cf0d2d 0x95c0494ec5815a 0x15e40b74ec784ba 0x3b2e035880a9d93) (w 0x2d72766c2851a15 0x39c7594b5d866e 0x3b46021821e9d9f 0x9aa769c2d317b9))) (q (q (w 0x107c31d4ed19da2 0x2b562988ad49dab 0x378a76bc0e7063d 0x7745874ed98cf6) (w 0x26240ed8e78961f 0x4c0e64e799396 0x18546534edb84d6 0x4ec163836c8c2b)) (q (w 0x3b7600b81ca994f 0x3b7e2fa8de91c41 0x2a3e6c22d0f99 0x1c6c76d4ee18276) (w 0x106c4724edb8dca 0x34461078d109dc7 0x288653d8a2108c1 0x76c6768a7f1c5d))))) (q (q (q (q (w 0x3b9621a86609c5f 0x3282773c7bd0c51 0x2be43194ee98832 0x389257cc41916a2) (w 0x106c62b4b51883e 0x3bae20d84609c4b 0x15d2776c1db0475 0x1b72688c3731a22)) (q (w 0x74c6dc4eef825e 0x2d2a778c5d71b73 0x18e25a5c5a70326 0x335a779c649081e) (w 0x32640028ef5804e 0x2bec2674ef784ee 0x83c6734ef98d36 0x3bee0e9827499cf))) (q (q (w 0x2fba77ec4831305 0x1b725f7c3a50b16 0x120c2a54eff81b2 0x39be23b8e6e9e03) (w 0x1b92352c4dd0d49 0x341c2304f038e36 0xf6c3074d0791ca 0xc3a307c5e70bd6)) (q (w 0x4ac7774f0582f6 0x3bfa783c6e51ddf 0x8545234eff81a6 0x3c263a58396948f) (w 0x1a9634286a50d11 0x1bb438b87df0ba2 0x138c3514f0b8dca 0x174435086849e1b)))) (q (q (q (w 0x1ba22e8c7ad035e 0x1832787c07500de 0x924332866307be 0x175c6aa460d848a) (w 0x18ec0288bde9aab 0x3c4e11286389e23 0x14de38a878b0a6d 0x1e2e12582570c71)) (q (w 0x2a78ac5cf0d11 0x15e45554f1781c6 0x2c161048b049e33 0x1a8a78dc0370239) (w 0x1a8e36086c509c2 0x191a5adcb5b0c8d 0x1eec3164f1d8862 0xc6278fc5cf0fea))) (q (q (w 0x321a790c2ef05ea 0xb445ee4f239e1e 0x3c960e78de297bb 0xafa793c32b106d) (w 0xa0c51642bf92e6 0x28b61168b8e92e7 0x23ca506c2931419 0x9341c64b8f86ea)) (q (w 0x4e2794c36d06e6 0x224209cc6e30e06 0x9d442b470380f6 0x9e40dc82671e57) (w 0xafe04f82be9e5b 0x1e72797c28b0739 0xe02566c0dd159a 0x1b444843818e26))))))))) (q (q (q (q (q (q (q (q (w 0x193632686388e27 0x2222798c29304e5 0xc943724f3380f6 0x1c403b81389e6b) (w 0x3ce6160838c9e6f 0x2052326c2290c99 0x1ac40d4f3b80d6 0x1c4e389881a9e7b)) (q (w 0x359440484711029 0x241e09389069acb 0x17da29cc9ab0a71 0x1d463f49ab8c32) (w 0x3d0613c88f29e7f 0x207a7a1c4f30d65 0x39ea40fca1d18d2 0xa144794c69852e))) (q (q (w 0x1e4c27f85629e8b 0x3d265f886329e8f 0x37da564c42f1591 0x12cc26c842d00ea) (w 0x1fcc1ee85630aca 0x15fc3fa890f1556 0x23244228df7824e 0x25247a38b469193)) (q (w 0x15fc4834f479556 0x1e1c2ae8504920f 0x15764a48aab168e 0x3d2e40c832b1009) (w 0x1d82643c75f190d 0x321a2c1c5830b02 0x4cc7a34c878662 0x3d36706890e9e8f)))) (q (q (q (w 0x201a7a7c07b10d9 0x75c6f14f5180d6 0xcd41bc81ae9bc7 0x217a7a9c75f0662) (w 0x3a927aac89301ba 0x1bc433149a99352 0xa7614e8e269eaf 0xee2713c061011d)) (q (w 0x26a41ce4f5987b2 0x10b42b249a98326 0x1fd448787f31eb7 0x77c6a94f5d8afa) (w 0x52a6a9c02b01ce 0x22727afc005000e 0x20f6449883d1bee 0x18d244ec94511a5))) (q (q (w 0x5140054f618452 0x6da7b2c1471ec7 0x1c0a84f6785e6 0x4cc42c4f69800a) (w 0x3db601b808e9ed7 0x5aa7b7c06102d5 0x3dce2c78f71817e 0x2a7bac0bd022d)) (q (w 0x1de42404f77827a 0x287c46544818eb6 0x287e19f8bd88ef3 0x392a070c6ff01c1) (w 0xec237fc33b058a 0x3545a34bd9850a 0x3de603a8f0f18fe 0x3dee63e871b0399))))) (q (q (q (q (w 0x23a7bec33f036d 0xad43a14f7f80b2 0x65c0cd88009f03 0x3e0e10083488337) (w 0x3e162ec81df0015 0x6da7c3c0430dd1 0x3e2e1c28f898706 0x223a793cf271095)) (q (w 0x23627c6c85b0656 0x2fc08d4f8f8656 0x1f043234f918a9a 0x148c23689109f27) (w 0x312e0cb8c4a9f2b 0x3e5e1c3825902d5 0x1ba27ccc0590015 0x2b3a09ac135026e))) (q (q (w 0x1d5a09bc3a917a2 0x3d743b04acf894e 0x1d40bc817b0dd6 0x38b42834bd180de) (w 0x180c1734e2d8a0a 0x1bac2bd87dd0ec2 0x5e406a8aab1ef2 0x149403a806f1c5a)) (q (w 0x1fdc3c286f70fc6 0x16e40bb8f5a8c07 0x1fcc301857d1556 0x149437b87f50f3e) (w 0x180e10a8b168b73 0x159a55dc57f1575 0x6da202c131080a 0x70c7034b178496)))) (q (q (q (w 0x3d6e03d888a9c5b 0x231a7bcc0230231 0x2b027cdc879042a 0x1b440d4f9d830e) (w 0x60e0c188409f3f 0x157629380d10ab9 0x3e860c681871039 0x208e4118535111d)) (q (w 0x2daa7d1c53510f9 0x23627d2cc6f04a2 0x20827d3c8350a6a 0x38342df4fa39f46) (w 0x20d429388a08b7f 0x16fe7d385be9f53 0x3eae0c8818d0ffd 0x5a40b784f50185))) (q (q (w 0x3ebe2718c289f5b 0xc7c28d802719b1 0x3ece6458b209f63 0x18e27dac4711221) (w 0x17c428d4fb793de 0x21fc09988ae9f73 0x3e8c7ce8d6c9f77 0x3efe60584629f7b)) (q (w 0x201a7e0cc3f0a31 0x5f4035880d0266 0x3f1620d87e69f87 0x2aaa7e3c1410ae1) (w 0x3f027e4c5b31b26 0x8544664fc1878e 0x38944d04fcb90fe 0x248c6058b371746)))))) (q (q (q (q (q (w 0x38841e38beb187e 0x2ee40138d029c4b 0x6cc6f14fcd8ffa 0x3f3e61c8a9a9bc7) (w 0x18ea7e8c3c70a31 0x1bdc5044fd38466 0x21c27eac5fd1413 0x11e47d74d759aea)) (q (w 0x2aac48a87e308ee 0x24562fe86f71222 0x29a553c0e3154d 0x392c28a811b09d6) (w 0x9c0f14faf81d6 0x3f6620c8bf29faf 0x3f6e447806d1031 0x3f7656088f5107d))) (q (q (w 0xe942098b4d1731 0x3f8670689109fbf 0x3f8e41785271135 0x3f9623384631ac9) (w 0x194c32884451d8d 0x3f9e02986de9d8f 0x23404983ef0079 0x3fa63cf85be87df)) (q (w 0x391a6fec43d1bf9 0x9742264e4784ba 0x11361c18ca684bb 0x35da653c293136d) (w 0x169c7ce4d778b56 0x10162d684049f3b 0x2c42724c0ad1c91 0x169456a4b118582)))) (q (q (q (w 0x2b561698c128b4b 0x26c2609c0071a49 0x169c39c45af8b5e 0x6ae0d5860c8b4f) (w 0xdba306c5a1120d 0x6cc72747399ce6 0x26c60d88e94920f 0x1a4a2d0c5a11bed)) (q (w 0x16ac6d74d258bae 0x18360c3860c8b57 0x16826d7cb791fbd 0xe945d445a1830e) (w 0x2ea66bd84d109ce 0xc5a128c251036d 0x92c11c4df78372 0xc6c6eb8fb09c9f))) (q (q (w 0x206429587fe9baf 0x3a560928f509ce7 0x15cc2b782d11b59 0x3445604f518d36) (w 0x3fae7118a089fbf 0x2a7f6c25b1c65 0x76c7104fef859a 0x21bc29288729fe3)) (q (w 0xe001872e90df 0x23344628e171231 0x203a397c8d71142 0x234a0c1c19b0306) (w 0x1494450419b9fd6 0x21027f9c8bb1fd7 0x73c13741818302 0x1da63b483b69feb))))) (q (q (q (q (w 0x206a7fbc5cf1199 0x35b44204ff988fa 0x3c960d98f249adb 0x33f47e081ff1c49) (w 0x4941ad4e2597d6 0x2e065c083a69f83 0x2156447807b10a9 0x2c825aac51d16a9)) (q (w 0x3d462638f511526 0x25bc38e80010399 0x149445a40018e1e 0x21f24b7c8d11136) (w 0x1b4403486f90de 0x3ff635087ec9ff7 0x173c0638b7d0bc9 0x35b4418882d1582))) (q (q (w 0x29cc2f54b7d8a3a 0x146425183a90d12 0x6e411d4a738a2a 0x2b0656088429adb) (w 0x166a7ffc2cd1cfd 0x8840db41918322 0x10747db8b128b37 0x40062e78a729f6f)) (q (w 0x2712801c2d11cfd 0xcdc3a649c581da 0x78e0fe81e2a00b 0x37fa803c28504d5) (w 0x2b44804c5d91622 0x2a0c543500b859e 0x386c2314a83859e 0x40360768a849c37)))) (q (q (q (w 0x95c4f7500f859a 0x1074139863908c2 0x2a045e950118462 0x4002809c0e313d6) (w 0x2d45dc500181d6 0x106436f50158642 0x40662d986daa02f 0x117a80dc31504ed)) (q (w 0x1684418501d891a 0x230280fc81d104e 0x168642188a50b42 0x408643a894d1149) (w 0x408e05c819d022d 0x147429285151141 0x2b5c0f18090a04b 0x2c40558a8495af))) (q (q (w 0x23cc13c89e4a04f 0x31c0758fbca053 0x3e8c47a8d6e9f7b 0x3b52815c0c701d6) (w 0x31c5a3502d8462 0x40c61668372a05f 0xfcc08b5033845e 0x11ec03e43f38236)) (q (w 0x1b8c3b086fb1f2a 0x1b8e00880d50dd6 0x321450483790fd9 0x1bdc3a5833716ba) (w 0x23cc7a9839c8df7 0x1bdc3a5808108f6 0x3d4e0ce8f6c8103 0x24041d38c0d17fd))))))) (q (q (q (q (q (q (w 0x447c34bff93d2 0xdd45004f87835e 0xce630083389f2b 0x1bb281ac2f102e1) (w 0x2d542b1503786f2 0x2d564a487931556 0x73c17b81130695 0x400c6068321016e)) (q (w 0x44e07682d10996 0x2d565a380c716a9 0x2d2c3a180c71685 0x254407b4b43968e) (w 0x40ee27b8170a073 0x367a4fac90b13e9 0x8b44f28a3b1cce 0xe8c2728e18a07b))) (q (q (w 0x350479c4e1989a6 0x3ce6119837306de 0x36c06a83ad0ead 0x23144508c4501ee) (w 0x2aac2bd857d11ae 0x3fac4a48787007e 0x212281fc8af2016 0x14d4093901f2002)) (q (w 0x359c5558b550a3a 0x168446487b10faa 0x21122d0c8570fee 0x207442188492002) (w 0x2d5428e8535024e 0x1ec43ea8d671556 0x40642ed8f390fee 0x2e3c1b748c9a07e)))) (q (q (q (w 0xfe448c862d04c6 0x1eec23184610752 0x98e74285cf0fea 0x18b43ad82111f25) (w 0x22441ff85a50c4e 0x263432c85cf04c6 0x23143fa87bb1292 0x15f423388cd11ae)) (q (w 0x215c55589110af6 0x208c2498262971f 0x29cc075807b0ffe 0x1fdc3ea87b10b9e) (w 0x14d4466806b0a3a 0xe14273817084c7 0x287c72984d309d6 0x3ac0ce8a850a2a))) (q (q (w 0x205c4188a7380b2 0x29cc40848178012 0x1ac40b826311e2 0x215c5c7851d0a6a) (w 0x40fc00490190b66 0x40f480c42639192 0x20d2131c8c904c6 0x3f845ae8091006a)) (q (w 0x24240bc6f70e96 0x205c69a8fa7006a 0x10740278b9106ea 0x35040db866b0c76) (w 0x215c4648e670c6a 0x176c119866d04e6 0x22bc805901904c6 0x364c7f58aaa84c7))))) (q (q (q (q (w 0x403c00548178b66 0xf5c35087329193 0x140c04b8bcf0d12 0x231400585cf095a) (w 0x15f446688a111ae 0x1e1c55589110af6 0x3fcc3fb87d51292 0x29ce2568f148e67)) (q (w 0xf5c4798c870731 0x2804256850306ea 0x15ec2be88a111ae 0x25243c38aab1222) (w 0x16cc7f986f70e96 0x2e3e13188c910ae 0x1cca643d0330015 0xd341318c870b66))) (q (q (w 0xe62399cb8f0602 0x235c6c1839d048a 0x282448b874b0afa 0xe625c7c6f71556) (w 0x3ffc191890b1f2a 0x1cce13187330016 0xb3c1b9822f2011 0x404c2ae88349217)) (q (w 0x242c464800b1142 0x98e45782630e66 0x2d6c124855f0fdd 0xcd42e78db50c5a) (w 0x2e3c46688c50662 0x1eec43f8fcb11ae 0x1cce555857d0fea 0x14141da83d71551)))) (q (q (q (w 0xed662288c10a0e 0x360e43f80c71299 0x386466c4e679a06 0x399e0048e669c33) (w 0x1b8c1da4f3984c6 0x24443c3857b0afa 0x98401f89491556 0x210a1dac8a10a4a)) (q (w 0x5c442288491232 0xc8c18d82d905e2 0x9e4479839d06ea 0x118c139804f0752) (w 0x2ee474281b908c2 0x15fc2338d831c32 0x2455589110af2 0xb6637b874b076a))) (q (q (w 0xb74487857d0fd9 0x88c74281b708ce 0xe7413c824504e6 0x1ec42f486bd1696) (w 0x14b437b874b0fee 0x1b8e19a8f2e8d7b 0xddc37c86ed00fa 0x444df876106f2)) (q (w 0x40840998f5d1686 0x6e40e786bd10ea 0x38645dc83a908a2 0x14b4298902b0a32) (w 0x1bcc3a582d90a3a 0xfc00489490dee 0x3ce413183b504c2 0x149471b8fe080fb)))))) (q (q (q (q (q (w 0x15f404042d99142 0x244443f881b0af6 0x324431b40819556 0xed6118841d08c2) (w 0x38640758fa70101 0x8c464782d9076a 0x40642ed8f3900fa 0x16e203ec00904c6)) (q (w 0x231442b88a10cf6 0x18de30188cc85b3 0x20d40758a850552 0x21fc2be857b0df6) (w 0x215c36986f51556 0x1bd431b46bd84c6 0x2a14154887f0da6 0x1bcc03e82d92056))) (q (q (w 0x1be613188571292 0xb6437c86bd1189 0x26c5e846bd80fa 0x1b4c37a8637129a) (w 0x24c0ce88348c6f 0x119c14d80590df6 0x2042bd857d1b26 0x16cc4628aab1222)) (q (w 0x1bb419a86a28df3 0xde41bb87db0fda 0x3d745a1839f0ec2 0x23143fb813311f6) (w 0x21fc37c852d0a62 0x98c80c86bd0cf6 0x2c4c381439f80fa 0x1af648884670d47)))) (q (q (q (w 0x146425e897d0d45 0x14747f9902b204a 0x16cc4a486f30d7a 0x1f41cf88572032) (w 0x19bc31c46a384c6 0x8c420e8de708c2 0x1be614c8e7a8cdf 0x2126118866d1bcd)) (q (w 0x22845a1c6ff1f4d 0x8c46478fe10a4a 0x1be44c081b70cde 0x406403e839f0d46) (w 0x14647e6902480fb 0x1ff434d439fa056 0x385a337c00b05a2 0x235c07b83a908c6))) (q (q (w 0x2524488878708ce 0x408c04046a38a4a 0x16cc6c9831f03c6 0x15f443f86fb106a) (w 0xc8c4628aab0af6 0x228400580ed171e 0x1bcc1cf41e38d46 0x147435188a11292)) (q (w 0x78e131807d03c6 0x2c168900d05b2 0x22820f1c07d03c6 0xa6c32742d98d46) (w 0x2045ff81b71ae2 0xc8c5538dd71e4a 0x231437d8b8f106a 0x21fc555857b0afa))))) (q (q (q (q (w 0xb6480c800b01da 0xe7e131807d03c6 0x6dc14a864b0cf1 0x25f448c833b10ee) (w 0xea443a887b1f46 0xd447ae87ec92fb 0xabc1ce8399048a 0x14b42f486b90d0e)) (q (w 0x1f543d886f70e96 0x14641d488c50fee 0x235c19180ed0a3a 0x6e40e7874912fa) (w 0x12fc05a90151cfe 0x147481285190946 0xb6400580ed073e 0x40640f1807d04c6))) (q (q (w 0x67414e81b685b3 0xc6c040833b067e 0x119c37d883501c6 0x23142bd857d1b26) (w 0xb442d98aab1222 0xb6443f90190016 0x2a131c26300fa 0x149413141138226)) (q (w 0x78c16c81131142 0xa647fa407d80fa 0x1f603e88ae8227 0x23220f1cc651401) (w 0x140a131cb51190e 0x106c45082d99c2e 0x214400589490f0e 0x15e42b985750946)))) (q (q (q (w 0x3d04139439f9556 0x12fe0048d1d00aa 0x173c2bc87bb1a21 0x233455587f5059a) (w 0x12fc00588c511ae 0x1f41cf81e306ea 0x128c20c82d8873f 0x15e43c385730aea)) (q (w 0xb664508aab1292 0x23321cfc07d073e 0xaa446288d71e2a 0x15d4251805506e6) (w 0x1fdc2bc87d50ae6 0xe7c03e88c91556 0x1324814800a897f 0xdd455585790ae6))) (q (q (w 0xe7c03e84bf03c6 0x98e03e839f04c6 0x235c46690011f4d 0x1f547f5839f918a) (w 0x98c28e87f70f62 0x3fac5a888c8897f 0x98e03e8263097e 0x98c643822f1da9)) (q (w 0x98e03e85db097e 0x235c7e58f1f1199 0x132400544bf918a 0x15d41fc84be8d0f) (w 0x98c42b8aab0af2 0x13246e244bf80fa 0xb6478c85730aea 0x12fe03e84bf05b3)))))))) (q (q (q (q (q (q (q (w 0x2f3c28c86b911cd 0x233441a85cf01d6 0x15dc25188c511ae 0x1d263fb87b10a3a) (w 0x235c7e58a451199 0x1eec3a483f9118a 0x149445085350fea 0x27146e285768e93)) (q (w 0x239e28e85251142 0x119c41a8f531c19 0x167c5ef83a7121e 0x18ec2ba804d0af2) (w 0x2de429a85b317e6 0x239c25d800b083e 0x149445089c50e92 0x215c2ed84bf0a3a))) (q (q (w 0x12fe80c807d04c6 0x2d6a3a4c0b51601 0xd3c1098399066a 0x1a2431686270d42) (w 0x15d425183f9179e 0x1eec2bc84350ae6 0x24442e7874b0faa 0x1bdc3fb87f51556)) (q (w 0x231446b887f119a 0x1f413182d90cb2 0x1f541cf4263a032 0x2c81687f70f62) (w 0x147429288a1138a 0x1f42ed84bf04c6 0xb663fe8d0284c7 0x2df42e786b9179d)))) (q (q (q (w 0x3e8c4788831105a 0x1ec44a486f30b66 0x118a1cfc5350fee 0xfa408e44bf944a) (w 0xdec1ae46b987ca 0x25f6805800a8ffb 0x385a580ce151141 0x25243c385031a1e)) (q (w 0x133426388a10a4a 0x98c2b985750946 0x27847614b5180fa 0xb3c4be836d099a) (w 0x17642c78b2092fb 0x131c28a88e71f7a 0x147429286f31142 0x98c4be8aab1292))) (q (q (w 0x1f65a8857900fa 0x1452131ca2508b9 0x1474292883d205e 0x4fc6b388571556) (w 0x4ec7e4445d8246 0x267440b483d8016 0x22ba40bc07d1192 0x4fc22e84d50b42)) (q (w 0x117603e88170012 0x1494812902b1141 0x1cce39988ae8b43 0x1684450902b05b1) (w 0x252437987330a4a 0x406432c845d10ae 0x1f409f8fc888bb 0x3e9a399c07d107a))))) (q (q (q (q (w 0x14747f5851501d6 0x330428a47338e66 0x359c5aa88ae902f 0x2cc26a800b027e) (w 0x1cce03e81230e66 0x6e402986df0e5d 0x1f4028845d04ee 0x1e9c386817c907b)) (q (w 0x386406380eb0b7e 0x24091883d192e 0x1f4028845d191e 0x1c147f4445da032) (w 0x16fe70c902b01d6 0x24442338e1b0e5d 0x2e3c19183170372 0x117400580ab0162))) (q (q (w 0xc8c73f472f80fa 0x22bc5c7872f107b 0x117403e800b0162 0x330405990248e5f) (w 0x117439788c98016 0x51c005445d80fa 0x27747e587ee8e5f 0x119c53d48e790fe)) (q (w 0x215c64789111fc2 0x48c028814111ce 0x23cc67387ee92fb 0x239c42b887f13ba) (w 0x48c4be800b027a 0x2eec7d749e19eca 0x323c13981a704f2 0x128c1cf88e710ae)))) (q (q (q (w 0x1bdc817874b204a 0x1494450851d0246 0x2c0a080510b66 0x147429288a1138a) (w 0x406422e8f6513c2 0x3d8c399439f80fa 0xe7c2ed807d1452 0x228435188ae88bb)) (q (w 0x117473388ae8d47 0x278604088ae8e67 0x14422e8733191e 0x16fa5a8c07d2032) (w 0x22843998c8f076a 0x240288b510a4a 0x40641cf85db00fa 0x20f45c743b588ba))) (q (q (w 0xed400586a30162 0x2a2dfc8af00fa 0x23242df46a38166 0xa421dac07d076a) (w 0x1c3c0d7872b1e1e 0x1fc11f82df066a 0x1fbc47987430732 0x15e448d89dd1c1a)) (q (w 0x2aac488887f0e96 0x25c059813d0dee 0x176c51481230016 0x22844e2800a8523) (w 0x28a4148851d0a4a 0x19641cf845d076a 0xa462ed807d2032 0x2c0288abf1bfd)))))) (q (q (q (q (q (w 0xb3c5518acb0166 0xe7e2ec829100fa 0x22bc33d85b91189 0x3f821dac8a110ae) (w 0x2c0288c8f1fce 0x2c40558dc688bb 0x228429283b508ba 0x1764148807d2032)) (q (w 0x5cc087831c88bb 0xaa40ce8ad7011e 0x20441a902f06ea 0x15ec37d835d15ca) (w 0x21fc4628fcb0af2 0x239c37a84670096 0x24447ae800b1556 0x22bc42b81230da6))) (q (q (w 0x21fa040c07d073e 0xe7c42b88af0c6e 0x20604085310a5a 0xa4404080090cdd) (w 0x2d0c0db40818bb2 0x1be4647897f13c2 0x117403e800b00a2 0xe7c80c82910102)) (q (w 0x2c4059869a8103 0xa4403e8081021f 0x1cbc03e40818bb2 0x25f4005439f8102) (w 0x2041cf88a10a4a 0x3d421cfd01900fa 0x131c551800b0282 0x1764040810f073e)))) (q (q (q (w 0x2f9a040c07d0522 0x1f2c1c681b31ab6 0x14c028813f0e32 0xa421cfc2cf0016) (w 0x248448b43b5876a 0x1a5c34e80ab204a 0xe7a22ec0b10166 0x1a44542439fa01e)) (q (w 0x1b4c38685a12056 0x215c00586bd1452 0xa4404083b5073e 0xe7e03e902700fa) (w 0xed6029805118c5 0xbe40e78981036d 0x2cc18d83210d2e 0xed400580b10156))) (q (q (w 0x20480c807d073e 0x2c045cf439f8522 0x1e142bc88910ade 0x228429287f71556) (w 0x19ac5f445a19c6e 0x167c1d184ed15de 0x19242d084c70ade 0x14c02881410c72)) (q (w 0x406403e85b30016 0x11741cf82910102 0x1f60c9829100fa 0x38fa040c41517f9) (w 0x2a4c2cb42918b9e 0x117601b83d2873f 0x3dcc04980370931 0xa6c647805913f6))))) (q (q (q (q (w 0x168603e88d88933 0x2b3a2dcc3231bed 0x124c77545bf8962 0x19be639851a8c6f) (w 0xe9a35ec51d0a29 0x1be677e814f1886 0x28ac5f983cb0bb5 0x134237dc0050832)) (q (w 0x3934735472b89ca 0x1cce16789608e5f 0x22423e5ca6f1999 0x8042cd45b18b62) (w 0x2f0a41ec27504ee 0xe5a464ca590826 0x16b445748e786ea 0x24860778c748b5b))) (q (q (w 0x1c67a84d314e1 0x25fe116837292fb 0x34724c0c27710ad 0x293a4f0c009028e) (w 0x15ba4fdca531afe 0x10542b74a4f94f2 0x29665148574882b 0x2e6253cc4eb0231)) (q (w 0x336a21fc3a5087e 0x29ec2ba4acf81da 0x30ec0054ad78836 0x2d0e19b89449603) (w 0x53a20ac4151569 0x1442b84b518976 0x30e42ee4b558476 0x2c165828de296fb)))) (q (q (q (w 0x37925c7c40d14dd 0x32840054b9f84f2 0x29a44fd4bbb95ae 0x27ee666800b0992) (w 0x27ea40bc8170ae5 0x2b5c4fe8bbb081a 0x293a4fdc9a50b62 0x27ec24187cb16a2)) (q (w 0x2782241cccd0b62 0x120c4d247cb8836 0xeec1d344838b5a 0x162c2e082a513f7) (w 0x120c2d88ccd0b12 0x33342e18482854b 0xa962d689a5054a 0x25c2241c32b10d5))) (q (q (w 0x130455a45ad855a 0x1b6446945b1874a 0x293e4f9800a934b 0x254534c25500c9) (w 0x33fc46d4ad7811e 0x2f461168c989777 0x3125f3c42708c9 0x2ffe08c811f05ee)) (q (w 0x233444885ab115d 0x108621e84209873 0x30ee0c781851001 0x318e15281330ac5) (w 0x20a2632c1a11ff5 0x22120c4cfab0312 0x64c4594c738326 0x325e096877c9923))))))) (q (q (q (q (q (q (w 0x2072660c185107d 0x2a4c2ce4ccd8316 0x336e5c385d70892 0xa9475880cf11d9) (w 0xe841d1859691db 0x340e2518aae99cf 0x272a688c89115de 0x64c4514d1d8536)) (q (w 0x175c224839e9aff 0x114c58d439f970e 0x252c61c4b878fe6 0x1fd45c3890e9297) (w 0x15e40c982a5115e 0x2e1e44886d91176 0xa945b48b59169d 0xea42e68afe96b3))) (q (q (w 0xcb40df830c9b07 0xcb605687d8837f 0x252a3ecc3431c95 0xa942bc8cdb1d22) (w 0x1fcc5ac88cc9297 0x2d6615287f5155e 0x16545c084a30dae 0x22442bc894b0b26)) (q (w 0x2c6a4a5cb87115e 0x2bd6152819315ea 0x2bd23b9c2a50ee5 0xe7c23888cd07fe) (w 0x22442bc894b1176 0x252e5c388d3115e 0xfe45a68d830a25 0x318c58d8c390946)))) (q (q (q (w 0x1fdc3f987b10266 0x22bc2bc88d90fea 0x1b5c15288c511a6 0x2bda6c1c94b170e) (w 0x22ec57784710946 0x22bc2bc8d8319ce 0x252c5c388d31122 0x614666494b854a)) (q (w 0x2e1e2e0894a95ef 0x333644184711151 0x23342ec8d031641 0x14742bc8b2a9a07) (w 0xa945c3894b1176 0x20260c788089297 0x276a595c3c31521 0x1dcc3cf4b8780a2))) (q (q (w 0x61442047739b4a 0x26b40be4d838326 0x39408c49ad854a 0xcc43724dc58172) (w 0x2e360778b8c9baf 0xd6a6f1c285072d 0x207c1ce4df78266 0x233474e87f49c2b)) (q (w 0x15e4448884d054a 0x399e38188569c37 0x213273dc5c50b31 0x252c43f4e9d830a) (w 0x2ca62738b289dab 0x1b643268ebf1a69 0x39ec42b844b0886 0x112421e8ed5138e))))) (q (q (q (q (w 0x166466d8b290b3a 0x16664578e1b1b22 0x2012326cd111199 0x166a594c8110386) (w 0x3b146ca459b8592 0x34466ce8b8899b7 0x215a624ca2d1891 0x166c1b64e1b80f6)) (q (w 0x3d3445d459b86de 0x39ee15286d90af2 0xdd46248d890b35 0x1d2c2d583990246) (w 0x1c2c3fa86f70fe6 0x3b1615288851166 0x30e4557852d192d 0x11b43f988cd11b2))) (q (q (w 0x2aac48787f508d2 0xa942bc8ec50cf6 0xe0c77d81b6992f 0x365c4ce8c49070a) (w 0x3b5473d8ec58536 0x3b144b14e7b8b32 0x166436c8ed51cf6 0x3b161528f4c9cf7)) (q (w 0x399a775cf4f10ad 0x3bc5434e7b9cf6 0x1447704f1583be 0x21ca78cc94317c2) (w 0x2abc43b4f2f8326 0x22ca79cc57910da 0xa6c64b4f41955e 0x22447a084fb1d8a)))) (q (q (q (w 0x252c36c85991e72 0x17645498b210946 0x266a64bc5791cf6 0x3ce464b890b0e5e) (w 0x2c8425184cb0b32 0x39ec2ec8a931296 0x31cc5578c909217 0x128c2bc86d91216)) (q (w 0x39ec2ec8a931642 0x242e45786d51cce 0x2e042518b591121 0x16542c985790b82) (w 0x28b47708c489337 0x242c4cd86da96b3 0x290c40a499b8b32 0x64c6ed877300da))) (q (q (w 0x17c41c281b71176 0x2f8c574851316b2 0x6da3b9c6d70af2 0x884366861905fe) (w 0xdac1e6896902b6 0x1a2c3488b5906da 0x1864738800a82b7 0xdcc0db822d157a)) (q (w 0x56c0b08383070a 0x22420adc4cb0d22 0x1dce43f815b0ee6 0x15a521c3cd12d1) (w 0x2d64005836102c2 0x112c34b82d31486 0x1dcc5e086c70d96 0x26aa0adc87f02b6)))))) (q (q (q (q (q (w 0x7742fc444b83a6 0x36e40db4773879a 0x32dc3b98b59070a 0x10844a5887f02b6) (w 0x56e2cc899b1216 0x399a210ce3f1199 0x22420adc8af02b6 0x176454985791a06)) (q (w 0x252e36b88af02b6 0x147446987f11175 0x252c4488ce70c9a 0x56e2bc890b02b6) (w 0x3c640b089c306e5 0x22ba326c2cf1afa 0x1a44656415b82b6 0x2d64516836b15d2))) (q (q (w 0xe409047f1845e 0x357c326869119b6 0x345c6108373036e 0x5841c18167070a) (w 0x29bc1d385c50fe2 0x16642c985950db2 0x271a01cc15b045e 0x2bba0b0c449087a)) (q (w 0x165c0b3c4e709da 0xe4673839f02c2 0xe67338ed502b6 0xa944458e8d1d99) (w 0x22fc0e1886682b7 0x56e03d815a82c3 0x22d21cfc2311535 0x166615288b917b2)))) (q (q (q (w 0x2ab22e2c1931171 0x59c6d9464d854a 0x2e8a3f8c03915de 0x1e82485cc811ca2) (w 0x3b400547a1854a 0x5f24a5c3211afa 0xa94281417d854a 0x16ee15285ba8a07)) (q (w 0x158a2b2c2a50ac9 0xa942b04563854a 0x16f615285bc8ac3 0x1422283c2a50a0d) (w 0xa942824509854a 0x159e15285668a0b 0x11624b3c2a512cd 0xa945554459854a))) (q (q (w 0x26ae15289c09337 0x1bda3aac2a50ea9 0xa9448b46f7854a 0x1b4e15286d2922f) (w 0x1fd23fbc2a50fed 0xa944a447f5854a 0x1fe615287f89293 0x2b924e0c2a516e5)) (q (w 0xa945a349c7854a 0x2aae1528b70945b 0x62556c2a51765 0xa944884019854a) (w 0x4a615281289223 0x246255ec2a518a1 0xa945e74919854a 0xe2e152838a95cb))))) (q (q (q (q (w 0x243a4c7c2a5131d 0xa943a1490f854a 0xec615283b08e87 0x23ca523c2a5148d) (w 0xa9478f48f3854a 0x2d1e1528d0a95df 0x3d725b8c2a51e8d 0xa943f74b73854a)) (q (w 0x2e061528c4a8fdf 0x2f622aec2a50ab9 0xa947a24ba3854a 0x2f3e1528f809767) (w 0x66a48ac2a51229 0xa947ea419b854a 0x30861528fdc97b3 0x3f7a624c2a51f85))) (q (q (w 0xa945044c4b854a 0x1f6152807c9413 0x3ed24fac2a513e9 0xa9432f4c51854a) (w 0x24be152892e8cbf 0x6424a6c2a51299 0xa945604191854a 0xa9615285a09583)) (q (w 0x1fc22d0c7931291 0x9cc42b4c9794ee 0x340e3c3850699b7 0x342e59886a9036d) (w 0x2cb26d9c3af0a11 0x3a6a24ac4950cd2 0x18ea334c17d11ea 0x1ee2738c22f1cae)))) (q (q (q (w 0x39ee33386650492 0x1e9a746c40d1341 0x1640b548df91be 0x242e2c6890a9d37) (w 0x14be29785330ec1 0xe74762c7510fc9 0x9e44e588569d9b 0x39fa76ac39b1d5e)) (q (w 0x10e433242c38586 0x11dc3cf87c90b7a 0x31760778c5c9dc3 0x3c7e234857d0b79) (w 0xc6c28a82f31ca9 0x32437542f38da2 0x3d060a18e649e73 0x3ca7a2c2011e49))) (q (q (w 0x1d5a7a3c0050012 0x9aa7a6c4db0142 0x1324562426b83da 0x191610a86449ea3) (w 0x3b6a7a9c1f70f71 0x2640be4f5d84d6 0xc7a04cc0c901fe 0x146417983e71632)) (q (w 0x5ca7b2c5490686 0x1940474f73810e 0x97412d81729f03 0x1bdc784425b8cae) (w 0x3e4e23184229e13 0x118a7cac215138d 0x8bc13b8635154a 0xfac1f28a96954b)))))))))) (q (q (q (q (q (q (w 0x1e063c0850487d7 0x3ca734c2cd1cd1 0x2bc6bd4fab9a8e 0x8b480d4faf828a) (w 0xc6c0ec8fee9f6b 0x8bc64c4fbd863e 0x353e6a781b69f87 0x17e27e4c3410635)) (q (w 0x12b43264fcd83b6 0x3f763c380f69fab 0x232a7efc4ad0acd 0x1e3c2b34fe18b9e) (w 0x2440278e468f1f 0x3a146514e4788c2 0xd1c1a281b69947 0x3fae15a88789fd3))) (q (q (w 0x27827face8500ad 0x14227fdc23900aa 0x8da800c56702f6 0x353442b42379ff6) (w 0x2e4e37b8b929ff7 0x21c2804c4ad0ac5 0xd72805c87b0b52 0x12b4284500d932e)) (q (w 0x21cc3f08840a027 0x243c4f18a2ca037 0x30843348870a03f 0x20a44f188ec8cd3) (w 0xaa459248ed90c2 0x30861178ce893c7 0x1412810c6f10ff1 0x1992811c52b01a2)))) (q (q (q (w 0x1bc44b25027851e 0x3cc2378c7f91726 0x62c5504965844a 0x342668487f49e63) (w 0x40a62b384570a11 0x3dba5a4cb490da5 0xac5ed45958b2a 0xc4073898a97b7)) (q (w 0x262e4a2889a8063 0x2f8a475c8eb02f9 0x6d415046a38d46 0x1ef43fc502b8366) (w 0x40ce12b8a30a05f 0x1184231840d1979 0x2d416b503d9262 0x410623e85bca07f))) (q (q (w 0xc34170809b0dcd 0x1d4c39e83990612 0x2e4c369828d0512 0x1b9e17086e6a087) (w 0x1ed2822c4710fc9 0x1ddc4a447b583e6 0x41261ff8566a08f 0x217c42d8865095a)) (q (w 0x3a1c35d8d04a097 0x1e5439e80dd1a72 0x12b43c887d50f0a 0x136402287568d77) (w 0x2dcc55e8b1b013a 0x28b44a480110f26 0x243c4cd83dd024a 0x2af621684068f23))))) (q (q (q (q (w 0x10c00882131421 0x1fd44ca8a2d06ba 0x147c29187609a0b 0x1f1e82387c6a09b) (w 0x413e237846b0ec1 0x6560ca837b11e5 0xebc681cd031291 0x9141748a10a0a3)) (q (w 0x26407f81f1001e 0x375a007c101073a 0xe6c1cc82870516 0x118c1f28c088133) (w 0x36b42b940ff88c2 0x6143f041018ade 0xa2e80c88b483e3 0xe62007c00f0731))) (q (q (w 0x176455142e991d6 0x8bc5d681db18ae 0x16a445748eb845a 0x31c17c8c1311ae) (w 0x37d47bf800b1142 0xdc1df83bb0232 0x172c2bc8c810b1a 0x6dc05e85950a96)) (q (w 0x118c1d48d2d07f2 0x106c7c045a98922 0x302621e8d91006e 0x36b608d82ed016d) (w 0x36b40858b3505fd 0xf4c6928aa50712 0x84213800b13d2 0xdcc7084aa588c6)))) (q (q (q (w 0xc5467880f89b5b 0x36b6004811b1b5a 0x330425685a10ac1 0x33c434b88a111ae) (w 0x9dc6d6833b05da 0x23c0108aa500aa 0x13cc27a81b71be6 0x195c53b8a75074e)) (q (w 0x15e421e80ff1812 0x12442318d2d07f2 0x1e1c4a44cf18b52 0x235a708c5031baf) (w 0x12b405b82cb8596 0x4340058e110946 0x330404780210222 0x1f3c2088441036e))) (q (q (w 0x14742a1854b1142 0x34b42d48cf10b96 0x44624884630752 0x46a2d4d02f0c59) (w 0x3054117854b1ab6 0x1a6c6128abe8f9f 0x12b446b88cd0d2e 0x22843fc87830f7a)) (q (w 0x37f42e5851d0a86 0x2c405280b30f9e 0x33040a68e43036e 0xea469683f90296) (w 0x124453d812308c6 0x2afe2a585ca8f07 0x141a2b5c56b081a 0x21f2612c0f71eaa)))))) (q (q (q (q (q (w 0x375c6124cf18656 0x2a9c059869711ae 0x45417782fd0016 0x18404781730042) (w 0x17042a1854b1142 0x29ec23183a90a3a 0x2f42488d2d0ad6 0x17067b68c8085df)) (q (w 0xbbc2e5815f82be 0x4442b58783036e 0x1f3a088cd2d0922 0x52c0a68e43014a) (w 0x172c6fe81b702be 0x57e2488a7b1a5a 0x2c55385af10d5 0x22840108115036e))) (q (q (w 0x150c2a58441011e 0x48c53d815f0a3a 0x124423183a91a5a 0x1e94435415f8222) (w 0x6dc0058aa705df 0x23c4508021022a 0x150c2a584110882 0x118c1d48d2d0a3a)) (q (w 0xc8c5c9456b8922 0x13cc27a8dad0f07 0x23c01b8c81074e 0x328c002804f04ee) (w 0x10f40af8111084e 0x6dc69684910b96 0xa4c13c829b0ad6 0x2a9404747cf852e)))) (q (q (q (w 0x37cc53a84f309ea 0x167621e8c090b3a 0x320401b87831be9 0x195c3e78b130b3a) (w 0x15ac2e5843d036e 0x4442488d2d02be 0x9e414b82930536 0x16346048a768223)) (q (w 0x1244206854b0b96 0x44669682930222 0x2d1a0afc51d05dd 0x57c18f81b91f96) (w 0x2c08681151972 0xea4010824b04a6 0x9e42318ebf011e 0x215c2a184911142))) (q (q (w 0x152c36c840f0882 0x3204032410d8222 0x118c04783bf04aa 0xe5a032c4910056) (w 0x20e208ad00b06f6 0x22aa0afc83f1636 0x254a177c6890ac2 0x21ea1cbc8711982)) (q (w 0x13fc1cb80f70252 0x2dc154811505de 0x1e1c0a683230216 0x1bdc3a587f70faa) (w 0x4564a4879302be 0xdec0948cc111e5 0x45408d80c72016 0x17344a4879302be))))) (q (q (q (q (w 0x92c12986350e72 0x29a475f808f04ae 0x27a445083d31a4a 0x29d41d384f309ea) (w 0x15e41fc82791902 0xea42e5843d084e 0x48412a8ebc822b 0x364401b80b9011e)) (q (w 0x1940058111022a 0x4342e5843d0db2 0x19624884630922 0x57c086c1270ac9) (w 0x1fd43a987f3072e 0x330208ac3230da6 0x1fcc334815f021a 0x31c36987f50e1a))) (q (q (w 0x94c39c81150236 0xe9c2bc84f51d7e 0xdc36c85cb1902 0x13c208808f0a96) (w 0x444248806500aa 0x29a47b6406587f2 0x152c2e5858d14ee 0x1244032840d0836)) (q (w 0x4cc43c40659a5a 0x2bb4369410d9152 0x45602286dc8223 0x159a094c2b5138d) (w 0x136425c415f8946 0x6ba12bc5070a12 0xddc37242ef86ee 0xe5e0bd8eff06b6)))) (q (q (q (w 0x28b43aa8eef1e69 0x1b4c37a82ab072e 0x1074118863a872f 0x1c403b83968a0f) (w 0xe741bc83270ad7 0x167637b874b0736 0x7bc184834f0731 0x1064788473983d6)) (q (w 0x21ee21d8b7a8f9f 0x36aa4a9c0cf1299 0x3b145ae4a69833a 0x2bb67d19044954b) (w 0x3dca58dc0e71e2d 0xbc0474b7b8116 0x9e41428f2a9813 0x32e666387f69947))) (q (q (w 0xb040898d9f04e1 0x221c5398880998f 0x2236441888d1112 0x367e0c9818b1051) (w 0x1ffa39fc73f1161 0x3a0c28245278a4e 0x36ae3fb87851336 0x64c51681231f52)) (q (w 0x3bc07380c71142 0x24426d6c8bb1fde 0x3ea46224dfd9f52 0x1fdc3c288d7115e) (w 0x39c06388a11176 0x3fbc1678dad01de 0x38461d790129b5b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,6491079259499060025380550817792010),(12,846849518089030855946956030024),(24,6752269527285920596103),(25,65289410570967669760229511),(28,1094496220117393614),(50,8301967175609681649809),(62,9150620989088540336225),(64,8080597252170094690443),(76,14316114619603850887185),(83,116560246309013),(102,1841985993033531402),(112,118477903405421912725274630),(122,117659959230615),(123,12618090910408166268998),(127,121510599196879),(128,8117553796211801292946),(134,1080983769819512859),(135,133605830647955),(136,30239925518358),(137,1085468127255675049),(138,213860044914694),(148,517946396431958042),(154,1824007880823758854),(155,911193692718559914615343013959),(156,27202970889757340920266758),(166,119859250954395),(167,123709286916303),(173,8855473096556791849002),(175,1558361475654434842),(176,8855473083357954695207),(179,8486497687635838484680),(190,157232310468630),(192,1008892084880678937),(193,123155772473377),(196,123155504037921),(200,1585329197751664657),(202,32438814482449),(205,9150666050922464608312),(213,111234457600773039487164461),(215,222104838832168),(223,11437526317883373985814),(226,31131758528153741401669642),(240,8523413684433464967302),(241,6936818045462168944774),(248,175925820325917),(262,7416487435123968778406),(269,17531121683048928624328710),(283,73148646149317538956542123),(285,1053944579131490442),(296,130304208887976),(299,846853145309220564801958363154),(301,72544293924472767756083348),(302,16108069005),(305,1085484072322023622),(309,11142090152090762821673),(325,136355549806704),(328,109412029908202684592807978),(334,8892267487368991449233),(335,1085466478122467473),(337,131953275027600),(338,1117019163707097185),(341,17833685210871661313736710),(351,34456525915544701768908806),(353,968375087236817043),(357,99517816004722),(364,599232500034115663481835536518),(371,113652751966364216383438932),(372,270246766115504150),(375,1819487788522111016),(377,616567288136468207895427080342),(406,102266997989527),(412,2434168958625181997713866424156184),(426,7505387856700126030729720984199195),(448,2250764014361208225820),(452,12685099164),(453,53330005327897),(459,17833685179344264362016774),(463,8670938089180433309847),(469,26297235985448724523532298),(472,66524144861216),(474,1085496714557874315),(501,1058466323519627465),(503,53198934889711963091337350),(504,1094502817254269129),(505,455612715245090992391564951686),(514,1558304301049856011),(517,56831271429371022594851252093598687308),(522,8634067138824709456011),(528,13356496605560697380906),(543,8929291605748087439565),(549,1121523314097250473),(550,102816485187731),(556,1504246261309063238),(558,69521130730605173451858054),(570,8265069165717538734161),(576,33853022367048455967801360),(577,12214804537),(581,1085481323207401670),(586,596758131924656327539518218446),(588,4888602985113667842125120987603083),(607,132505379922118),(641,1540279456911474758),(642,1540279456911474710),(643,1058470171138973835),(644,1540278906820018198),(659,5608458770086332391440),(663,1837521980254421017),(667,36271058496239748084465688),(668,36271316764167578900299800),(677,123709622419609),(686,436899197472735257),(688,1558296054712647754),(689,1558296054712647706),(690,1558296054712582170),(691,1558295504352788506),(693,2914851306263646896160),(705,1837521980522823709),(712,121510733349021),(714,68009641239055374371422353),(716,74962256262121486197055520),(717,8965964399368870363290),(718,355816809846669344),(720,347),(721,29319845722928921377816598),(722,12987052816778052313120),(723,3579082725447983906838),(724,58830449360938),(725,12765628834750780792858),(726,11437526324480443850790),(727,3247018808627060539418),(728,8966171583096624423118),(732,824256598410469415),(733,1585320401323098144),(734,1585320401323032608),(735,34759827421229969580310534),(736,557139818504521028891992793228),(738,136354475212833),(744,8195009592078595304595239553302568),(769,11585037213481465954351),(770,13208413748962376736809),(773,14462751814677760114728),(774,436899197539819542),(775,891425031574052344718489354278),(776,1121528813870399654),(778,1085494518957334697),(795,1085487920612253835),(802,110016271317445334008168491),(806,50583642456090),(807,8892375592454766067885),(815,4464621025927824343072),(820,10552519497145680920598),(822,129207784317098),(823,118211393142934),(835,986406530055225478),(839,134704335896755),(849,75264598230903135491145862),(850,112443752355270242096021554),(857,1103498469489172659),(860,7416487435122425118868),(861,104878779481598909382877239),(862,118211594076249),(863,972895730301067417),(873,432),(878,213856219643910),(879,1035945575932575878),(880,216055242899462),(881,1441218403963764753),(882,213308745809960),(883,34456636623030742931537938),(884,222652312666118),(885,224851335921670),(886,224853617901608),(887,3449143),(888,4464621021529240895520),(889,3514655),(890,3547451),(891,413),(892,1013430326910378119),(893,73148683042801838890270855),(894,3514641),(895,1094492919233421465),(896,3514649),(897,1687599),(898,3383583),(901,1117015865104793657),(902,3547423),(903,216057524879400),(904,181972664418344),(905,1687696),(906,216059672625224),(907,3187043),(908,103366643826827),(909,3186983),(912,3186987),(915,3481903),(916,3547439),(917,1089990421198299282),(918,3186995),(919,9150679559526753427591),(921,8966158060200966676649),(922,3383607),(924,792375319070627035314632597536),(926,3547447),(927,8634112177563386011744),(928,3383611),(929,32989308665882),(930,1058466323385409671),(931,7859263338288086687922),(932,116010826260627),(934,36574175471422334782791712),(936,2892097),(937,3547457),(938,30790016974870),(939,3099395317538511470598),(940,3187015),(941,218258695880776),(942,3252597),(943,222656742391880),(944,224306009833544),(945,3285347),(947,3318087),(948,15052930516600733884422),(949,32039633624114613744893962),(950,972895730300936330),(951,3318091),(953,1040455773166362759),(954,3481935),(955,3514703),(956,9150639005139001606187),(958,34457559077345613054541842),(960,1860035030454779926),(961,12415533088),(962,3449175),(963,3514711),(965,129206173704365),(966,3383643),(967,1292583126337929242),(968,3579082731497109848093),(969,3514715),(972,3431499767861029175324),(974,1288077325875019802),(976,36574286124867380446691360),(977,1589832797848731696),(978,48384350666807),(980,1824024375511933004),(981,3357699279667998572614),(984,3449191),(985,3481959),(986,33853797224871843798065196),(988,36271648864101102147436584),(989,3416427),(990,3481963),(995,3948067152569081397327),(997,8929210537655454359691),(998,842270998598623371),(999,1058470171944542347),(1001,3416435),(1002,3449203),(1004,1121514516997619865),(1008,1441184320109936669),(1010,1585320401054597152),(1011,127008023109834),(1013,13825851536),(1014,36573880323514957748928556),(1015,32989308600346),(1016,69521389070625237620080840),(1017,3416411),(1018,416),(1019,420),(1020,424),(1021,4243215057748501389391),(1022,1414162721406165018),(1025,8633918497494601515146),(1028,113259361976353),(1035,66499000725604620498452614),(1039,136351656902713),(1041,9150512885652569923662),(1054,842274847224881318),(1060,129207784300683),(1063,100067236249654),(1064,1053958323832209555),(1065,131953073455153),(1066,136353267695736),(1070,117659959230487),(1079,9150593984536695742522),(1085,923349534779777160),(1094,7505090787060779112545627602010162),(1102,1441283825912373280),(1124,71032730844111107171762350),(1133,1094495120471548102),(1134,123708951281825),(1135,194076486336544),(1136,14832836817),(1137,13893189713),(1138,13893189833),(1139,175934544478256),(1140,126453501706287),(1141,73449143452635238231269527),(1142,554663030772336848386302378016),(1143,9150621011627119288416),(1144,9150621011629736509529),(1145,4026925088),(1146,1288079525166710806),(1147,113813212446865),(1148,238056146141216),(1149,3449209),(1150,1008908577555570715),(1151,1094503917638443206),(1152,119311441690777),(1153,193520556769360),(1154,13872496542763753201752),(1155,74962366987671961165291689),(1156,3088695),(1157,8929264586899236511901),(1158,3579064711049474424854),(1159,53332488618016),(1160,53332220182560),(1161,3099395317540793450536),(1162,36574212409954727564607520),(1163,66528238829624),(1164,517972787932479526),(1165,1058466873409683663),(1166,13893189703),(1167,968389932254576791),(1168,118211393020039),(1169,9150666051479267770566),(1170,13208332681418425950255),(1171,1094495670428688586),(1172,127008023109782),(1173,119311240388806),(1174,113813212455110),(1175,544997684231667760),(1176,116562259992721),(1177,73450766883216111613165715),(1178,954876934080757899),(1179,4021867631414115401768),(1180,129205167055014),(1181,1058448729051619463),(1182,11142297321521979711530),(1183,13893156945),(1184,102815746203675),(1185,1094478076094898346),(1186,1441214006924009504),(1187,8855419025868775497821),(1188,428),(1189,7932924208295196278922),(1190,50031738748950),(1191,1080949679992578107),(1192,13960339527),(1193,409860005374984217),(1194,828762948696744083),(1195,101167351095319),(1196,108205613165563492789141574),(1197,954876934013632657),(1198,1040450275608043655),(1199,120410416398475),(1200,1040440377856114857),(1201,15033565217),(1202,129204361732241),(1203,124523824041332732282142752),(1204,1044962120431952007),(1205,1094477525801844870),(1206,123708951281809),(1207,9150666047630171045977),(1208,1396182408629731366),(1209,11806461172968749006865),(1210,136355885252793),(1211,13577348635934796931113),(1212,109962371203209),(1213,118211527385238),(1214,8929206034605582499975),(1215,842270998598467723),(1216,11409866798),(1217,120410483581133),(1218,2629947),(1219,29017319088589939268976656),(1220,1044962122311065775),(1221,96722920970143317577031712),(1222,3514721),(1223,3579082725449796026397),(1224,120407060603014),(1225,2892123),(1226,3416379),(1227,2580767),(1228,707150362641645626),(1229,53332488683552),(1230,102814874558598),(1231,1013431426891784399),(1232,1040449725382910154),(1233,1396217593001721878),(1234,1843312),(1235,4464634531777025081376),(1236,3579060194257251205158),(1237,3579082729847909646368),(1238,2066283055127843782678),(1239,2810143),(1240,8486322025807343886470),(1241,2547999),(1242,963870386218524806),(1243,96768768712843),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,188572754444368),(1247,213310893555784),(1248,123624987840968476690931730),(1249,842269349062525062),(1250,986407080079843475),(1251,32438948806682),(1252,1094504467595583658),(1253,127005875372207),(1254,1094503917571162290),(1255,136904835915888),(1256,127008023118031),(1257,968390482077540556),(1258,121508719665298),(1259,990912328639307915),(1260,1044962120432017583),(1261,127005875364010),(1262,10469482555),(1263,13208413754460270542886),(1264,8929210537655118815371),(1265,1396214296614469687),(1266,102816149790859),(1267,8670987641972487217325),(1268,118211795427475),(1269,842274297670213779),(1270,8855446081008020537488),(1271,131957301846188),(1272,1080987070167130256),(1273,127007553347719),(1274,30789479956497),(1275,120410080493651),(1276,11745411121),(1277,968390482010407111),(1278,118211460325511),(1279,136351858475181),(1280,6936818045460759527558),(1281,8486484158686758821927),(1282,3039543),(1283,65289669010057027776749704),(1284,66527433523256),(1285,102816753819802),(1286,102816082665617),(1287,136355885252797),(1288,1918659564040838266886),(1289,32340684347767820887670790),(1290,467996951341241270804879163528),(1291,1117021357562339383),(1292,828762947891413043),(1293,114363102060679),(1294,136349642858551),(1295,65288746528717261354746001),(1296,936862534497353867),(1297,120410416455878),(1298,132505379938511),(1299,129206509420683),(1300,129207784136843),(1301,129207314800838),(1302,2147696662),(1303,11745411115),(1304,129205167063215),(1305,986406529451647123),(1306,123154966773807),(1307,990912328639144083),(1308,12685009069),(1309,11745444009),(1310,11585073225236054728730),(1311,1103514963975757970),(1312,132505044328583),(1313,1044962121572802695),(1314,13355960682153647882282),(1315,481918149437308975),(1316,1058466323049865370),(1317,131951059410991),(1318,8523409193480704622799),(1319,1040445877024604298),(1320,972895730905194646),(1321,1013428127551529110),(1322,1117027410178801816),(1323,1094495120404332698),(1324,8670987649120252543115),(1325,1013431426891849943),(1326,1058469622188753101),(1327,118211594215559),(1328,995413729243398294),(1329,995413729243439254),(1330,1085485721589465289),(1331,96768768565387),(1332,65289410557456870878118033),(1333,1080963428250878096),(1334,1013428127954157718),(1335,123709622509772),(1336,968389382498336903),(1337,111829881547431942942285874),(1338,121510196502728),(1339,123709890977992),(1340,65289853522512868277403784),(1341,114363102093451),(1342,1693488158186733624),(1343,129204361674891),(1344,1035929630799093894),(1345,73450729886136376067539078),(1346,8486326530506415587462),(1347,1094477526070509718),(1348,100617260679225),(1349,1094477526070542490),(1350,113812742299787),(1351,1094495120471548054),(1352,968386083359498375),(1353,133605831188693),(1354,1094498968963555482),(1355,1058466322915647686),(1356,118211594494102),(1357,118209782145162),(1358,131952805019697),(1359,120410617782426),(1360,1288077324331466777),(1361,1094498968359362743),(1362,36573585108053583888384025),(1363,828762948898070675),(1364,27506272503542194532073478),(1365,1504253408134668358),(1366,6774587278111916776881606179225670),(1367,481935743771099215),(1368,27506161805062804009533446),(1369,127007620407462),(1370,8634067138824709456076),(1371,109412682498185),(1372,29319698144468883111936022),(1373,12765628837499559862301),(1374,12175256457150223441930),(1375,8302025739450220544153),(1376,86446682307337513307734038),(1377,64987548258139110620332170),(1378,1040449725517127830),(1379,900821639964467334),(1380,32039965665507386935296006),(1381,1099011914909311159),(1382,3209985700644520198170),(1383,69521315270132644193656966),(1384,8966176068551893532811),(1385,1085494518957400233),(1386,8966176086144348250259),(1387,62871669612204502599942280),(1388,8966176068551625236614),(1389,100616656593031),(1390,65289853400927223210492040),(1391,1121524415756566696),(1392,132506252337354),(1393,56221766037669437796352171),(1394,63779392733266),(1395,1058459725509836934),(1396,118761685926023),(1397,8302025743848535433361),(1398,7140022254965532469084536254709792),(1399,517972787932512298),(1400,109413756493959),(1401,8486331036855090659496),(1402,3579082731498519478331),(1403,10470228001),(1404,1080993118353580239),(1405,133605831123122),(1406,4317051569790144544820),(1407,13208413754460270772294),(1408,8523368657784717525126),(1409,896316943107408007),(1410,8929264587446643253417),(1411,1121523315976364201),(1412,1121529913046130869),(1413,73450914556265487358607560),(1414,8560329705974331457736),(1415,1040455772629491847),(1416,8966135536155247419546),(1417,129206576603275),(1418,1058469621718966472),(1419,98967926169768),(1420,1080992019110232231),(1421,100615582834826),(1422,1842020077893926918),(1423,614085967264501865862003212471),(1424,1117026313418997970),(1425,986403780672577675),(1426,1396163716999209010),(1427,73752592536779443454320793),(1428,8486322008206566809616),(1429,968386083560824967),(1430,8707921672962785788108),(1431,8670983144970466771151),(1432,9003105606939157643476),(1433,100949475365906288218857546),(1434,98416425255046),(1435,1040450275608510671),(1436,7969961829223145488518),(1437,11806425144171730042905),(1438,1040432681274515591),(1439,186368428949510),(1440,936836693155217457),(1441,11806461204854586212377),(1442,1040449725516931207),(1443,26391433527334),(1444,4026990624),(1445,6510051384),(1446,1080993118353596618),(1447,8966198612941531087050),(1448,8302021239699354034383),(1449,30830486416546749686562822),(1450,4746628607068213612765908798103718),(1451,544757697290793403921059741836),(1452,8965964399368870273158),(1453,4132561606655254822952),(1454,1441218407722090521),(1455,8929206035155875692742),(1456,1085494518957662409),(1457,1121523315976626377),(1458,8966203116541158547657),(1459,824258249557745814),(1460,9150679564477508780242),(1461,1094504467595583690),(1462,1040450275608436886),(1463,1044962121573015718),(1464,3579082731498989117472),(1465,436899196801646618),(1466,1058466873409249419),(1467,116008611299462),(1468,1085496717980950733),(1469,66498631664601462463430801),(1470,8929264587998345420939),(1471,1630361895557636173),(1472,53330273763357),(1473,8966104026352293486731),(1474,127008761258150),(1475,1040432130981847179),(1476,1040450275608019079),(1477,8929066404872709161106),(1478,972895730502393991),(1479,8302021240799134081227),(1480,1058449279075721355),(1481,3758489632),(1482,118207768879242),(1483,63475173277808086433841299),(1484,8929215044004330766538),(1485,8929282601297611768013),(1486,8966176069101918019757),(1487,96218407903275),(1488,73148646126798443791212718),(1489,544997681010171936),(1490,1094478076094898315),(1491,118761684885527),(1492,599233709255209296722970951818),(1493,599233709292125307270466224332),(1494,1094477526137757862),(1495,534854176828936409132123234440),(1496,32038452888361113923944458),(1497,62126433886240),(1498,13651113095329265180691),(1499,8560329705972183711912),(1500,8929061901822569136274),(1501,73450766923757856256327884),(1502,1540294300318351379),(1503,1085496717980852429),(1504,136903762043084),(1505,71032730754029767500349595),(1506,1121523315976560841),(1507,8560329705974532849870),(1508,136903761952921),(1509,990912328638898323),(1510,8929070911221921120426),(1511,517946946456313882),(1512,8486344547104015343750),(1513,842273746773524627),(1514,968376736504135827),(1515,134706416558269),(1516,544997684231733304),(1517,7674534665130150518817),(1518,1094498968963309715),(1519,120410416431258),(1520,1094478076094898330),(1521,1121529911972421813),(1522,6494033124652764766344),(1523,8634058125027982229642),(1524,129207314809039),(1525,1044962122311327951),(1526,1058466323519676623),(1527,8929237562002467578061),(1528,1058462474557808840),(1529,8670987639222433071242),(1530,33851841631294956146851856),(1531,13893156939),(1532,112443752355270242096283730),(1533,8929215044004330725581),(1534,986399382491603098),(1535,534854175943384603354314457224),(1536,1040445877025063113),(1537,224857711607857),(1538,129207314800721),(1539,75264635327071961598066839),(1540,7674750846158937096327),(1541,1117024664621293736),(1542,1094493471136735379),(1543,1121529913046376658),(1544,1121529913046393045),(1545,1099011909875818634),(1546,129206509478033),(1547,1117015867454570701),(1548,10551947485560669921312),(1549,8966203114341128659151),(1550,132505581248713),(1551,851282596369686674),(1552,11806974655902626807840),(1553,132505044304017),(1554,846816881224395287228716867654),(1555,1666430276136091730),(1556,930967483754975380807849967688),(1557,127007486197895),(1558,990912328840200339),(1559,1040455772629557383),(1560,1094495670428213395),(1561,1044962121035858055),(1562,1044962121035997319),(1563,1089990971155439762),(1564,12766200861180407021594),(1565,10470162465),(1566,1040449725315375251),(1567,9150666051479267909830),(1568,130306356682952),(1569,114363102470279),(1570,12618090910408166268950),(1571,9187568539678377894089),(1572,86446239720610822038487062),(1573,10551929455767185498137),(1574,972895731106570441),(1575,111611974123661),(1576,508960090113040416),(1577,74962367014719950362837190),(1578,9150688574425945243852),(1579,116009685147786),(1580,8375664079363223412871),(1581,1058472920723611783),(1582,972895730905047175),(1583,32038674276311596202786826),(1584,102816082641050),(1585,1558296054712647739),(1586,8301872591221211914298),(1587,1013428126947156118),(1588,100617059377297),(1589,1819520777226526777),(1590,1058448728716075162),(1591,1094503917571096746),(1592,70730204169238078947467402),(1593,123159127375905),(1594,118211392749703),(1595,33852837768987384746442792),(1596,132505044336785),(1597,224854087524358),(1598,213308745850927),(1599,222657211752454),(1600,123709890822301),(1601,1639371844329545772),(1602,1441184319908610073),(1603,71031291808897980798419078),(1604,102816485294234),(1605,133605831155925),(1606,113261912653878),(1607,132502896590993),(1608,128657893703713),(1609,1094503917571219669),(1610,981904030141407378),(1611,69521536658088626178605256),(1612,1035927981598785670),(1613,3911061066183835009030),(1614,109413152407687),(1615,124807925784691),(1616,120960977551507),(1617,11140997169),(1618,132502896558225),(1619,96218878451851),(1620,1544801199621603384),(1621,8634058125027915120778),(1622,71032730812578761746538634),(1623,1094478076094660755),(1624,7674741838960152158348),(1625,128106460790951),(1626,73450914551754191149842636),(1627,1121529913046163637),(1628,57181517660198),(1629,544755278406032920444406988938),(1630,1040448076048335047),(1631,11745443879),(1632,119857237147681),(1633,968388282987135111),(1634,127008761233447),(1635,72844680538322124993282214),(1636,1121523865061097589),(1637,114363102445643),(1638,8855419053355559501905),(1639,1094495120403939478),(1640,121509928083658),(1641,8966135548799832473746),(1642,1121496924475826326),(1643,1053962173465280650),(1644,8486470663288824971398),(1645,11812552750),(1646,1094498968963571890),(1647,1094498968963571893),(1648,6125438744705404038538038238920710),(1649,73450582456316567458594962),(1650,8929066404873044705419),(1651,123160135155913),(1652,1441248099434954784),(1653,8633913996643820191879),(1654,1040432681274695830),(1655,120410416038027),(1656,1116994966062047287),(1657,65288783381671362860073107),(1658,968391031765778567),(1659,8892339564757392293904),(1660,8265082711149895884847),(1661,1040450824424702118),(1662,1040455773166624934),(1663,1040449725651321031),(1664,69823804979453883109982342),(1665,48384350666774),(1666,264937304471315608136763785234),(1667,8855446083207043825808),(1668,63779392602162),(1669,616567590146571189319584022696),(1670,11437499272096421175334),(1671,986402131471908998),(1672,8523368657782637453447),(1673,128107534688406),(1674,616567892894588971334980010152),(1675,8855495625550381531290),(1676,118207567044679),(1677,1040455769877831815),(1678,1085494516071653521),(1679,896317493198635143),(1680,1089992620221554834),(1681,8486511180284925698087),(1682,1099011915513651410),(1683,114363101945991),(1684,1040450824827379878),(1685,1035947225669755014),(1686,123708951314577),(1687,9039449580055130734624),(1688,6899906536318566621334),(1689,129207784546474),(1690,13825605679),(1691,7674773372952831393839),(1692,1540279456911474743),(1693,927843788289327131),(1694,1080966175620202523),(1695,1008892084880891931),(1696,1085496717980573866),(1697,164378196393990),(1698,851283145722814619),(1699,100617059385479),(1700,824256600088977543),(1701,1117026313418776754),(1702,12416573609),(1703,842272098110210202),(1704,986399381686542483),(1705,8523328107792261324935),(1706,73450914551752541345202310),(1707,1094503917571063974),(1708,1094503917638443174),(1709,102816753819818),(1710,1099011912359174291),(1711,842274846889312426),(1712,995415378779332754),(1713,837765749569536138),(1714,1080977169931051089),(1715,119857237205085),(1716,101717107900569),(1717,100617126535303),(1718,1053944579131260967),(1719,9150566928848098377817),(1720,9150634525731381903510),(1721,6862999539571422969994),(1722,8265123232005697019962),(1723,12322906976431257542726),(1724,73450730012249808406995078),(1725,8634062630277010899082),(1726,968374537145409671),(1727,123159932780577),(1728,73146948904731627220058258),(1729,15033663521),(1730,7600878270131204579382),(1731,8486321992267675230262),(1732,96768768680071),(1733,127005338452103),(1734,1058470170803527855),(1735,1058448728514551943),(1736,121510666248348),(1737,123159933321309),(1738,7969961829223346929810),(1739,127005405601927),(1740,788223404620783751),(1741,123709286916241),(1742,96768768532615),(1743,15033630753),(1744,132503232192687),(1745,129758144512139),(1746,12987016787981905813536),(1747,13577348635934797389872),(1748,13577348635934797389871),(1749,66194370657973198062354454),(1750,8264983618769525072010),(1751,8929282601847367581901),(1752,990912328639144093),(1753,12618036865013211848726),(1754,13355929156955920621615),(1755,1094503917571219657),(1756,1121523315976298665),(1757,1396207701826396210),(1758,614090803558139179633424580776),(1759,5030631863957386563715866889134251),(1760,127008761045161),(1761,65894353330339971014918343),(1762,65289927079803932852248712),(1763,9150679559526484951190),(1764,56221839824645732097507474),(1765,1121524412602171542),(1766,981901830581215370),(1767,8892398125847945208020),(1768,981896331680506002),(1769,1117015863091470423),(1770,1117015867252736089),(1771,343),(1772,1080981022584717456),(1773,128648968003659),(1774,972895727415115923),(1775,1094502817254269082),(1776,1094503367748239538),(1777,1441214007192518703),(1778,96768768655403),(1779,129204428857483),(1780,15637799081),(1781,1053962173465305226),(1782,1008921775722152029),(1783,896308694488260742),(1784,66498484158208914712928410),(1785,918845935957803149),(1786,65288783476248604570755208),(1787,1414180314800414770),(1788,3506273),(1789,2877899250978227568646),(1790,963853889651212320),(1791,1117026313418735794),(1792,73146875099735434166681735),(1793,1044962118284271751),(1794,120410617364573),(1795,13208386729564038815782),(1796,129207314800794),(1797,279807396055062014500664606760),(1798,113259362132049),(1799,824257699667894444),(1800,103367400792108542871592982),(1801,11812593703),(1802,11807033199947459985440),(1803,126457662332999),(1804,599232500292500697545736077446),(1805,1425487),(1806,70730646931632093517660294),(1807,515045625596097268704669745178),(1808,9150666051479267508390),(1809,136354877808745),(1810,74962330121229603585056975),(1811,7674768860558251925640),(1812,8707921672960638042284),(1813,16322417233370934451429382),(1814,108203104088588605979025455),(1815,8671010147324763955334),(1816,129207314800841),(1817,1080993118353195178),(1818,9150639029324163661929),(1819,1058472370632253579),(1820,8634098664021563957402),(1821,1062225701984066208323351543830),(1822,1085495617194115249),(1823,13355924648408021327914),(1824,132503701938349),(1825,981870491076845706),(1826,130307833028780),(1827,71636529590043332133920904),(1828,103366643605651),(1829,968375087236792473),(1830,9150679559526753444023),(1831,1053939631262097546),(1832,1013431426757615773),(1833,842273747646120104),(1834,134706416476340),(1835,8043694750228364476572),(1836,12618090910408166268953),(1837,13872496542763753201720),(1838,1099011914909573335),(1839,1094495120471548039),(1840,990912328102273181),(1841,1058466323049701515),(1842,6899906535768945041562),(1843,1687726),(1844,842273747041968275),(1845,1094477526137757831),(1846,6899911046515666509959),(1847,34155733450810477590773809),(1848,71032730812568866141888668),(1849,9150269686874108518416),(1850,846779546565165203),(1851,1080993118353236138),(1852,9150666051479267631279),(1853,61146921975063847792725458119500890152),(1854,120410617364555),(1855,968375087236792467),(1856,1040432681274720431),(1858,114363102224523),(1859,11437499272096421175318),(1860,136901614297260),(1861,846779546028318867),(1862,8523382168583667310797),(1863,828762948898177171),(1864,119857236893723),(1865,8265123242997524987979),(1866,837748698682466331),(1867,8486186851289478258711),(1868,8633913996085943459883),(1869,66496823744058005491163275),(1870,1277985),(1871,128652524994607),(1872,9150620988537844391975),(1873,133050571571247),(1874,1396163716999208998),(1875,129205167055017),(1876,1094498966815842487),(1877,123159127523375),(1878,1121529911972405426),(1879,1441214007192444960),(1880,175925887426585),(1881,6899911046515666370695),(1882,11437247068317056942099),(1883,1099011912090706067),(1884,968358042658816138),(1885,1121498024188764299),(1887,72543223806133317556904076),(1888,126454038577185),(1889,1099011913835569335),(1891,1080994218401595537),(1892,6936696433977169379421),(1893,117657408553007),(1894,3579064711051085217824),(1895,6899911046515666395271),(1896,747805852612901954708832616486),(1897,1094498968963342483),(1898,11806956639300933353504),(1899,828762947891437703),(1900,6863017558368784269427),(1901,6125540256393235927987932551790632),(1902,10847144907794660253719),(1903,9150666051479267565734),(1904,15200626076826045120544),(1905,120410416423051),(1906,13577312604388730839117),(1907,1914089222441812010),(1908,1058466873409659027),(1909,113262181335098),(1910,8634116660276856479882),(1911,213858971246598),(1912,9187573052624927580329),(1913,1085496716705767594),(1914,8634058125025498710151),(1915,70730646931628243549544618),(1916,8966135553199758000274),(1917,127005405601961),(1918,123709756661965),(1919,213858702778378),(1920,1013429227197423769),(1921,162181455118376),(1922,1396146124410372123),(1923,2176950012070290743302),(1924,4026990640),(1925,7504788693721075031186426613301288),(1926,1675403390463221812),(1927,27179474962),(1929,1062978718233125037),(1930,8966158069546815512711),(1932,8965964399369407144070),(1933,65289410679054060817121425),(1934,1639371844329496620),(1935,12986944727088460570656),(1936,103916131229862),(1937,28590591041554),(1938,8929061902373466005673),(1939,1116992773615460380),(1940,842272098311438490),(1941,11812519982),(1942,401447),(1943,123157785034785),(1944,157236001456153),(1945,128656685744175),(1947,3320769749525998034962),(1948,1841985993033465862),(1949,131951059927087),(1950,1179695),(1951,222657211916315),(1952,8080516178031825715357),(1953,1103503417291497651),(1954,8929061901823307538601),(1955,117657945956491),(1956,8707921672962383143112),(1957,1116992772810154000),(1958,28110587807869520008265734),(1959,113262180384815),(1960,8523382168583599734931),(1961,36271648864101102483046444),(1962,981902378725490711),(1963,1914091971288039472),(1964,12027736552154121953286),(1965,131955220676655),(1966,6125540257300004097690147737665578),(1967,119857237680263),(1968,1062978719843836077),(1969,986391133134340230),(1970,616567288431679163469495738518),(1971,134702188298408),(1972,119859250946183),(1973,837769592356388891),(1974,7674750846159474008204),(1975,66498483964537087903039633),(1976,66498779112442267255906444),(1978,55617266144289887205113992),(1979,986374640459923590),(1980,65288156192370657376403591),(1981,252556090431464459462022324230),(1982,833266548458487961),(1983,7674566196924947456136),(1985,1116994424628740273),(1986,8634098644228005576842),(1987,1918659565691582210066),(1988,851283145454321821),(1989,103916399558813),(1990,1117005969499996217),(1991,16643465271),(1992,75263491412736369298186390),(1993,8043717277023668322442),(1994,481917599077490714),(1995,544750745893543643508466991252),(1996,707145415577936006),(1997,8855491099955487432747),(1998,1288082823701569558),(1999,1179727),(2000,85772108308513),(2001,9150422813660022513722),(2002,1094503917571096749),(2003,136349643186265),(2004,117657945514073),(2005,64684283645937042022654098),(2006,465519862336850895076083253388),(2007,70730241049204429214081162),(2008,69521167673662056447795350),(2009,1117026313419038930),(2010,6899906540717217079435),(2011,8855495615104014434443),(2012,8523418197380820164758),(2013,14631256091),(2014,6899911046515867697290),(2015,9150666052577504313512),(2016,1414163272303001629),(2017,8671005645374336917638),(2018,1040451924875927691),(2019,8117553796212875042955),(2020,1121496924475957398),(2021,128655343083563),(2022,1040455772025577647),(2023,8671010164368804864151),(2024,1040450275608486038),(2025,1058470170803527819),(2026,517964540790104090),(2027,1035937327380496551),(2028,71032730817082911062605962),(2029,136353267449976),(2030,15827824379233628250182),(2031,12765664862997775466522),(2032,9150638968851158327395),(2033,8855401009271242760281),(2034,1080972771884539985),(2035,8486466158036507517062),(2036,136901614207129),(2037,8855274888140710928435),(2038,8855504637700055998634),(2039,842273747645841542),(2040,74962256293718160435437736),(2041,123159664599129),(2042,7674777890847049482379),(2043,128650578813027),(2044,79172421296209),(2045,12416524334),(2046,299616854830509825973505589292),(2047,968376736571383955),(2048,104584701379487241295446086),(2049,1094492919300546707),(2050,36574175471422334178689049),(2051,1360149213027319846),(2052,12765664863547799822362),(2054,1292566082363932698),(2055,69521167570066619963170950),(2056,1080993117078151307),(2058,8929174493463661822102),(2059,8671005662968670707846),(2060,16644964449),(2061,96722330548270654896406560),(2062,932356187030601873),(2063,67707889381447495921696790),(2064,369),(2065,1540297598853333017),(2066,945838393240854617),(2067,1657386792527724561),(2068,856757873700759480692629520406),(2069,131953543487662),(2070,1058470171944280203),(2072,842273747041992851),(2073,1067482316853862573),(2074,66497856869826268782346380),(2075,1842005786659029032),(2076,103370832354893808502767703),(2077,74054823978158554413744268),(2078,1040451924674601105),(2079,1089987120515678387),(2080,12987016787981905428497),(2081,34458555084417158242156576),(2082,12987016787981637378080),(2083,335),(2084,12765628834200420999194),(2085,7018293144695921571928420030791706),(2086,1837521980254511180),(2087,1837530776011939919),(2088,463919145969901590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e2220c4411be5 0x36b26f9c091049e 0x40ec3594dad8dae 0x3f8c45a4e839e86) (w 0x3b162bf890e9d7b 0x222a788c28511a5 0x4fc74d4f17850a 0x3cd60bf8d8312c6)) (q (w 0x1b427a1cfb51b59 0xc4405f81050d66 0x13dc29e86d08d67 0xb3435980f30186) (w 0x36b400283110582 0x3dce7a18e668d67 0x16410582050119 0x360c4b1813f1cca))) (q (q (w 0x11d445a4e6582fe 0x48c51644759aca 0x3e0648788ba9acb 0x99c2e78667119d) (w 0x233446285e90bca 0x1bdc3fb87c90f62 0x119423386190752 0x8cc02a8e85036e)) (q (w 0x36b416082cf044e 0x3d0c42b8f730daa 0x25045d94fb58bf6 0x364a4a0c8d3145a) (w 0x25027f1c147027e 0x1b547da8857018e 0x35941b74fb59e86 0x15a6b2c233018e)))) (q (q (q (w 0x18e412e8d6506c6 0x1b546d68233083a 0x395460340579ee6 0x215a4f0cb2313c2) (w 0x31c36a8f431282 0x3f8c233901e9283 0x2c8e0a3813f14f6 0x1b447418d931f01)) (q (w 0x1b7c4f084670a1e 0x13402a8e8508ca 0x1418882c106de 0x2c8c7da85dd0bea) (w 0x36b47b986d700ae 0x15e16780c7062a 0x15e02b83611281 0x3cd45eb88e10da1))) (q (q (w 0xe147328ebf0d66 0x1b5418882cf06c2 0x258c02c817f1e86 0x36b436b80571b06) (w 0x13d411b85968623 0x89c742844301d6 0x2e440b78fad02d2 0x4fc02c831106de)) (q (w 0x15c0bf8d8312c6 0xb3416786d71e86 0x15e7b98dad0582 0x117a113cb7d19f9) (w 0x28a468b4237888e 0x1402d83ee8623 0x117e117863480b7 0x37da27ac4eb09a1))))) (q (q (q (q (w 0x21044518c4b132e 0x1ace4398829112a 0x5f24a0c2850ccd 0xf7c7a949e18e1a) (w 0x2df61d28be69647 0x1d244ba8fc91a15 0x2a8c77c8afb015e 0x6da5ebc2cf1596)) (q (w 0x186a603c1fb1416 0x310c58a4c4b9bd2 0xbb40db4b15829e 0x9d46b183210402) (w 0x35960028fe69887 0x36b602889db1fcd 0xe9c496c92d08c9 0x39561d084269bef))) (q (q (w 0x3b2a732cfd708c5 0x1d0a739c06b1ce6 0x2c624abca2d12ae 0x15c18f4e838bde) (w 0x3dce25185029e87 0xcfc0db87cd1509 0x20cc37f8e4b01d6 0x30340058c1b00fa)) (q (w 0x149446c46ff859e 0x1b5428e86ff1142 0xcfc0c48ab88dff 0x2eb479080c7036e) (w 0xea42f888a1150e 0x289423287e715f6 0x93402a84670926 0x2a165d282cf1d0a)))) (q (q (q (w 0x17c454380c70b45 0x119457d88a10752 0x14c2338a250fce 0x2a141b98a7b1fc6) (w 0x1e8446c45a3859e 0x64c76183230d3a 0x2674059831b1ace 0x2c16780ab028a)) (q (w 0xc8c0c98d2e8f43 0x76c4dc8bad1826 0x2a165f08375059e 0x200c56a85d717ad) (w 0x93416784fb150a 0x146a542ca8b17c2 0x2ae61e384cb01da 0x2ae44508a8511b1))) (q (q (w 0x1b542d1800b0f42 0x22ec36a82a50dfe 0xdd42338aa48b47 0x6641678ba51442) (w 0x301c19046ff8a6a 0x1a74542cc131d6e 0x2f841268375134e 0x1bfc00587a11516)) (q (w 0x6641678535066e 0x9341678a848333 0x236229acbe11516 0x22ec2d186d50332) (w 0x3b0c05985348333 0x17dc33889f28a6b 0x2a1a2d1c1df0796 0x250a37fc027004a)))))) (q (q (q (q (q (w 0x18c43d0c7e511be 0x3754231846508ce 0x39ac19180e701de 0x14943d048df8dfe) (w 0x119423388a10c62 0x7540ec8e6518ea 0x23640c988df0642 0x17647358323059e)) (q (w 0x1bfc36a872f0b46 0x1d2c47347a18332 0x33e431886f71286 0x764732885708ca) (w 0x1764735832303aa 0x27d440748df8dfe 0x24e40c5849310ae 0x2a1c073882908c6))) (q (q (w 0x176437f87a111be 0x39ac39783230b46 0x1b6436a88910332 0x2acc366861e8333) (w 0x3aa22d1c9610bee 0x1b6a3d0ce6b0bb2 0xdcc72183851d12 0x28ac77c86311286)) (q (w 0x118c23285a30f42 0x14167802301de 0x237e37f8e6b000e 0x239e0db83851ebd) (w 0x18c44a183731ab6 0xc8451581d51cd6 0x1e8475486ff059e 0x237c19081df08ca)))) (q (q (q (w 0x237e37f8e6b059e 0xb3c19081d511cd 0x215c5258f0891cf 0xdd447380e71f56) (w 0x18c44a183731ab6 0x1bfc00382cf1456 0x168a473ce6b0646 0x317447387a103be)) (q (w 0x118c232896d0b8e 0x237c75486ff059e 0x168e0cc88911cd6 0x171e734824d1c91) (w 0x2d223d0ce490015 0x1f9c7a348df86ea 0x1547be8ea90bb2 0x3c845d6824d0466))) (q (q (w 0x124461d48e7974a 0x1c140be49a79b06 0x4fc4d382e8950b 0xc8c47383730246) (w 0x28845d28375175a 0x16f2473c0c7059e 0x215c67c8eaf128e 0x9e454e8a670922)) (q (w 0x1d2c02884670736 0x299c42b49478f3e 0x269c5428946953b 0x4fc0918ba506ea) (w 0x31c1678a21028e 0x17642888aa2928f 0x6da4d3c4650dbe 0x269c0eb85f11622))))) (q (q (q (q (w 0x2b44126805508ca 0x2e9447389471516 0x2a2c1268c0691cf 0x6dc3e68a80928f) (w 0x14c2328ea90be2 0xc6c0fd82f5128e 0xb3c5d288e70642 0x27342f88be68f9b)) (q (w 0x6dc3458a391506 0x251c0a281fb05f2 0x1b244ba83a50642 0xb3c18d800b0a6a) (w 0x17c466b468b8f9a 0x3a2c5ce81451506 0xbe40db868b17c2 0x7ec3e6800b0a6a))) (q (q (w 0x3aa416783210636 0x2eb20fdc2cf0636 0x1a2e5518ea918ae 0x8e4473c6310dbd) (w 0x2a6c5d688eb03ae 0xbf42e381b71cd2 0x1e84345800b0a6a 0x239a4d3c7cd03f6)) (q (w 0xc4c41e82390bae 0x39a42e382fd134e 0x1a2c54d800b0a6a 0x22443e681fb0f42) (w 0x2f820ccc1990b46 0xb3c18d8321128e 0x14d614c8efa83f7 0x288a2d1c93108c5)))) (q (q (q (w 0x14942dd45c78792 0x1f3629287e48d17 0xd04473cf430631 0x2e943d0494783aa) (w 0x1e063c0874a8f43 0x33742638fb90bb1 0x273619d8aa6934f 0x2b3a510c007201d)) (q (w 0x6842ca4a23800e 0x10fe224843e8b2b 0x2caa20ac9d70829 0x247d744498742) (w 0x1960d1806493af 0x16a22fd03308bd 0xe8c0b3405b8362 0x6360c6855c82cf))) (q (q (w 0x12622aec4fb1849 0x90c3224499833a 0x1f635b807c8c8b 0x1252540c0051b59) (w 0x50424c4495891e 0x2a0e0758f648933 0xe9a0cdc6b70335 0x51c4bf4a85877e)) (q (w 0x365c1028fbe92ff 0x36ca552c3cb12d2 0x3cb47524aa781ba 0x2b4649889fc959f) (w 0x2b564728c4108c1 0x1a062b386811c7d 0x3b22595c69d122d 0x2f5e2b385610246))))))) (q (q (q (q (q (q (w 0x32e21f3c3e71d05 0x2f9e45888b70e7e 0x1f92609c32d0d2d 0x20a260dc4fb1f52) (w 0x8ea0c0cfa10302 0x3eec61c4c25800a 0x53402581729883 0x3e5c0b6414d82a2)) (q (w 0x208419b887c9973 0x36b650688569a5f 0x36ce441813310d9 0x1a6a725c1332091) (w 0x22ba741c4cb05a6 0xb7c15f4ddb9bb6 0x3aa6187830d05bf 0x216275bc28f0de1))) (q (q (w 0xcac4684cf199e2 0x15fc3c84ec990ce 0x3bee27786b48f23 0x23ca7a1c9011b89) (w 0x277443f4f65851e 0x5360a6816c93bb 0x22427bec3af0a05 0x15da7cbc66708e2)) (q (w 0x18ea690c5751a42 0x26e2128c63304a2 0x17342ed86890552 0xad446b4fa18cf6) (w 0x374431435f86be 0x2e0e20f8b829f57 0x21e27d7cc9910ad 0x107c40b4fb588e2)))) (q (q (q (w 0x205e49384c715d2 0x2ab622c842f1559 0x26be28289af0cd1 0x140c69c8d851f55) (w 0x29fc0054d858a0a 0x214e42988f294ff 0xd64023823f1761 0x397c4504bb186b6)) (q (w 0x6da7dcc51d0a4a 0xb6a7dfc293052e 0x2ae46f042db815a 0x118a55cc2d10996) (w 0x3f42844cb39966 0x118a07ec4ad01ee 0x382c4654de18912 0x19942fe86010bfe))) (q (q (w 0x16842d54e0b8cce 0xebc2e78afe9f93 0x47c17b81189faf 0x49c099883885ef) (w 0x20ea748ce9110e2 0x374646483b86f6 0x8543f74fe7945a 0x403e22b8566a017)) (q (w 0x2032809c329104d 0x3dac42f501f831e 0x211e0c288469ed7 0x22a44638a73117d) (w 0x1992539c89b119e 0x3f5c452502f850a 0x40ce45688a71126 0xa8e12a808f0545))))) (q (q (q (q (w 0x16f448185230b05 0x295e52b8038a077 0x3ad26bcc0071af1 0x10dc31340d781ae) (w 0x7b42f3442d885a 0x152c3ff41f783ee 0x26e275ac9630316 0x43a824c2d10156)) (q (w 0x14fc28a50538bae 0x322c59c5055897a 0x21d259cc4bd15f6 0x2192645c8770b9e) (w 0x14944884d879b0e 0x416610a893ca0af 0xfae5f683eb074d 0x292a82dc96b18d9))) (q (q (w 0xc8282ec491091e 0x63c40a505f9ca6 0x3b5e1a18ed6a0c3 0x172a831c18f1035) (w 0x30fa2a7c54f0912 0xe9a832c5f30d96 0x2f2a649cc931b6e 0x3de26dbc4c30b22)) (q (w 0xbec0b74f798056 0x2402c80c320cf 0x400625690008187 0x41a625681330acd) (w 0x1422810d0210ccd 0x11440cc491d923a 0x50c61d8b92a0d7 0x9e4191883d1416)))) (q (q (q (w 0xcdc766506d84ea 0x20ac46188b11d9b 0x20b476688b2a0df 0x374c8378aef1196) (w 0x119c24783f912c6 0x39c0128a1b08ca 0x6cc16082a7062e 0x9e413b8221041e)) (q (w 0x24ec2ee8c2f04ea 0x76447384510332 0xd9c01283169d9b 0x11440cc8d2108ca) (w 0x2e4a837c1d904ee 0x230c4158ec1066e 0x119c3338e3515de 0x1f2475980e71436))) (q (q (w 0x6dc14c88d30dee 0x9dc110820f1d9a 0x1774617827504f2 0x239c22881991276) (w 0x41bc1fc88d703b2 0x11440cc81d920da 0x1c442034e359142 0x210a388c4310492)) (q (w 0x18a42e78f5d06fe 0x2d1c02281ed0e22 0x1fe43de86d30e52 0x10cc041471185ca) (w 0x7d455e84071022 0x1bac509877103ee 0xdac15486890962 0x1c441078625042e)))))) (q (q (q (q (q (w 0x1fd43e987f90f66 0x23cc1ba8b9305ca 0x309a041cc3b1d46 0x83c509836b0962) (w 0x1ecc2e78aef03ee 0x7d63fa87d30ff2 0x3b2c751806b1022 0x23cc1ba8b9305ca)) (q (w 0x50c7658c3b0106 0x7d475140838ab2 0x8e411e8ecb1eba 0xb941ba836f041e) (w 0x215c1808b9311e6 0x32ea0fac6d30e52 0x30ec2c6857309ea 0x10340fa817f12c6))) (q (q (w 0xc040418d2107f2 0x30bc4a486fd001a 0x66471a88570bba 0x1bc58e408388a2) (w 0x30ec400903b145a 0x48c0a1880f08ce 0x346908ae108c2 0xa0c40d41f59016)) (q (w 0x3a7c71a88570106 0x3b42041ce3510ae 0x1c94408837d038a 0xf2c4298a4b06fe) (w 0x28ac0fa88010dd2 0x3b2c06a806b00de 0x1b4c516898d0e52 0x215c006834d1292)))) (q (q (q (w 0x50c61d81230c42 0x38d404184191a42 0x18ea041c4510332 0x176c01380251a62) (w 0x106462d8a2b1a42 0xd2a0fac4510332 0xc7c01582070582 0x244211ec0290642)) (q (w 0x2362219c8b512de 0xac292811d0686 0x13ac6fe88a101ce 0x26343f2851d0ade) (w 0x13dc36844f59292 0x39c0158343023a 0x251c30d8fa90c4b 0x90c70546fd8a3a))) (q (q (w 0xa145d9902f05ca 0x76442b8945200e 0x39c01580290372 0x1d4c37e84331baa) (w 0x1bdc3e486d30e52 0x25244c687e509ae 0x123427a845b118a 0x119c24984911262)) (q (w 0x11440cc85dd185e 0x1bf6272811889eb 0x39c0158db1017e 0x13d40bf8d9f1b06) (w 0x13d624888bb1262 0x15e42c88d83121d 0x123424888bb09ea 0x15ca27ac1f508ce))))) (q (q (q (q (w 0x22ec2c685cb0e56 0x11440cc817f0286 0x2fbc0158ad68e23 0x64c3888d8315ee) (w 0x13d4228819902fe 0x393c6f947118106 0x286c68f896c8e4b 0x1d4c42b889d0646)) (q (w 0x394c18b472b8da6 0xa5c13c8b930646 0x76413a8a0d1436 0x20c27a86d90e56) (w 0x1c941b7472b8e22 0x2d2413c837504ea 0x9418f83231726 0x50c23180270042))) (q (q (w 0x1c4404184f503ea 0x9e472386789003 0x2b6c191861d1726 0x9c01281a5063e) (w 0x1b544c1846315ae 0x349c2ee8c2f1482 0x2bc2405c4510332 0x13d423188438646)) (q (w 0x214e00280070106 0x227456bcd6b10ad 0x1b4c5c9875304f2 0x1c4439588011016) (w 0x140fa84f510a6 0x1c0028083000e 0x7d636688e68107 0x24ec27acf3d10ad)))) (q (q (q (w 0x1194041892d084e 0x2c0a388c00515e2 0x24ec41e8cd70582 0x206a395c00503b2) (w 0x1cac42b896313ea 0x2e4a400c3230db2 0x1cac42b8a4b20c6 0x20c38883231002)) (q (w 0xfe40918fde8e23 0x38ea395c63b06de 0x22c2400c9491222 0x202e44b88c30f9a) (w 0xc7c19082091ca5 0x22e43a688b490a7 0x22e480288288e9b 0x375448884331162))) (q (q (w 0x119c24984911b3e 0x1d3244bc8570e22 0x1d3645c8829066e 0x233c12284e31ff9) (w 0x40145ae8b930d86 0x1b4c3a983370d8a 0x266c21a86f70fc6 0x634456493b9222)) (q (w 0x24ee041893b113e 0x197c23c875f18d5 0x20bc2bd8bb31b52 0x10d449d88271066) (w 0x1f243a689111336 0x37546cf80830dee 0x20ac19b865e8e9b 0x1d3446188bf1162)))))))) (q (q (q (q (q (q (q (w 0x20aa3a6cd9f1baa 0x24ee46188bf1686 0x1d4c49d900511a5 0x396441949f58da6) (w 0x292e44f88d5115a 0xeb421b869f130d 0xa144978da9120a 0x20c44178adb81ee)) (q (w 0x292c4fa8827104a 0x1f244a4878700fe 0x1d342d986f70fc6 0x1b4c3a9893b0e22) (w 0x261a4fac4510106 0xa144978da9086e 0x209441785290a42 0x14ac19b898a9497))) (q (q (w 0x178c344498b9496 0x1040968ce10006 0x3cc4172833301fa 0x12b41428bb3128a) (w 0x2354456883311a2 0x24ec4fa898b113e 0x1fc1a6800d0602 0x1d4c4a487870de6)) (q (w 0x1bdc3e486d30e52 0x20c22887f50fa6 0x3f6388874d0b66 0x2b6a2f1c18b1065) (w 0x62c413882f1496 0x228446b8ec10bc6 0x1f8c3a685b301fa 0x252437b87870f92)))) (q (q (q (w 0x114442b871100fe 0x367a07ec08320d6 0x15ec24045e38db2 0x24444cd83ad086a) (w 0x1b646ea882901ee 0x20c44a487870bc6 0x114441388251056 0x1964041871100fe)) (q (w 0x178e6eb90388903 0x15ec12282eb0fd9 0x2e4c48b8a090afa 0x230445b899b1692) (w 0x244a2f1c3370bc6 0x10d4122827f0d42 0x245c50484e307be 0x266c4888b491726))) (q (q (w 0x22823a6c8ab1146 0x367c6ea874d0bc6 0x178e24083370106 0x227c456818d1171) (w 0x3f424086d90bc6 0x41ac0418857112e 0x1e1c3c9900081fb 0x235445688b91bf2)) (q (w 0x400445b418d913e 0x149407b88d68903 0x25243c387930902 0x118c1d483f9031a) (w 0x1c4424984610926 0x210c3a644818106 0x120445181930a4a 0xea423083f9031a))))) (q (q (q (q (w 0x20c388849308c6 0x1b6483588571142 0x12060328094831b 0x2a122f1c4910346) (w 0x287c0148c1709e2 0xa8c15081f90062 0xac2f180e7012a 0xe741918ece8547)) (q (w 0x5fc369875304f2 0x3f4388818d0546 0x13c41258e5689e3 0x9e4479837508c2) (w 0xa8c0ce817f0106 0x13c607e8711031a 0xdba3a6c44108c1 0x2443a68259049e))) (q (q (w 0xa8c0ce8f5f09e2 0x1c44015818d0106 0xb9419c409181fa 0x2ecc4a2892f2042) (w 0xc044058433050a 0x1b4c3a98949131a 0x40840c988ee849f 0x64c45a4259850a)) (q (w 0x924817425984b2 0x10cc1278bb30547 0x178c048846704b2 0xac0c686f70f92) (w 0x215c38880fd01f6 0x375439988008123 0x124c2488c0b1b3e 0x354c61a808308ce)))) (q (q (q (w 0xf2c0ef823d018e 0x2444f987110122 0xc8c72983188123 0x9e45068d9f1726) (w 0x2440ec8c6904ea 0x286c82f40fd8e22 0x28340ec8c690922 0x24438880fd031b)) (q (w 0x394c19d831681fb 0x283407e80e7162e 0x76413b8c6904ea 0x1892048c7110122) (w 0x399449689311792 0xe8c56f40fd9aa6 0x47c08e819d014e 0x29c2a6892a814f))) (q (q (w 0xac6a9894701fa 0x147de88e70e22 0xd0c57880e70636 0x40bc45a423d8122) (w 0x26343e4863d1836 0x109c4a486f71ec2 0x24b42328d9f08ce 0x22844b686d51cca)) (q (w 0x239c57885db1cda 0x1c4404180051cd6 0x215c11e8091128e 0x966114872a849f) (w 0x278219cc6d71b3d 0x1cb415d809f0196 0xc0453982e118fa 0x1fd43e986d31692)))))) (q (q (q (q (q (w 0x9645c982851136 0x20bc467889b1152 0x2e4c3c98375050a 0x6642ed89491692) (w 0xc8c19e81b70daa 0x251c041834d049e 0x8f419c845110ae 0x7d461a40838122)) (q (w 0x20e048808303be 0x239c13c8d9f0f05 0x20c0ec8275031a 0x20e3888091047a) (w 0x2460ec80051ae6 0x364c4ee89ab0d65 0x32c7b28ebc8197 0x18a0c6c81b13ba))) (q (q (w 0x6347d68c4f046e 0xaa451583871ed2 0x31a418c8af10352 0x1c04882010532) (w 0x14041823b1ac6 0x367c0ec827504f2 0x22c04381688123 0x6cc13a82a71436)) (q (w 0xc64178831f1e42 0x358c36a81d9067a 0x8ec5788a2b1ed2 0x14048833d03b2) (w 0x3ea435940878106 0x9e404389dd0196 0xc641548d9f04ea 0x24419e8af11456)))) (q (q (q (w 0x140ec80830476 0x2fca043c1d91dae 0x29c07e4091881e 0x7540ef834301ce) (w 0x2bcc79e801f004e 0x215c0ef81d51792 0x3b5c0438027125a 0x3bbc79840a78686)) (q (w 0x20bc43c8c8518fa 0x2e4c3798753050a 0x215c00689490da6 0x118c2338dfc8197) (w 0x3f645d80a715e2 0x228407e83230195 0x21e0418087014e 0x2a82065c0071c01))) (q (q (w 0x21a07ec8351f76 0x21e36a86d71242 0x367c053854918b9 0x330a043c6d7010e) (w 0xf24548893110f6 0x39c67a817f0056 0x63619d8f74814f 0x2fc08c84ed16f5)) (q (w 0x17c129808f1262 0xefc2a941f597ca 0xc450f8029017e 0x6340fa81b703aa) (w 0x258c01580a71b06 0x29e073808702fe 0x33aa0fac4eb0df9 0x3bc5384237800a))))) (q (q (q (q (w 0x29e0538d9e847b 0x7ea127c8f904e9 0x2a8c77c80b3015e 0x51481841fb859e) (w 0x3a1431c42598016 0x2ac52442bb883a 0x145e84339815e 0x88414a82708867)) (q (w 0x1747fa44ed83b2 0x120202eca7b0822 0x3032240c4910056 0x2e4a278d0030d9e) (w 0x375c2844553850a 0x9e41428cda8c4b 0x1b3e0d98a6a8d67 0x1bc614286f11221))) (q (q (w 0x77413a86730be9 0x1c467d98ae88dfb 0x3b7a395c0231a35 0x824710472d83ba) (w 0x82c30f474d8bea 0x2b3c1ce420b87ea 0x146a1fac7530e7a 0x286a3f6c4cb1266)) (q (w 0x9e45c948258926 0x20c63c48d38905f 0x2a47948a0b0235 0x2ec79448338166) (w 0x18d205bc833016e 0x117c71940bb9fda 0x20ce3638d2488bf 0xf1c5f5867508c5)))) (q (q (q (w 0x34040118c748ceb 0x307c81a484399fa 0xf1c6fb489785aa 0x227e4c985609137) (w 0x22ae59b84bd1135 0x3be245bcc130da1 0x1b5c69748c1858a 0x22cc7e48884919f)) (q (w 0x1e8e3d185bc91ab 0x117a47ccc851e0d 0x1154488445f845e 0x24ee3e78fd89267) (w 0x262e13f83331725 0x4b4516809d0acd 0x24da4c9c9490f26 0xd441854437886e))) (q (q (w 0x1b4c39e80cf145a 0x2f41a282fe926f 0x12bc06a90289357 0x27d617689b8895f) (w 0x335a0cbc1971d89 0x37aa506c46500aa 0x287e1e986df00aa 0x1f2525cf390a5d)) (q (w 0x1ed2535c9cb1ad6 0x76c03e4a7187be 0x32cc13a4a7383b2 0x122e1de848a950b) (w 0x81610281f90bed 0x1d52548c2531abd 0x2a865168b4906a2 0x9c47408a9106d5))))))) (q (q (q (q (q (q (w 0xb146d0427183b6 0x2952548ce811396 0x1a2252ac6970d92 0x1b743ad82b10956) (w 0x191c5ad87bf0f82 0x5412381f30cba 0x381c5a383db008a 0x1fd43e987f90f66)) (q (w 0x91e2e785a90862 0xac627984e70d2d 0x199a255d0471aed 0x3652323c6c1072a) (w 0x355c46b44d389a6 0x1fbc1c98b468d83 0x1f0604f86888eb7 0x2b3e2bd857d137d))) (q (q (w 0x121c49680611961 0x274e49889d2890f 0x205a56dccdd11ad 0x3a545164adf9926) (w 0x2c0e067883495e7 0x29da34dc69b11ad 0x235a1f8c03907e2 0x283c6574b439af2)) (q (w 0xb4c087869515f6 0x253c42388f296bb 0x1b5c6c14b7b90f2 0x187c104812097a3) (w 0xe5450442098416 0x1f24303846f0cce 0x14c7b843958dee 0x125c211804f1b36)))) (q (q (q (w 0x9541298b5688df 0x63c0c587fe84ab 0x4c420085668c0f 0x12be09684ae8803) (w 0x7bc15a83251761 0x106c2c88fc697cb 0xad4134811097df 0x19ec5e641118252)) (q (w 0x27264e488d6979b 0x235a263c4c711ad 0xb2446b42c5858a 0x1aa635488d68593) (w 0x235a355c6ab11ad 0x1a4c46b46958d2a 0x1a5e34b88d68d27 0x235a34cc69911ad))) (q (q (w 0x19ec35745d78bae 0x25ae4b588d68d5f 0x235a2eec67b0bb9 0x1a4446b468d8d1a) (w 0xb5e33d82d68d23 0x235a25ec4bd11ad 0x131446b44c18982 0x134633d84d0898b)) (q (w 0x235a26ac67b09a9 0x132c46b44cd899a 0xb3e16788d68997 0x235a358c67b0d61) (w 0xb4c46b46a78d4e 0xb4616888d685a7 0x176a51fc67b147d 0x2a8c46b45db8cf6))))) (q (q (q (q (w 0x2a5654a88d69547 0x235a590cb2111ad 0x2a1c46b4ad995b2 0x2da65b488d6950f) (w 0x235a5afc67b16bd 0x23fc46b4b6596ca 0x2a4e54988d691ff 0x235a57dcafb11ad)) (q (w 0x2dac46b4c0d9822 0x236e46d88d696d7 0x2e625d5c67b1755 0x2cc446b4b998cf6) (w 0x2e6e33d8b9a9663 0x311a608cc5311ad 0x30c446b4c138cf6 0x307e67188d6982f))) (q (q (w 0x2ee2613ccdf11ad 0x2d3c46b4bb98cf6 0x30c665b88d6969f 0x235a623c67b19c9) (w 0x32bc46b4c4f996a 0x316e33d8d8098a7 0x235a635cd5d11ad 0x393446b4caf9a96)) (q (w 0x32ce6ff88d69963 0x235a585cb0b11ad 0x397446b4cb59cbe 0x330e73588d6996f) (w 0x235a565cacb11ad 0x2eb446b49439286 0x241e48388d6975b 0x235a66ecec311ad)))) (q (q (q (w 0x334c46b4be397c6 0x2c4658888d699a7 0x235a5cecb9d11ad 0x377c46b4a8f951e) (w 0x333e66788d699bf 0x235a671ced311ad 0x3be446b4b099612 0x31be63788d699cb)) (q (w 0x235a675cdc711ad 0x3e9446b4cf59de2 0x347e33d8e249a37 0x3c92692c67b1b5d) (w 0x2f7446b4d278cf6 0xb6633d82d897bb 0x405221fc67b087d 0x19ec4be4d318cf6))) (q (q (w 0x352e33d8e1892fb 0x235a37dc67b0df5 0x19ec582472f8e5e 0x1f2e33d87ca960b) (w 0x235a087c10f11ad 0x3c5446b40398072 0x2d665ac88d69aa7 0x235a2d8c5b111ad)) (q (w 0x2e9446b4927924e 0x355e78c88d6974b 0x235a2cdc59b11ad 0x19ec5d04bbb9776) (w 0x2a2e54588d69743 0x2ea26aec67b1e89 0x19ec1794ba98cf6 0x2a0e33d8a8285e7)))))) (q (q (q (q (q (w 0x235a6b5cead11ad 0x1a8c46b4d0b9a16 0x23ae47588d68d47 0x235a6accd5911ad) (w 0x19ec5fd4be197c2 0x6660cc88d697f7 0x235a446c67b1119 0x19ec5c547a18f42)) (q (w 0x30de33d8c369717 0x235a5f3c67b17cd 0x19ec11349a7934e 0x1bfe37f88d6844f) (w 0x3482607cc0f11ad 0x1ccc46b4d218cf6 0xb6e33d82da8e67 0x235a40bc81711ad))) (q (q (w 0x19ec1af4a5794ae 0x35ce7dc88d686bf 0x235a5c1cb8311ad 0x3a0c46b4ab99572) (w 0x230646088d69aef 0x235a6bcd05311ad 0x324c46b47ed8fda 0x32e33d80ca9927)) (q (w 0x235a45bc8b711ad 0x416c46b48ab9156 0x2ce659c88d69b03 0x235a6cad05511ad) (w 0x19ec81f4da9a092 0x13c627888d69b5f 0x235a388c71111ad 0x19ec40041fb83f6)))) (q (q (q (w 0x20ce41988d69003 0x235a485c67b1215 0x355446b4a919522 0x295652a88d69aab) (w 0x134a158c2b111ad 0x2b7c46b44d38cf6 0xfc61f888d68cf7 0xe6a46bcb5d11ad)) (q (w 0x1b941bc8357047e 0x1d4c1938325060a 0x253c43c43578dea 0x15462a88f1a929f) (w 0x297a340c3ff0d01 0x3e9c45d4adf986e 0x314c4e1836e96bb 0x371e2638d7a98a7))) (q (q (w 0x353e6448ea71a9d 0x1d526efc81f1725 0x173c7734df3856a 0x14944564df78ff2) (w 0x26e47aa4dff9146 0x246443a4e01818e 0x17f47034e0b90ee 0x199459186629c33)) (q (w 0x21d471688588cc7 0x11e47374b2390ee 0x21cc628886c9c4b 0xad47ca4e3590f2) (w 0x2cae59586969c77 0x391e2b784e51731 0x3112726c0710b7d 0x1147ef4e4f9bae))))) (q (q (q (q (w 0x2b3c36e81311cb3 0x36c488899b07ae 0x25243c98e4f01aa 0x397e6cd85ca9cbb) (w 0xe1a732c0bf02ca 0xbd41a44e6b84a6 0x1840428abe8693 0x46255fc0371902)) (q (w 0x3996030854b1cca 0x1a4a737c2a90d2d 0x104c4934e838946 0x3a8e22f8bb69d2b) (w 0x24a753c5d708bd 0x1942f18491157e 0x2a1472286788bc7 0xc22542c49308c2))) (q (q (w 0x33ea722c30b1dba 0x61c45143e587ca 0x3d5c3a74cfb907e 0x333a3a7ceaf050a) (w 0x307c56d810f015a 0x307e34e8e6e815b 0x2b92737c6eb0a5d 0x62756c4a709c6)) (q (w 0xf7c3cc4019895a 0x37a66f481b687bf 0x203a759c3791e15 0x154c45a45278a4e) (w 0x3b1619583989d87 0xc326e0cdc1036d 0x11fa765c85f2026 0x36c223fc06b00f6)))) (q (q (q (w 0x8dc03e4ecd8b1a 0xcac292865e9d9f 0x3b4e07780ca9da3 0x25f276bce25121d) (w 0x11f48134edd81de 0x6643e584d49dcf 0x32a42824ef188a2 0x16f644f85bc9953)) (q (w 0x227e60e893504c5 0x24d60bf816b1875 0x31243c7c1330f1d 0xe7260ec80d100e) (w 0x1d2c5098265065e 0x262c4c985a900ea 0x204c0cc85cf0dee 0x106c20e880d183a))) (q (q (w 0x11443ff800b1022 0xcbe251806b07f2 0x1ffe1138ab31155 0xc5403583731839) (w 0x106c02a80530ffe 0xfe4251832f1602 0x3ac23284630c0e 0x31c057850d18ba)) (q (w 0x1e3e3c788f4865f 0x23cc1ba8369100e 0x13ac0a7498b901a 0x15e45eb81710352) (w 0x128c2b385611d22 0x1a447c45a18b42 0x1c341ce817d0666 0x21c41bc86d30ea6))))))))) (q (q (q (q (q (q (q (q (w 0xdd41b485a1104e 0x181c47943698c0e 0x262c231804f06d2 0x9cc13c8277062a) (w 0x2c20d805500a6 0x215c057850d18ba 0xfe40758607065e 0xcbe06384a308ca)) (q (w 0xda62868c5d16ed 0x21e22d0c82f0119 0x237c12f482f8aa6 0xf432885a10116) (w 0xc8c75d8341036e 0xa94761425f9b3e 0x1ffc42b8d9f04be 0x9dc2488493091a))) (q (q (w 0x3ac2868c5d08c6 0x104419783130646 0x11941b4804f083a 0x97e232836900aa) (w 0x1b4408685fb1281 0x1a2439f901900ae 0x1fdc51687c90faa 0xc6442b82a90dee)) (q (w 0x128c06382770ffe 0x13a425e84670a1a 0x22c42fe8be686d3 0x1b4415288b9116a) (w 0x5f22d0c1b91632 0x19463e8870d1f76 0x2504454878f10f1 0x215c2fd83730ca2)))) (q (q (q (w 0xc542d089db17d6 0x317425180c706d2 0x177427484670a1a 0x124c2468d9f097a) (w 0x3ac23184911262 0x106c197825f07f2 0x11940298055083a 0x2bc2868c5d0016)) (q (w 0x39cc2488dd484bf 0x215c3fb87850a0a 0x286c4508a2b046e 0x31c07980870106) (w 0x2c6c12f80af0946 0x31244b68dd4865f 0x25243c286f30a0a 0xda642b88a10fee))) (q (q (w 0x6a46ea816b135d 0x2774479448d9142 0x123446e816b0b43 0x37543c0448d80c6) (w 0x18c41918d2d073a 0x6dc16288c10632 0x358c13c848d18d2 0xda413a82371a8e)) (q (w 0x21c0418f691142 0x315c25180c701e6 0x133c27583a51ac2 0x97c19780af09aa) (w 0xcbe073800a81e7 0xe9a079c0af01e6 0x24b42ee8ab30982 0xda62fc8a2b1436))))) (q (q (q (q (w 0xcbc6cf896d0c0d 0x5aa079c0af01e6 0x1194197c04f00a6 0x13ac0bf8e9d091b) (w 0x19464af8d61099e 0x21ca3c0c31519c9 0x1e023c7c8a30f1e 0x13544ed82770bb2)) (q (w 0x15420e80af04be 0x67c197478181e6 0x20fc10a87fc8fff 0x1fcc2b388a710e2) (w 0x19a47488707132a 0x6740358c1c907f 0x1e0442b883f065e 0x128c06383f9083a))) (q (q (w 0x13ac6b08f470ca2 0x97c0798ef1099e 0x3cc4af8465015e 0x97e0ce8e9a81e7) (w 0x2282197c49115d5 0xea406384a30c4a 0x2e4a079c0f30a22 0x124482e806b1e96)) (q (w 0x282c5798f2a8ca3 0x3fec0db47818d9e 0x30ec42687810ca2 0x17240908cbb13fe) (w 0x53c247856d09d6 0x24b44cf8f010922 0x3d40638a1b08ca 0x9400e8023000a)))) (q (q (q (w 0x1b5c07980af01f2 0x204471688128f03 0x1b54250483f900a 0x944968a1b0f02) (w 0x13441d180f301f2 0xd1441e48dd815e 0x1462586d10476 0x8e40da82d6907b)) (q (w 0x227211ccb8b1006 0x41c1a28cb91b06 0x381a083c6d10646 0x250456088c702c2) (w 0xd1c090817f033a 0x41c2fd861b1646 0x1ec441e88570472 0x1fdc37987530f92))) (q (q (w 0x124c4a486d30dee 0x28fc1d184eb11ba 0x8c00280c709a2 0x119c3c08a2b003a) (w 0x11942b4856d1436 0x9449680f51792 0x41e07980af01f2 0x3b8426f81550f31)) (q (w 0x3e0451688f31b56 0xa3c45d85590dee 0xf544b1881b11a6 0x13041d38931144a) (w 0x1e0445080c7020e 0x15b450d8467125a 0x2bc07c802508ca 0x3fcc46c410781e6)))))) (q (q (q (q (q (w 0x286c33b8d9c82ab 0x1e1c0aa85048473 0x228425180c71292 0x8c1b48781020e) (w 0x3cc05780f9004a 0xe942738cba820f 0x17f42ff8538868b 0x199c28285610872)) (q (w 0x1f243c387930cca 0x19a21b4c6f71292 0x80449a8121033e 0x92c153815100c6) (w 0x31c6ce82771b1e 0x134600e8023000a 0x20145948f4b0619 0x1b5c268885700d6))) (q (q (w 0x252436986f30e7a 0x109c01186c109d6 0x940028465074a 0x358426a84cf01f2) (w 0x3d408380af192a 0x286a268c0c701e6 0x3cc07c84d10942 0x41c26783a50746)) (q (w 0x8e427a44d1815e 0x3cc05780f909a2 0x119c1fc85bc8473 0x13460128a1b08ca) (w 0x228c29289bd0a09 0x6740904539915a 0x32a43068323109a 0x14e471188d902aa)))) (q (q (q (w 0x22ec46988a1018e 0x6746c987a28a73 0xc8c36881210bf6 0x363c42b81c31352) (w 0x64c651894d10fe 0x8c06388c510d6 0x119c46988af003a 0x328c1b4456d9436)) (q (w 0x15b445188b1116a 0xfe421386c10a72 0x31c50d846508ce 0x8c00288a10946) (w 0x135407d801d004a 0x13a427584d7074a 0x35841978825099e 0x3d40838239192a))) (q (q (w 0x3d607980af01f2 0x3d425e85110b45 0x3a4573846481f7 0x3d428880af020f) (w 0xda607d84f48473 0x31c26acfbb1459 0x363c07d818909d3 0x3cc11c80f106d2)) (q (w 0x3a442d340fb815e 0x6a465d8d930f1e 0x128c0638d8f02a2 0xfe407880050312) (w 0x119423384f5015e 0x2bc07980f113fa 0x2d7c27384eb074a 0x3d4286851101f6))))) (q (q (q (q (w 0x3d428880af020e 0x3d40578eb8820f 0xdc40b88e908473 0x6d416b8a2d0246) (w 0x18d471980bb04ba 0x280c76540bb8bb6 0x20d212ec6d30e7a 0xda6488857d1cde)) (q (w 0xa0413e82ad035d 0x348c49e8c7f1e0a 0x15841b48861116a 0x1cf4020825d1326) (w 0x1b4c51687930e52 0x13a46c788571292 0x83c462800d018e 0x139c27580c70176))) (q (q (w 0x124c233850d16be 0x11941fc810713fa 0x3cc11c80f10a22 0x128c07a80fb015e) (w 0x264c02083688177 0x31c00684d1145a 0x215c67c902081f7 0x3ec45a878f1b1e)) (q (w 0x17ec4578467018e 0x315c25180bb0bee 0xfe408389fd0926 0x3cc11c80f108ca) (w 0x2ee07a8511015e 0x3d405d8eb91b3d 0x3d42888a27015e 0x2ee07a85111456)))) (q (q (q (w 0x206207dc91f01e9 0x38642fd8ae51992 0x1ac409883f0b9e 0x268c0e187f70f62) (w 0x213c369873d0386 0x31c42b8f3b11d2 0x18b2083c50d0946 0x160c8204239945e)) (q (w 0x231c45981390dd6 0xadc15a82391026 0x1f5437b879f0d12 0x8e63fa87bb0fee) (w 0x97613a82790715 0x974415427d905a 0x8e439f827d0b9e 0x3a40c48a2d0082))) (q (q (w 0x177467e80c7001a 0x128c083886b0016 0xf541fc8559015e 0x33f425d840d074e) (w 0x177407d841b18ae 0x3d426380f30176 0x3d425d8511097e 0x3d425d85110b46)) (q (w 0x41e2888cd681f7 0x9ca0c4ca0d04ed 0x17746808675141a 0x79c5068c988473) (w 0x3a4451642398472 0x311c68081e684bb 0x360c12e41e78046 0x1194029825f03ce))))))) (q (q (q (q (q (q (w 0x3c4231823913e2 0x3cc063876d0046 0x13ac05d85dd015e 0x14342888b5f09ce) (w 0x19a20f3c0fb01ea 0x35d211ccc4904be 0x3a4467d85630222 0x8e40bf886b091a)) (q (w 0x25243798793151a 0x14078818910ae 0x13ac05784a3018e 0x14342888b5f09ce) (w 0x2ec07a81e701f6 0x2df45af418981e6 0x79e07a850d0a22 0x62607d81890176))) (q (q (w 0x79e05d80fb03cd 0x28b409180551715 0x6240f38f3508ca 0x31c5af84eb09ce) (w 0x144428680f3015e 0x3aa20c4c0f501f6 0x213c03580751652 0xd3401f843310ae)) (q (w 0x79e3698a2d0e7a 0xfb45f5869106e5 0x118c23288ab00aa 0x31c2d181e7151a) (w 0x14440c484bd0a1a 0x31c26a80f301ea 0x24c44b141e781f6 0x79c07a8189097a)))) (q (q (q (w 0x13c7b683a68313 0x118a0f3c95b0822 0x62607a85110312 0x41a0f3c93103cd) (w 0x3d40c480fb0176 0x3ee5a884628177 0x2ec07a851119ae 0xd1413c85a0820f)) (q (w 0x18c2e48275126a 0x29d42488277044a 0x24e40a784eb0912 0x1194515893902a2) (w 0x3852031c463125a 0x1d2c248905d0c0e 0x18c42b86d70dee 0x41c2318b7701d2))) (q (q (w 0x144407980af18ae 0x215a031c0bb01ea 0x1ffc23241078ca2 0x170c27581071876) (w 0x1b5c2318491029e 0x3c405d80f50a22 0x2bc0798063000a 0x1b5c68f8c98820f)) (q (w 0x53c24784bd0bba 0x289c232846300aa 0x2ec0318005020e 0x18e07980f50a22) (w 0x24aa05dc5691ac1 0x3132079c50f0a7e 0x18c28940f580c6 0x5460aa86c4820f))))) (q (q (q (q (w 0x6261d284131731 0x228211cc0bd02d1 0x2cfc25c425d9252 0x414431284d90142) (w 0x28b40208077075e 0xe444f1836c8143 0x39b4473427d86ea 0x34aa140c1b5067a)) (q (w 0xc1c5c943458a16 0x2cdc0318fd086d3 0x27ca244cbc106e3 0x98a246cd970cee) (w 0x13cc33d426397da 0x2d945bc8cb7074e 0xf1c131448f8bae 0x169a131c41906e2))) (q (q (w 0x29f225cca63018e 0x32fc2f544bf8bf6 0x13561208c5e89a3 0xdc41e3892d1781) (w 0x13a61e4892a89b3 0x142e6bc84cd1491 0x14362eb8ea70159 0x303a287c41f14b1)) (q (w 0x119c25c45398982 0x192c78944b98af2 0x158c08981b68ac7 0x15b62eb8e788ac7) (w 0x29222d1c37b1f81 0x31c031817d0246 0x104c56185728b7b 0xdc447089a08c1b)))) (q (q (q (w 0x18d65c88a008c37 0x192e3168b9f0ccd 0xf1c1b8853b1255 0x40b47b18c868ca3) (w 0x251c0db466983b2 0x133c5b442818502 0x4194608876d0746 0x1b042eb86d90dae)) (q (w 0x2d3a33ac007000a 0x187c60583a11f26 0x7fc36c86d71092 0x175c0f086c111fe) (w 0x131460746778cea 0x53c24a8c0b0cf7 0x7fc005842308c6 0x30441d18b68892b))) (q (q (w 0x1a6c7b38d410dae 0x23fc0ff85d70d26 0x350460847818d82 0x12f446081b70dae) (w 0x23fc0ff85d70746 0x1e3e33b87810d82 0x185c18a8c550d29 0x133c1d38dcf0a32)) (q (w 0x34cc64987810f1e 0x23fc36085d71392 0x2d3a3c0c0090cee 0x2bec6e7861f0742) (w 0x2dac12882c51612 0x7fc2eb878100aa 0x1e0633b86c111fe 0xe840fd849517e5)))))) (q (q (q (q (q (w 0x175c61f861f0eda 0x76c33a88ff03fe 0x1b643c086c10cee 0x1b5c5b441ff8dae) (w 0xf042118009099e 0x34cc63783a7077a 0x2c2a211c1ff0bae 0x187c013800b083a)) (q (w 0x175c32b81b11c42 0x131425e86d9092b 0x7fc6998c6f1392 0x1b5c2eb84230746) (w 0xc547518cd28ceb 0x6c428a8e210c3e 0x272436c8657092a 0x7fc6998c9318de))) (q (q (w 0x175c2118afb0746 0x36f233ac6750dae 0x195c73b82730362 0x272433a82d10db2) (w 0x108c57d83a31a66 0x2fc2139c6d70bae 0x132c0054423877a 0x2da46e183cd0ceb)) (q (w 0x108c59683a10dae 0x2dac02a81ff0bae 0x3704571442384e6 0x1b5c16882cb1b7e) (w 0x1b641e58ad90016 0xe8c1d28afb165a 0x175c5b580550846 0x2d3a211c27303fe)))) (q (q (q (w 0x18bc1d286778db2 0x2eda3c0c2730846 0x1e3e2eb81b3058a 0x1e3c12881d705a9) (w 0x37223c7c5d71ab2 0xf9c30f874d0366 0x36f23a6c5d70f1e 0x1d346598ceb0366)) (q (w 0x132c00588490466 0x2da46e18511079a 0x175c1d386490dae 0x9cc211862f03fe) (w 0xe8433b41ff8f02 0x19de13984230c5e 0x1d360d986190d69 0x1e0433b8ad503fd))) (q (q (w 0x7fe13984230c5e 0x332139c59f1569 0x3e242cd40cd8192 0x24c12982a08847) (w 0x18bc0d88ebe8c5f 0x1b640d0806104c2 0x2d5c81580928c5f 0x9840d086d90c5e)) (q (w 0x34d2317c061074a 0x2a1c0468a9b0106 0x754100820710ae 0x267466181b71abe) (w 0x55c0ae8383070a 0x9ba046c13f1286 0x63c5c941578526 0x128c28b415d851e))))) (q (q (q (q (w 0x7562f286890752 0x2a137c58d0b95 0x19de11982291cda 0x5223c0c4bb074d) (w 0x29820a4c5751942 0x8bc6a745698ad2 0x1e8e24989fc8f1f 0x165e2cb84e714c1)) (q (w 0x1412412d00d02f9 0x10416f483d9e9a 0x1cf43ce830f1d4a 0x18646ac42df8e1a) (w 0x1f947fc88d2907f 0x149a427c6f70f3e 0x213c60d8ebd08fa 0x3b5a427c6f70f3e))) (q (q (w 0xa341c0857f0726 0x15ec57e43938512 0x1e94450489d8afa 0x3d42455c3a9078e) (w 0x297453748dd81da 0x1a5246fc4c7102e 0x324c5b644bf897e 0x2e2433a48e1874e)) (q (w 0xcac50446758a2a 0x23fc2fd88d910d6 0x23fc36081df0d96 0x23a65c483cd0a3a) (w 0x266c488857f1999 0x132c59c8b68923f 0x145249ac5d70012 0x324c4708947897a)))) (q (q (q (w 0x11145898e6691c3 0x2c02a823116d6 0x238469988e9126a 0x2c240db49358bae) (w 0x34da4adc5d7160e 0x6dc41f81f903fa 0x27743a78f5a83f3 0x1a542fd889717a2)) (q (w 0x7e40d986a9176e 0x18f4324844512b6 0x24a452b863310ae 0x105c118822b0466) (w 0x34cc0048a29009a 0x7e649a85d711c2 0x2c33a84cb1065 0x7e6474893503f2))) (q (q (w 0xf3483286910a35 0x3b245a441fd9712 0x8ae37b874b1d5e 0x105e4458f8d0aa5) (w 0x11164358ba311b1 0x31f403c80730db9 0xc241d8809b05c2 0x5844688ec9061a)) (q (w 0x1bbc20b844510ce 0x1b92039c22b0fee 0xc341848eff05c2 0x9ec13f826700de) (w 0x1fdc11583b10dde 0x1e676488d110ce 0x2284222c0c71251 0x4ec2eb8f848c67)))))))) (q (q (q (q (q (q (q (w 0x2e945f081fb150e 0x99c16f467581ce 0x3743698b9300ea 0x1d3e79f817c85bf) (w 0x104096801516a5 0x393c51686250a46 0x3a0442b4833895a 0x1045558756907f)) (q (w 0x148455885610ace 0x406a44bc4ad0a52 0x3bfc56748e1866e 0x266c2368071126b) (w 0xf64255495b9222 0x3b622dac5b5159e 0x48c3c7495f9d1e 0x26cc0be498b8f3a))) (q (q (w 0x344c5b749a38616 0x8c1e686c09353 0x32ac3f348e991d2 0x26ce1e38c3e935f) (w 0x26f61b885491a3d 0x67c6e282070235 0x2f324e4c0b90a86 0xc424f1c3850452)) (q (w 0x253c5a443118466 0x2dec13287ee93ff 0x3e1a132c94f10f2 0x2dec157823f03de) (w 0x28b43a187ef13fe 0xabe423894f10f2 0xfac48d844317d1 0x2b6c5478b430bb2)))) (q (q (q (w 0x211e05980b10156 0x340a4a7cb5910ad 0x34f415749339266 0x27fe7918b46855f) (w 0x231a500c0e514c1 0x2afc7324a278b9e 0xebc555890e9457 0x1c7c82681cb08d2)) (q (w 0x1dc49986e90dd6 0x1ddc03d8a2d025e 0x265c2d14a2f9292 0x27e442b49979f3a) (w 0x28fe28e87a493f3 0x272401d83e918cd 0x268a4e4c0e51b8a 0x295e43c810d056a))) (q (q (w 0x296607182d119a9 0x1b0c2dd82e31139 0x1c141eb88fb0f3e 0x16bc4868acd0e12) (w 0x64c171c0dd0f3a 0x25bc46888671d92 0x25be07285148b5f 0x2a2a52ece1b0331)) (q (w 0x307c3aa408d811a 0x3b43f64a63922e 0x9560da82548fdb 0x23b24f1c1b513c5) (w 0x61c3c841818302 0xdc461b8ac4830f 0x15242a1828a8f23 0x23b60ef8bb88517))))) (q (q (q (q (w 0x15dc091814104c9 0x29d622881990836 0x1ac40a893114f5 0x2eca40aca8110ae) (w 0x50474e881513ba 0x215c22881990982 0x118240ac4c71502 0x130420d8815144a)) (q (w 0x29f60088b1c902b 0x24080844314f5 0x5042288199102a 0x1e2c02d4a8d99de) (w 0x6943358fb71a0e 0x2fa431c8a6101d6 0xe9c54985d91c6e 0x29dc20d8051151a))) (q (q (w 0x240a081011dc6 0x11440cc8cef102a 0x1d043a58ed480b7 0x48c53a887f06b6) (w 0x276c42b89dd1d3a 0x13cc34b82a900a2 0x16c2308443074e 0x5040808ee30836)) (q (w 0x205422881990012 0x415c439466b99de 0x1b5446c8e9f1f2a 0x1a5c154866b0c6e) (w 0x119c22183a709e6 0x1f9c23088571142 0x29dc02d8c6f13b6 0x20540808e9d1dc6)))) (q (q (q (w 0x33bc09180510282 0x106c00484510332 0x262471e827480b7 0x3dcc5f7410183b6) (w 0x2b8445081550752 0x89c2fc8b850c22 0x6545a3884d0372 0x8544a487870506)) (q (w 0x106c080885700b6 0x21fc02d85dd119a 0x65625186248203 0x1f2c31b81011035) (w 0x1b7a080c05b1f8a 0x89e20d800509f6 0x20a2141c6d912c5 0x14fc3f288b911c2))) (q (q (w 0x21ca221c51d1782 0x2362308ca2d1a7e 0x1844002807d0daa 0x1d4c2218515018e) (w 0x12ec4a486d3131a 0x121425d8bef0306 0x2b842308467144a 0x89c4508a650c6e)) (q (w 0x193a080c41b0202 0x51c5ef42278c3a 0x13d2080c41b0202 0x176c7e28d211502) (w 0x2431b81010f9e 0x23ca02dc05b0836 0x110e533810184f2 0x48c02d8bb304c9)))))) (q (q (q (q (q (w 0x16e4ee844310ae 0x2bdc24880650125 0x16c0bf8d831876 0x3574153404b8096) (w 0x12e0258cee80b7 0xa9e20d80050dbd 0x12e025814119dd 0x12e025814719dd)) (q (w 0x1f9c00280511931 0x106c5ef804b0836 0x51c6c185a08887 0x13d653382790282) (w 0x7d442e881f05d1 0xec2b789dd1876 0x1b5c53b814f0b92 0x239451d84f51a5a))) (q (q (w 0x144091841b08c2 0x2407c81470282 0xee221804b000a 0x13ac0fa8ac70235) (w 0xec5ef444389ca 0x12e451a403b8836 0x6d44f786370306 0x131c59782b105aa)) (q (w 0x38dc2ed8ad5124e 0x243e7863917d2 0xec42b804b0836 0x51c0a080510246) (w 0x2464408418399de 0x2b403588131652 0x18dc23286df0752 0x51c025841b000a)))) (q (q (q (w 0x215c0c185d919de 0x2b46b242b18076 0x33bc0a381830bb2 0x18fc20342d58096) (w 0x1bac6da85a90ee2 0x21944338e9910b2 0x1eec06e80d51b0e 0x1ff442c44078fea)) (q (w 0x5040918e99106e 0x33bc0a386d30dea 0xec42b81830096 0x17fc3b489188973) (w 0x21d459181c30dd6 0x2f3a272ce3b10f2 0x139443b884506f6 0x4420384b901a6))) (q (q (w 0xb543fb8a2d0f62 0x48c01f855908a2 0xac401d88570282 0x12c67781470306) (w 0x139415b830e880f 0x21d443b80750386 0x1ec4369873d0222 0xa9c27d81790fee)) (q (w 0xac4203886b05aa 0x12c01f84510306 0x51c091803b10ae 0x50474e403b99de) (w 0x374516418399de 0x48c158c86b054f 0x1f9c450818305ab 0x12c677841b0076))))) (q (q (q (q (w 0x12e2d388ba8077 0x60e01d8ee90015 0x2aac291851f0f31 0x1fe43ba890f1206) (w 0x93a203c6f70f3e 0x9143da441b83b6 0x2d2c5c9846d05d6 0x64c82b89171412)) (q (w 0x21ac19588a10973 0x13d6263857289cb 0x21ea2d0cd770159 0x397c40d45a78056) (w 0x150c74e818f1902 0xe840bf818b106a 0x64c45d45c9874a 0x2a2e4c5c90bff))) (q (q (w 0x2fc05483a70786 0x844f4800a8c23 0x18445348119074e 0x64c45d8c670a2a) (w 0x20d4480817f1d3a 0x172683185c90316 0x9bc08c80a9099d 0x206c6cd80371d3a)) (q (w 0x152c0bf83a7031e 0x2c059816a8c23 0x63c40d802b010a 0x7d427585cb1d3a) (w 0x17240bf861109ce 0x1acc78440858a96 0x81c0db8375049a 0x46417c81730646)))) (q (q (q (w 0x2c9c51588d30236 0x3a7436c80bf0b26 0x418c042854b02fe 0x3a74515808e810b) (w 0xe9c8318d9b006e 0x28e470d420782fe 0x4fc44882f5070e 0x97c08d832f02e6)) (q (w 0x3a7405f85931456 0x81c042854b02fe 0x62c41a4085a0c6 0x277a042c085040f) (w 0x86a197cbd91a32 0xffc71f86270486 0x139e11d88568487 0x184670387b30ff1))) (q (q (w 0x1b540d8878b044d 0x3bcc4d082bb046a 0x103c1d084850c92 0x21fc03d8198844f) (w 0x6dc36b8906846b 0x355c33b83850706 0x2345d68cc313d6 0x50c6a986748577)) (q (w 0x9342ec8be11aae 0xcfc65981b70452 0x23415d83430676 0x64c74e88351176) (w 0x2972126c2cf0316 0x93c36942bb9462 0xc8c52e85d903b6 0x357a19fc87f1962))))))) (q (q (q (w 0x215c117836b1472 0xcfc43f82cf046a 0x2e7412982ba846b 0x330c3d0831a8577) (w 0x57c34d433f859e 0x9e451885d91bb6 0x22bc3f9874b0736 0x5f44bf87070e0a)) (q (w 0x2a2c73481230016 0x3a0406388eb06ea 0xb3c661831b067e 0x376c0af433f94ba) (w 0x7644d38cd9115e 0x1e3454389b91142 0xba43a580c701a2 0x2a2c1ba81230732))) (q (w 0x20d411082bb06d6 0xcf41a18341036e 0x114419f8323046a 0x66452e82cf069a) (w 0x15f849a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,6491079259499060025380550817792010),(12,6937391256114866212516770131591240),(24,6752269527285920596103),(25,65289410570967669760229511),(28,995415378846400626),(29,14698537099),(37,8264555720170210017302),(43,1121499123834839191),(45,594267440659900176538755268723),(46,936862535705043083),(49,14161666199),(50,1013423727491358865),(57,74962256289203565623631904),(60,9150666024533581226016),(62,1035928528602734689),(64,8080597252170094690443),(65,963884132261617799),(66,123708749561889),(67,136903090692231),(70,842273747042017394),(72,71032730763038616022532234),(76,14316114619603850887185),(80,34458186293667916167774230),(83,1008920128266493985),(86,8338914727845095194738),(91,4381463517766556177396218415202451),(93,995413179554685074),(97,4462655047742850250367179798225035),(101,6863013050369096867955),(102,224851805790218),(107,11437373171306787553299),(112,118477903405421912725274630),(121,977399330532171927),(122,972895730905194647),(123,12618090910408166268998),(125,8302021239699354017990),(126,10552519497145412935712),(127,121510599196879),(128,11878760480),(131,972895730905170071),(134,1080983769819512859),(135,124255217016946),(136,4243016879570935824406),(137,1085468127255675049),(138,213860044914694),(148,517946396431958042),(154,1824007880823758854),(155,911193692718559914615343013959),(156,27202970889757340920266758),(164,8117553791813754781834),(166,544759510679549847462585991314),(167,123709286916303),(168,113648177637759674756169784),(170,136354475982937),(171,788225053955506321),(173,8855473096556791849002),(174,7583760401),(175,12550856818),(176,8855473083357954695207),(179,1035949424760234190),(190,157232310468630),(192,67707889498576275437781052),(193,1058466873409659014),(195,53332421337117),(196,8670960626972396986483),(198,55315034689386229911437448),(200,1585329197751664657),(202,116004315774998),(203,53332421509149),(204,102816619053134),(205,1080990362527006776),(213,111234457600773039487164461),(215,222104838832168),(223,11437526317883373985814),(226,31131758528153741401669642),(234,61484056442545548688442607980019204146),(240,8523413684433464967302),(241,6936818045462168944774),(243,64080706283422559432220811),(248,175925820325917),(250,7859263322892843270280),(251,1612345298024603689),(252,1058472920454709362),(253,8338910223695779127410),(254,72544072541012140537995378),(255,1058472921126355058),(258,127006882013353),(259,1245217),(260,614090803631881119930512515220),(261,136355549880457),(262,7416487435123968778406),(269,17531121683048928624328710),(275,72846451569883784362279086),(277,9150666024530091565088),(283,1053944579668435079),(284,56826191963904516446953612),(285,1053944579131490442),(286,968389382498607239),(289,60149737269758787654810196241998233606),(291,284759156212289103443089768486),(295,1950154857059385376),(296,1058470170803470504),(298,66498742295524109997809816),(299,846853145309220564801958363154),(300,8080516178031825469574),(301,72544293924472767756083348),(302,127007485771862),(303,66496713050082214595928203),(305,8892389116448727556303),(306,8855274910680699232282),(309,11142090152090762821673),(311,8302021240248908120221),(312,8523238035801391882410),(313,579423646312085170754906849436),(318,93698650796019503876988961),(320,1121499123834781831),(321,16174415905),(325,1080983222010191984),(328,109412029908202684592807978),(334,8892267487368991449233),(335,1085466478122467473),(337,13577312588992681992237),(338,1117019163707097185),(339,47832447057946),(341,17833685210871661313736710),(343,8855274910680901091346),(344,100061396860954),(351,34456525915544701768908806),(353,968375087236817043),(354,100617462112370),(356,102816485367922),(357,99517816004722),(359,102816619585650),(360,100617327632498),(361,102816350888050),(362,100065960714272),(363,819754100241612915),(364,569516195771272647961903939699),(365,837769598262763635),(367,34457595853725325345546272),(369,20106885871129542798877218848020627482),(371,113652751966364216383438932),(375,1819487788522111016),(377,616564265231618840321659682931),(379,7969808679346279465096),(392,1080993118353318027),(406,102266997989527),(407,886430053425704782943010357286),(412,1058466322848080019),(418,1035947225468428422),(420,1116996623853338792),(426,7505387856700126030729720984199195),(427,1072173342002614473207792746519),(431,11585073224686030372890),(436,247724370401951767),(440,127008090284239),(448,2250764014361208225820),(452,12685099164),(453,53330005327897),(457,279803768687307354207523602481),(458,4464621020979418177569),(459,17833685179344264362016774),(463,8670938089180433309847),(469,26297235985448724523532298),(472,66524144861216),(474,1085496714557874315),(495,31737734264651877200789532),(498,127008157278374),(499,131957033328807),(501,1058466323519627468),(503,53198934889711963091337350),(504,8597196169775274377330),(505,455612715245090992391564951686),(506,1950106471165780000),(512,1558295504352829451),(514,1558304301049856011),(515,240187571662398902717919789084),(517,56831271429371022594851252093598687308),(522,1053963273782313099),(523,74962256181103973447884832),(525,15975920799963452735520),(528,13356496605560697380906),(529,56523739202121217682391154),(534,1630361895557537869),(537,1035930730847658123),(539,4021867634162894471208),(543,1067473522573025395),(544,111611974221965),(545,527426234951974958342899630214),(546,127008023109655),(548,118210990121095),(549,1121523314097250473),(550,102816485187731),(556,1504246261309063238),(558,69521130730605173451858054),(559,1080993118353318063),(567,37389000051368593396386383260223217809),(570,1080987069696835665),(575,12396644407632368042031),(576,8301967166263362986119),(577,12214804537),(579,7637875372410832879761),(580,1121523315238363340),(581,1085494517682487497),(582,1085494517682266247),(583,8892389116448727556210),(586,2765619115073187683853327991137435515696070770),(588,72845861093901949281116299),(597,481935193277063238),(599,12766687180113188610067),(604,299615343193583924727434043448),(606,118211795902578),(607,113647624244424871515144248),(608,120410819158130),(610,117112149532786),(611,120410953375858),(613,118211661160562),(614,120410684416114),(616,13208656980176230170694),(617,539807147055739804713321906291),(618,32038784983802034270830602),(620,136904701567183),(626,529893347403551748361854582863),(627,1053944578527281198),(628,977399330868158599),(630,8892172917275381571719),(632,1121514516997365874),(634,990912328974418034),(641,1540279456911474758),(642,1540279456911474710),(643,1058470171138973835),(644,1540278906820018198),(645,8671010166567827824754),(646,594282251772267059997515833458),(647,1058470172011749515),(659,8264825971336050040848),(663,1837521980254421017),(666,132506654728361),(667,36271058496239748084465688),(668,1121520566727778418),(677,123709622419609),(679,8302025738900263403673),(680,75263048690874751508447377),(681,62126165450784),(686,103371201177185291808202822),(688,1558296054712647754),(689,72846451511323793389117610),(690,1558296054712582170),(691,1558295504352788506),(692,8154447287109207810198),(693,2914851306263646896160),(694,74962256311735307723989106),(705,1837521980522823709),(712,121510733349021),(714,8301958157414907936913),(715,8265136760400725508246),(716,74962256262121486197055520),(717,6936818041063652671602),(718,355816809846669344),(720,8338914727844826472562),(721,172627285393437),(722,12987052816778052313120),(723,7564079388916471439495),(724,58830449360938),(725,12765628834750780792858),(726,11437526324480443850790),(727,337599989369234147796974197076887503298586),(728,8634067138824910782578),(730,117269752542751101043810383),(732,824256598410469415),(733,1585320401323098144),(734,10552596076484711604256),(735,34759827421229969580310534),(736,557139818504521028891992793228),(738,136354475212833),(739,986406529787338887),(740,118207567446049),(744,8195009592078595304595239553302568),(747,129208120270962),(749,15436898419),(750,15705333875),(753,8301967166263631487121),(767,1835041),(769,11585037213481465954351),(770,13208413748962376736809),(771,10201727009),(773,14462751814677760114728),(774,4766911016672049768654339180806282),(775,891425031574052344718489354278),(776,517972787999858726),(778,1085494518957334697),(781,1040453024387555530),(786,47834259308566),(791,557139516273268787217863680047),(793,127007485247511),(794,71031328720404924974973062),(802,13429720619805338624043),(803,931042135182645058132087799841),(805,61151830471711840399111800002974449738),(806,50583642456090),(808,127008694264015),(815,4464621025927824343072),(817,7464223873909382567510261274902572),(820,71032730817071915745009831),(822,129207784317098),(823,118211393142934),(829,1121520566324584562),(832,7343088965789655503642497999257626),(835,986406530055225478),(837,12987052816778924843040),(838,134705409581170),(839,134704335896755),(840,124808731189362),(841,134155586912370),(842,134155586650226),(843,134154512908402),(844,1099002567986659442),(845,124258908258418),(849,75262532168530987465097330),(850,112443752355270242096021554),(851,136905641074802),(852,136905640812658),(853,134704470073458),(855,136355885252723),(856,136355884990579),(857,11409432625),(860,7416487435122425118868),(861,104878779481598909382877239),(862,118211594076249),(863,972895730301067417),(864,1058472919313989746),(871,131953543487632),(873,432),(878,213856219643910),(879,1035945575932575878),(880,216055242899462),(881,1441218403963764753),(882,213308745809960),(883,34456636623030742931537938),(884,222652312666118),(885,224851335921670),(886,224853617901608),(887,3449143),(888,4464621025927287398432),(889,3514655),(890,3547451),(891,413),(892,1013430326910378119),(893,71032472508611137922719859),(894,1085494518957334663),(895,896319142465953906),(896,3514649),(897,1687599),(901,1117015865104793657),(902,3547423),(903,216057524879400),(904,9150602992287317287026),(905,1687696),(906,216059672625224),(907,3187043),(908,103366643826827),(909,3186983),(912,3186987),(914,70729835076710823032340616),(915,3481903),(916,3547439),(917,127008760848519),(918,9150666051479267565703),(919,9150602976892342558834),(921,8523287577596651708530),(922,3383607),(924,792375319070627035314632597536),(926,3547447),(927,8634112177563386011744),(928,3383611),(929,32989308665882),(930,1058466323385409671),(931,7859263338288086687922),(932,116010826260627),(934,1103510017314291881),(935,14943150779229098213398),(936,2892097),(937,3547457),(938,30790016974870),(939,3099395317538511470598),(940,3187015),(941,2176927492972508094490),(942,3252597),(943,222656742391880),(944,224306009833544),(945,3285347),(947,3318087),(949,32039633624114613744893962),(950,972895730300936330),(951,3318091),(953,1040455773166362759),(954,3481935),(955,3514703),(956,9150639005139001606187),(958,34457559077345613054541842),(960,986406530055766216),(961,12415533088),(962,3449175),(963,3514711),(965,129206173704365),(966,3383643),(967,129205167055002),(968,69823509831548701609443443),(969,3514715),(972,3431499767861029175324),(974,1288077325875019802),(977,1085485721588998279),(978,48384350666807),(980,1824024375511933004),(981,3357699279667998572614),(984,3449191),(985,3481959),(986,33853797224871843798065196),(988,36271648864101102147436584),(989,3416427),(990,3481963),(992,13651108582383788711955),(995,3948067152569081397327),(998,12987052816778589241376),(1001,3416435),(1002,3449203),(1004,1121514516997619865),(1008,1441184320109936669),(1013,13825851536),(1014,1040449723704696946),(1015,32989308600346),(1016,69521389070625237620080840),(1017,3416411),(1018,416),(1019,420),(1020,424),(1021,4243215057748501389391),(1023,68010194835032369567793291),(1024,554663031952743786333545431062),(1025,8633918497494601515146),(1028,113259361976353),(1029,871584749544235018415329902624),(1035,8670960626972531286130),(1039,136351656902713),(1041,9150512885652569923662),(1042,2213875024315052933142),(1047,8855274856800871374880),(1048,1945603423374819383),(1049,284757040223115861970487869462),(1053,927827290380279867),(1054,56826383301802037027020098710056026118),(1055,1040432681274720302),(1057,8523413693780991590574),(1059,8486488680432690946162),(1060,129207784300683),(1063,594278926598772041047759052832),(1064,1053958323832209555),(1065,8597025012095827361942),(1066,136353267695736),(1070,117659959230487),(1079,9150593984536695742522),(1094,7505070978810781986970028349177906),(1099,471006293541859169428238257925715126272006),(1101,1040449725651345608),(1102,35365286518277006391050292),(1103,8892299034010014236811),(1109,1040445326731444279),(1115,616567892599378012461369319538),(1120,68312352552513623454531698),(1124,71032730844111107171762350),(1127,1013412180940767289),(1130,70730425516595134570651674),(1131,1117016964952383602),(1133,986407080079966322),(1134,8523382168583600005267),(1135,8670983145520625279090),(1137,13893189713),(1138,13893189833),(1139,1121499123901980838),(1140,1058472920454586482),(1142,69822329095781459772366963),(1143,9150621011627119288416),(1144,9150621011629736509529),(1145,4026925088),(1146,1288079525166710806),(1147,113813212446865),(1148,792299458421976331781299970054),(1149,3449209),(1150,1008908577555570715),(1151,1058473471284658290),(1152,119311441690777),(1154,13872496542763753201752),(1156,3088695),(1157,8523409193480435769459),(1158,3579064711049474424854),(1159,53332488618016),(1160,53332220182560),(1161,3099395317540793450536),(1162,36574212409954727564607520),(1163,66528238829624),(1164,517972787932479526),(1165,1058466873409683663),(1166,12618505302596712546326),(1167,72543592885088743304986653),(1168,118211393020039),(1169,9150666051479267770566),(1170,13208332681418425950255),(1171,990912328974811250),(1172,127008023109782),(1173,119311240388806),(1174,13893214406),(1175,544997684231667760),(1176,116562259992721),(1177,3579064714900919287830),(1178,29319882629919619663716362),(1179,2250768520160596983833),(1180,129205167055014),(1181,8670987648569691291822),(1182,11142297321521979711530),(1183,13893156945),(1184,1657386792259289135),(1185,846779546565165170),(1186,1441214006924009504),(1187,972895731307430002),(1188,428),(1189,7932924208295196278922),(1190,50031738748950),(1191,6936818031165765992494),(1192,13960339527),(1193,409860005374984217),(1194,828762948696744083),(1195,6789226010846232313882),(1196,108205613165563492789141574),(1197,29319808829436374234169367),(1198,1040450275608043655),(1199,6863017558367844589683),(1200,1040440377856114857),(1201,15033565217),(1202,129204361732241),(1203,124523824041332732282142752),(1204,1044962120431952007),(1205,842271545871089778),(1206,123708951281809),(1207,972895731106128019),(1208,1396182408629731366),(1209,11806461172968749006865),(1210,136355885252793),(1211,13577348635934796931113),(1212,109962371203209),(1213,118211527385238),(1214,8043748803866770071667),(1215,986391134678147211),(1216,11409866798),(1217,120410483581133),(1218,2629947),(1219,29017319088589939268976656),(1220,1044962122311065775),(1221,86446866914429972905386016),(1222,3514721),(1223,3579082725449796026397),(1224,120407060603014),(1225,50032745381907),(1226,3416379),(1227,436881602803638294),(1228,707150362641645626),(1229,53332488683552),(1230,102814874558598),(1231,1013431426891784399),(1233,2066283061724913549334),(1234,1843312),(1236,1040449724912812182),(1237,75264635128894884081279129),(1238,2066283055127843782678),(1239,70730683825120790693068938),(1240,8486322025807343886470),(1241,74962256293718162717466831),(1242,963870386218524806),(1243,96768768712843),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,72544072590571531473723507),(1247,213310893555784),(1248,123624987840968476690931730),(1249,842269349062525062),(1250,986407080079843475),(1251,32438948806682),(1252,4564077015904263599206057160867974),(1253,127005875372207),(1254,100617461899411),(1255,136904835915888),(1256,127008023118031),(1257,968390482010407057),(1258,121508719665298),(1259,8634062628076712550547),(1260,1044962120432017583),(1261,127005875364010),(1262,12483526717),(1263,13208413754460270542886),(1264,238046415110166),(1265,8670811987840976789619),(1266,102816149790859),(1267,8670987641972487217325),(1268,118211795427475),(1269,842274297670213779),(1270,8855446081008020537488),(1271,131957301846188),(1272,1080987070167130256),(1273,127007553347719),(1274,8523229028602338467990),(1275,120410080493651),(1276,11140472878),(1277,968390482010407111),(1278,118211460325511),(1279,234213021965402130),(1280,8154429269961918849171),(1281,8486484158686758821927),(1282,3039543),(1283,65289669010057027776749704),(1284,66527433523256),(1285,102816753819802),(1286,1053962173465280683),(1287,136355885252797),(1288,1918659564040838266886),(1289,32340684347767820887670790),(1290,467996951341241270804879163528),(1291,1117021357562339383),(1292,828762947891413043),(1293,114363102060679),(1294,136349642858551),(1295,579425459663930110100767072390),(1296,8486470650642897944723),(1297,8486488680436113793171),(1298,132505379938511),(1299,8855491060922825105507),(1300,129207784136843),(1301,68007981018575742337949837),(1302,2147696662),(1303,1967609156999509520645767469121554),(1304,129205167063215),(1305,986406529451647123),(1306,123154966773807),(1307,990912328639144083),(1308,12685009069),(1309,11745444009),(1310,11585073225236054728730),(1311,119302850658359),(1312,132505044328583),(1313,1044962121572802695),(1314,13355960682153647882282),(1315,481918149437308975),(1316,1058466323049865370),(1317,29319734988387194905903110),(1318,8523409193480704622799),(1319,1040445877024604298),(1320,972895730905194646),(1321,1013428127551529110),(1322,7748465774756885626994),(1323,4868318102952823195198354429837334),(1324,1121496922798055538),(1325,1013431426891849943),(1327,118211594215559),(1329,63473070155292609173970966),(1331,96768768565387),(1332,65289410557456870878118033),(1333,824255500577087585),(1334,1013428127954157718),(1335,123709622509772),(1336,33853797224876791600390188),(1337,824254950284402785),(1339,123709890977992),(1340,65289853522512868277403784),(1341,114363102093451),(1342,224855966539786),(1343,1058442130840764550),(1344,7896138809287613046923),(1345,75264487744112170787610739),(1346,596757828733772546724802691217),(1347,842273746773524594),(1348,100617260679225),(1349,842273747041992818),(1351,986407080079573106),(1352,8892371076209278574706),(1353,124259646742642),(1354,1017933926604423282),(1355,1058466322915647686),(1356,118211594494102),(1357,118209782145162),(1358,96767426256942),(1359,120410617782426),(1360,265743168031686678),(1361,1017928977057505394),(1362,9150666051477992497287),(1363,12618036865013211848759),(1364,27506272503542194532073478),(1365,1504253408134668358),(1366,6774587279018832520536411041497158),(1367,481935743771099215),(1370,8634067138824709456076),(1371,109412682498185),(1372,8634044614227690414194),(1373,12765628837499559862301),(1374,12175256457150223441930),(1378,1040449725517127830),(1380,32039965665507386935296006),(1381,1099002566443196530),(1382,3209985700644520198170),(1383,1747449987975569480),(1384,968390482009923719),(1385,1085494518957400233),(1386,130306356666570),(1387,100617126207534),(1389,1017933926738837618),(1390,65289853400927223210492040),(1391,65894464024291018871464051),(1395,1058459725509836934),(1396,118761685926023),(1398,7140022254965532469084536254709792),(1399,517972787932512298),(1400,109413756493959),(1402,3579082731498519478331),(1403,10470228001),(1404,1080993118353580239),(1405,124259109585010),(1407,13208413754460270772294),(1409,10200997911),(1410,8523413677836462268531),(1411,1121523315976364201),(1412,1121520564311597170),(1414,8560329705974331457736),(1415,1040455772629491847),(1416,8338770595064497520754),(1417,129206576603275),(1418,1058469621718966407),(1419,98967926169768),(1420,1080992019110232231),(1423,614085967264501865862003212471),(1424,1117016966630621298),(1426,1396163716999209010),(1427,73752592536779443454320793),(1429,7748434218219788238904),(1432,9003029041347177382002),(1433,100949475365906288218857546),(1434,98416425255046),(1437,11806425144171730042905),(1438,1040432681274515591),(1439,186368428949510),(1440,936836693155217457),(1441,8486470661086043594866),(1442,1040449725516931207),(1443,26391433527334),(1444,4026990624),(1445,6510051384),(1446,1080993118353596618),(1450,4746628607068213612765908798103718),(1451,544757697290793403921059741836),(1453,4132561606655254822952),(1454,136354475475033),(1455,8043753311868605218931),(1456,1085494518957662409),(1457,1121523315976626377),(1459,824258249557745814),(1460,9150643533480191475826),(1464,3579082731498989117472),(1465,436899196801646618),(1466,1058466873409249419),(1468,1085496717980950733),(1471,1630361895557636173),(1472,53330273763357),(1473,8670956121169920614514),(1474,127008761258150),(1475,1040432130981847179),(1476,1040450275608019079),(1478,972895730502393991),(1479,8302021240799134081227),(1481,3758489632),(1482,118207768879242),(1483,63475173277808086433841299),(1484,8117553798412569755763),(1485,8670983144970533838963),(1487,96218407903275),(1488,70730056608798486438461555),(1489,544997681010171936),(1490,846779546564911218),(1491,118761684885527),(1492,579422134970316159343226077299),(1493,579422437386274564424498511987),(1494,842274297670320242),(1495,534854176828936409132123234440),(1496,6368939076971017257972522568499240),(1497,62126433886240),(1498,13651113095329265180691),(1500,6863013045421294633075),(1501,69823546729544850863652978),(1502,1540294300318351379),(1503,1085496717980852429),(1504,136903762043084),(1505,71032730754029767500349595),(1506,1121523315976560841),(1507,8560329705974532849870),(1508,136903761952921),(1509,990912328638898323),(1511,517946946456313882),(1512,16711385121),(1513,842273746773524627),(1514,968376736504135827),(1516,544997684231733304),(1517,7674534665130150518817),(1518,1017933924591100018),(1519,120410416431258),(1521,1121511768487010418),(1522,6368961373794408245402899765927982),(1523,70730646958599258543751206),(1524,129207314809039),(1525,1044962122311327951),(1529,8670987639222433071242),(1530,33851841631294956146851856),(1531,13893156939),(1532,112443752355270242096283730),(1533,8117553798412234236019),(1534,986399382491603098),(1535,534854175943384603354314457224),(1536,1040445877025063113),(1537,224857711607857),(1538,129207314800721),(1539,842274846687944858),(1540,7674750846158937096327),(1542,1121520566459342962),(1545,9187460451637516640371),(1546,129206509478033),(1547,990912325082046578),(1548,10551947485560669921312),(1552,11806974655902626807840),(1553,132505044304017),(1554,1053944579131490439),(1555,1017933926738862194),(1556,930967483754975380807849967688),(1557,127007486197895),(1558,990912328840200339),(1559,1040455772629557383),(1560,1121520564580032626),(1561,1044962121035858055),(1562,1044962121035997319),(1563,981904029939548275),(1564,12766200861180407021594),(1565,10470162465),(1566,1040449725315375251),(1568,12766200861180407791708),(1569,56221876731642479375466634),(1570,12618090910408166268950),(1571,6899902034917157068915),(1575,71032915275520298536501362),(1576,508960090113040416),(1577,6936818041062712983666),(1580,8375664079363223412871),(1581,56826413437437135541125235),(1582,972895730905047175),(1584,102816082641050),(1585,1558296054712647739),(1586,8301872591221211914298),(1587,1013428126947156118),(1588,100617059377297),(1589,1098981675721973874),(1590,1058448728716075162),(1592,70730204169238078947467402),(1593,123159127375905),(1594,118211392749703),(1595,33852837768987384746442792),(1596,132505044336785),(1597,224854087524358),(1598,213308745850927),(1599,222657211752454),(1600,123709890822301),(1601,1639371844329545772),(1602,1441184319908610073),(1604,102816485294234),(1605,8634112156672665083962),(1606,113261912653878),(1607,132502896590993),(1608,128657893703713),(1609,1058472920589369458),(1611,69521536658088626178605256),(1612,1035927981598785670),(1613,3911061066183835009030),(1614,109413152407687),(1615,124807925784691),(1616,120960977551507),(1617,11140997169),(1618,132502896558225),(1619,96218878451851),(1622,71032730812578761746538634),(1623,1117016964818419826),(1625,1117016964482875506),(1626,986407080079450226),(1627,1099002568590942322),(1628,66497783078335928956305556),(1630,1040448076048335047),(1632,119857237147681),(1634,127008761233447),(1635,72844680538322124993282214),(1636,1121523865061097589),(1637,114363102445643),(1638,8855419053355559501905),(1639,986406526230118514),(1640,121509928083658),(1641,8338874179505261527154),(1643,1053962173465280650),(1644,8486470663288824971398),(1645,11812552750),(1646,1098993770350174322),(1647,1049459124130234482),(1648,6125438744705404038538038238920710),(1649,1017933924859535474),(1650,8338910223695174844530),(1651,123160135155913),(1652,1441248099434954784),(1653,9150602974692983881842),(1654,1040432681274695830),(1656,1116994974383554617),(1657,65288783381671362860073107),(1658,9187537021625127215218),(1659,8892339564757392293904),(1662,1040455773166624934),(1663,1040449725651321031),(1665,48384350666774),(1666,264937304471315608136763785234),(1667,8855446083207043825808),(1668,63779392602162),(1669,616562451916671906465533198450),(1670,11437499272096421175334),(1671,986402131471908998),(1672,8523368657782637453447),(1674,616567892894588971334980010152),(1675,8855495625550381531290),(1677,1058472919582482546),(1678,1085494516071653521),(1679,74962256293718162583183475),(1681,8486511180284925698087),(1682,8670987648570161209459),(1683,6863017558368448749683),(1684,1040450824827379878),(1686,123708951314577),(1687,1116994972370288697),(1688,7785363769252576936051),(1692,1540279456911474743),(1693,927843788289327131),(1694,1080966175620202523),(1697,164378196393990),(1698,851283145722814619),(1700,824256600088977543),(1701,569518312461471699435135221875),(1702,12416573609),(1704,986399381686542483),(1706,71032915262005098922950770),(1708,1058473471284396146),(1709,102816753819818),(1714,1035945575932190859),(1715,119857237205085),(1716,101717107900569),(1717,1121511768352768114),(1718,1053944579131260967),(1719,9150566928848098377817),(1720,9150634525731381903510),(1721,8080281956762583310425),(1723,1017931725836279922),(1724,1058472916428152946),(1725,8634062630277010899082),(1726,968374537145409671),(1727,123159932780577),(1728,71031291772857637833588850),(1729,15033663521),(1730,103371644007166285533864018),(1731,8634112154473641828406),(1732,96768768680071),(1733,127005338452103),(1734,1058470170803527855),(1735,1058448728514551943),(1736,121510666248348),(1737,123159933321309),(1738,968391028141899890),(1739,127005405601927),(1740,788223404620783751),(1741,123709286916241),(1742,96768768532615),(1743,15033630753),(1744,132503232192687),(1745,129758144512139),(1746,12987016787981905813536),(1747,13577348635934797389872),(1748,8523220017003292156018),(1749,66194370657973198062354454),(1750,102815948218414),(1751,950359589014364275),(1752,990912328639144093),(1753,981897980947316763),(1755,986405429805555859),(1756,1121523315976298665),(1757,1396207701826396210),(1763,70730241089747271422132338),(1765,1121524412602171542),(1766,981901830581215370),(1768,981896331680506002),(1769,1117015863091470423),(1770,1117015867252736089),(1771,343),(1772,1080981022584717456),(1773,128657490829387),(1774,972895727415115923),(1775,1116992773346951200),(1776,123708951306438),(1777,1441214007192518703),(1778,96768768655403),(1779,129204428857483),(1780,128105185665196),(1781,1053962173465305226),(1782,1008921775722152029),(1783,896308694488260742),(1784,66498484158208914712928410),(1785,517946396499173398),(1786,65288783476248604570755208),(1787,517973337956999210),(1788,3506273),(1789,2877899250978227568646),(1790,963853889651212320),(1791,9150593986729276547159),(1792,69823509827029160740732951),(1793,1044962118284271751),(1794,120410617364573),(1795,13208386729564038815782),(1796,129207314800794),(1797,70730646787462470421659686),(1798,113259362132049),(1799,824257699667894444),(1800,103367400792108542871592982),(1801,11812593703),(1803,126457662332999),(1804,108203325485551235583762470),(1805,1425487),(1806,70730646931632093517660294),(1807,515045625596097268704669745178),(1808,9150666051479267508390),(1809,136354877808745),(1810,4169401056007138213937),(1811,7674768860558251925640),(1812,8707921672960638042284),(1813,16322417233370934451429382),(1814,108203104088588605979025455),(1815,8671010147324763955334),(1816,129207314800841),(1817,1080993118353195178),(1818,72543814246066556087255072),(1819,1058472370632253579),(1820,8634098664021563957402),(1821,4243233054552609906714),(1824,132503701938349),(1825,981870491076845706),(1826,767611684168065468537604784168),(1827,8117553800061971415155),(1828,103366643605651),(1829,12765628834200420999227),(1830,34759827421231619116695558),(1831,517963990832963606),(1832,1013431426757615773),(1833,842273747646120104),(1834,1053962173196869770),(1835,8043694750228364476572),(1836,12765664862997775073291),(1837,13872496542763753201720),(1838,34760196392146838867206176),(1840,990912328102273181),(1841,1058466323049701515),(1843,1687726),(1845,103916332548273),(1848,71032730812568866141888668),(1850,846779546565165203),(1851,1080993118353236138),(1852,9150666051479267631279),(1853,61146921975063847792725458119500890152),(1854,120410617364555),(1855,968375087236792467),(1856,1040432681274720431),(1857,134155586125907),(1858,114363102224523),(1859,11437499272096421175318),(1860,136901614297260),(1861,846779546028318867),(1862,8523382168583667310797),(1863,828762948898177171),(1864,119859250954267),(1865,8265123242997524987979),(1866,8670960626972464095346),(1867,8486186851289478258711),(1870,1277985),(1872,9150620988537844391975),(1874,1396163716999208998),(1875,8855495628299160641650),(1876,6287829244992428595538186706436102),(1877,123159127523375),(1878,517967839459205205),(1879,1441214007192444960),(1880,175925887426585),(1881,61479228978963046655519744161149763624),(1882,977393278989377552),(1883,4464621021529240764433),(1888,126454038577185),(1890,1441218405239021600),(1891,1080994218401595537),(1892,1117024661197946937),(1894,1013430326775996573),(1895,70730646787499860863950945),(1896,4464621025927757226016),(1897,7932937721842857205875),(1898,11806956639300933353504),(1900,6863017558368784269427),(1901,6125540256393235927987932551790632),(1902,8043748803868984664179),(1903,9150666051479267565734),(1904,15200626076826045120544),(1906,13577312604388730839117),(1907,1657386792527863825),(1909,113262181335098),(1910,8634116660276856479882),(1911,213858971246598),(1914,8634058125025498710151),(1915,70730646931628243549544618),(1917,136355885293748),(1918,123709756661965),(1919,213858702778378),(1921,162181455118376),(1923,2176950012070290743302),(1924,4026990640),(1925,7504788693721075031186426613301288),(1926,1675403390463221812),(1927,27179474962),(1928,16106528815),(1931,1080977165501472815),(1934,1639371844329496620),(1935,12986944727088460570656),(1936,103916131229862),(1939,1116992773615460380),(1940,842272098311438490),(1941,11812519982),(1942,401447),(1943,123157785034785),(1945,128656685744175),(1947,3320769749525998034962),(1950,1179695),(1952,8080516178031825715357),(1953,64987289796530653948436616),(1955,117657945956491),(1956,8707921672962383143112),(1957,1116992772810154000),(1958,28110587807869520008265734),(1959,113262180384815),(1961,36271648864101102483046444),(1962,981902378725490711),(1964,12027736552154121953286),(1965,131955220676655),(1966,6125540257300004097690147737665578),(1967,119857237680263),(1972,119859250946183),(1973,981886985562406939),(1975,66498483964537087903039633),(1979,986374640459923590),(1980,65288156192370657376477319),(1981,252556090431464459462022324230),(1982,12618036865563303231567),(1983,7674566196924947456136),(1984,123151476981792),(1985,1116994424628740273),(1989,103916399558813),(1990,1117005969499996217),(1991,16643465271),(1992,75263491412736369298186390),(1994,481917599077490714),(1995,13577731441902855397424),(1996,707145415577936006),(1997,8855491099955487432747),(1999,1179727),(2000,111834013960417611940257874),(2001,9150422813660022513722),(2005,1035927976699158551),(2007,1035927981262946350),(2008,69521167673662056447795350),(2010,8855274878243026100282),(2011,8855495615104014434443),(2013,14631256091),(2014,6899911046515867697290),(2015,98967926202513),(2017,8671005645374336917638),(2021,128655343083563),(2022,1040455772025577647),(2023,8671010164368804864151),(2025,1058470170803527819),(2026,517964540790104090),(2027,886401642377635721902182555727),(2029,136353267449976),(2030,15827824379233628250182),(2031,12765664862997775466522),(2032,9150638968851158327395),(2033,1008909131271200861),(2034,1080972771884539985),(2035,7600878292671192629274),(2036,136901614207129),(2037,8855274888140710928435),(2039,842273747645841542),(2040,74962256293718160435437736),(2043,128650578813027),(2045,12416524334),(2047,968376736571383955),(2051,1360149213027319846),(2052,12765664863547799822362),(2053,481918149437284378),(2055,12765556771658379354138),(2056,1080993117078151307),(2059,8671005662968670707846),(2060,16644964449),(2061,96722330548270654896406560),(2062,932356187030601873),(2063,119856431841313),(2064,62129386946608),(2065,1540297598853333017),(2066,945838393240854617),(2069,131953543487662),(2070,1058470171944280203),(2071,1657386792527724591),(2073,59487983428382150590640564383324520527),(2075,1842005786659029032),(2077,123323420545417065324085277),(2078,1040451924674601105),(2080,12987016787981905428497),(2081,34458555084417158242156576),(2082,12987016787981637378080),(2085,7018293144695921571928420030791706),(2086,1837521980254511180),(2087,1837530776011939919),(2088,463919145969901590),(2091,544988887064903712),(2092,91277847448039477437923375),(2096,131951059927073),(2097,1179681),(2098,1080990919330308294),(2099,66497598520821549844570252),(2100,12765664862997775466555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac361867f0615 0xd6c1918a18846b 0x14621424d8732 0x76449c831f03b2) (w 0x5f419988f88577 0x2e4c4678379106a 0x1b4c3a5870d11e6 0x9d413c800d0dee)) (q (w 0x24e415d80e7018e 0xaec073820703b2 0x99669e82648577 0x1342174c5cd12b1) (w 0xcce11888490b9a 0x2c16882e919d5 0x1a7474142e98666 0x28b219fc9051efa))) (q (q (w 0x18ca182c743060a 0x21e415a8a57159a 0x175c6694399821a 0xd1c5e48120890b) (w 0x13143538696868f 0x18de39e86d289a3 0x145a324c5791fa9 0x91c6fb464f818e)) (q (w 0x45c2a180f8848f 0x37da07cc0bd1bea 0x3fac433466b8c7a 0xb941f08f528ceb) (w 0x1e7c1cd839d208a 0x27d467643e18e96 0x19fe0368f4a8cef 0x3b12382cb1713b5)))) (q (q (q (w 0x24d23b4ca3d130a 0x1dc64c680710b4a 0xda23d0ca3110ad 0x9241f043699e5a) (w 0x2b3a332c6670cca 0x116400a83d90dba 0x1166038812d0abe 0x23d403b86e101c1)) (q (w 0x14b44df40e180e2 0x1f2e0388eff12b6 0xddc1bc81eb17e9 0x1f3e76283b112e2) (w 0x258a3f2ceab10ad 0xac17b47e78526 0x4f452447fd81d2 0x1aa434b48118992))) (q (q (w 0xbb434b42cb8596 0x2a9442b42ed85f2 0x205678781ae85f3 0x3d3a422c6e10ec9) (w 0x128c34d41118222 0x2ffc53c851490f7 0x364c25d84f8919f 0x3cc1b844f98af2)) (q (w 0x3a401940f39252 0x379442b40338a8e 0x23ae2c88e9491c3 0x23e628c8c370a35) (w 0x237c303862f09cd 0x32d4002854314de 0x131c74e8db114be 0x258c2d389008c5f))))) (q (q (q (q (w 0x5fc493862f1b3e 0x151c6cf45a7996a 0x32d42d38e510b22 0x11242c845a79d3a) (w 0x319a317cd9f1b06 0x29dc57b83c301d2 0x29ba317c62f0b1a 0x2bdc46fc6071c4e)) (q (w 0x5fc31785cb0a86 0x18483385949207 0x21ac094887e8b2b 0x2adc00e851b1a62) (w 0x83c2ca81230286 0x95415081b704ee 0x240c01689790126 0x29bc57b860700c2))) (q (q (w 0x172c2a1853b0a82 0x18bc2d3817f0db2 0x5fc71389008b4f 0x367c4b1802b1b06) (w 0xf0c503462f8b4e 0x18402f83a7036e 0x47c05f808f00bf 0xac31787fd0232)) (q (w 0x367c6c1896301d2 0x32022d3c17f0b4e 0x2f6c4b185cb0892 0x3024640444982fe) (w 0x11246cf86070b96 0x134c1f8444982fe 0xf0c01783f713fa 0x172c2c98c81171a)))) (q (q (q (w 0x1c0bf8d9f0c0e 0x594019402f8b4e 0x17a019c5cb1902 0x1ff408f8119017e) (w 0x3a401989630056 0xbe0bf8449005e 0x30ec074802b119d 0x1c0bf802f15ee)) (q (w 0xce0c988b0805f 0x360c4b1802b1c4d 0xbc0bf85431202 0x367c46f802e80bf) (w 0x59602f8af702fe 0x24e42148ec7089d 0xa840db85951ed2 0xb44bc809304aa))) (q (q (w 0x18436c89fd02ca 0x14ec2a08a6f1ca2 0x17c6cf8af70c0e 0x140bf85a7005e) (w 0x181c6338962805b 0x366a017c01d0042 0xbc0158d9f14da 0x760168021003a)) (q (w 0x9d413b8201162d 0x319c01387eb005f 0x366c0a782f7023e 0x150c0748119017e) (w 0x81c016801d02fe 0x81c0748543119e 0x7600e800702fe 0x367c07480050b91)))))) (q (q (q (q (q (w 0x2f4735401d803a 0xb602c825f02de 0x1faa02fc01d0015 0xe1c2f980eb1362) (w 0xfb41f1897b1cd6 0x366c05e849f02de 0x12ec3ff843b009e 0x150c2e584150aea)) (q (w 0x50427a85dd003a 0x16345ba817f0db2 0x3a62ff805f0076 0x5ac06184eb0829) (w 0x2dd4074860700b2 0x5fc2c6805f0282 0x25ba02fce9d0bfe 0x30e2648af70a86))) (q (q (w 0x1324061858d1795 0x118202fc5ff00be 0x14741b840c39262 0x24c101803c81d3) (w 0x323c42b403d811e 0x48c8058f4e82cb 0xf444ed88571e66 0xdd400e80eb0a32)) (q (w 0x164c0bf80bf029a 0xd41a4425580be 0x21b2150c11b0232 0x3ccc80589990956) (w 0x44425e85130752 0x4464358123003a 0xe1c04482f501f1 0x97c0048ca714ce)))) (q (q (q (w 0x3e66cd8593017e 0x31c07c811110ad 0x14431c82550542 0x53412f825b06ea) (w 0x164c36b80bf08de 0x119c02f801d02fe 0x366c004849b093a 0x3a74103849714de)) (q (w 0x366c4f4883481f3 0x3e400e800b0316 0x2f3c1c88df281f3 0x17fc07c90628223) (w 0x76c7df827481f3 0x329442b42558cee 0xa8614686e484b7 0x17fc07c849120c5))) (q (q (w 0x3d607a8a5281f3 0x150c1c3c5cb1902 0x5fc30389631876 0x3d46408e9c8787) (w 0x17fc07c817f0b96 0xde457f8b5a81eb 0x173c6fb82e1037a 0x85430189192016)) (q (w 0x1fd44ca8c911572 0x6f609987f70f62 0x173457f82270515 0xea40de840f17e6) (w 0x17c6bf8f2f163e 0xf0c02e800b0856 0x151c29f83a701f2 0x215c3fb87b1003a))))) (q (q (q (q (w 0x3d42a180330b8a 0x32445a09058837b 0x1ca40de886b182a 0x3cbc0bf88570da6) (w 0x14fc1d380610066 0x360c07c83c30a8e 0x1b6a0dec0f50a86 0x5fc0de80930536)) (q (w 0x151c29f83a700c2 0x150c6c180f90786 0x1e4c63141bd81ea 0x2cc0b589490af2) (w 0xd140f3800b0172 0xe9c03081bd0946 0x151c6c18f2f1afe 0x5fc07a85430a7e))) (q (q (w 0x3e41e1805f003a 0x121c537838681eb 0xf0c07a8d9f15ee 0xf207ac0f902fe) (w 0x5ae2a08a6f00c2 0x386a047cf99011d 0x20240058c411092 0xfa43c98f43011e)) (q (w 0xe846c88b5f1292 0x172c2bc8c9702ce 0x17c00e817f0a86 0x176c10380f501f2) (w 0x150c2e5408f8bfe 0x81c04780390bfe 0x3e402f817f01ea 0xe9c0598f6e811f)))) (q (q (q (w 0x39405c89e90a2a 0x534735809281eb 0x40c13b902b00b2 0xf4435f851903ca) (w 0x24c0168a7b00a2 0x17c7bf8035006e 0x16436a8d9f0a92 0x258c6c1801d0016)) (q (w 0x5fc07c808f0dae 0x13cc0858d14805b 0x3dfc1d38597006a 0xb467387f100ba) (w 0x360c02f801d0016 0x1b5c6cf854912c6 0x23c36a817f01f2 0x3d421e88f6805b))) (q (q (w 0x146453483a707a2 0xb407280b913d2 0x367c6c189630a92 0x740bf808f0dae) (w 0xd65e7886a805b 0x3a72047c5430bfd 0x5fc2e580391216 0xb41b880f900be)) (q (w 0xbcc1f38bb8805b 0x17e07586bf0686 0x215a081c02d0bfd 0x23c081410b8536) (w 0x181c0b5802c811f 0x3e40478d9f15ee 0x274a016c01d02fe 0xdc640408f982a))))))) (q (q (q (q (q (q (w 0x2a42e58119016e 0x14546cd80b3016a 0xb40bf80e513d2 0x17fc00e800b0a86) (w 0x30ec4e4800a8153 0x740bf85430152 0x366a00ec2070bfe 0x2a612f85cb017e)) (q (w 0x16405485c30b81 0x74016817f027e 0x20d440d85ff0a86 0x7674e818b031e) (w 0x133a016c18f1e95 0x2a600e817f03ea 0x144f983cb18e1 0x3962d98c90816f))) (q (q (w 0x3e65168ba70c99 0x1e7c4a68f1f0f95 0x1f2c51641038dee 0x243c3bb857d08b2) (w 0x314423889490a62 0x39646380e51112 0xee20a6c471121d 0x36aa0b3c9bf0eb2)) (q (w 0x1dc63d416b8246 0x1cf46b6830e837b 0x31c54741e58da6 0x89e0968a2c83cf) (w 0x97e00980151231 0x11e02380490b51 0x9aa024c2b5061d 0x14044e0426b83de)))) (q (q (q (w 0xa5442b427781aa 0x88611088568517 0x2d2214ac4ed10ad 0x112c42b42f38646) (w 0xe1e62288ac868b 0xe6a1dcc3791eb9 0x1cb442b43c386f2 0xf9e3a88ed487c7)) (q (w 0xfb642b81430f1d 0x215a1f8c98b10ad 0x1e3c42b43f799d2 0x108c1c2859a8877) (w 0x1e1411a85048847 0x215a11ac8fb0dde 0x39747ee443d9d4e 0x10d441e44499bf2))) (q (q (w 0x1e1c1eb80150082 0x25246818a2d1336 0x112e72788011146 0x2b3a237cc2110ad) (w 0x3dc1eb80190eb2 0x25244cd89110f0e 0x125e2bc899a8033 0x2aac2368e4d1ef9)) (q (w 0x244406d87850eea 0x41443fb87f91336 0x363442b446d875e 0x33b433b802e893b) (w 0x1ba438f449f83b6 0x228a0e5c1cb09a7 0x326c7ef44eb91fa 0x13b64a4879316e6))))) (q (q (q (q (w 0x3a1c279c38f17c9 0x1e1411a83868a03 0x14ee5828ff0870f 0x17ec36289091a19) (w 0x12606e80488a83 0x11c41d78aab0815 0x1494224440b9b4a 0x2dcc53e904c8893)) (q (w 0x22fa00cc0191066 0x1d5a2a3c88718a2 0x2aac5de840300ee 0x36941d78b330816) (w 0x102e77085be8807 0x21fa2c9c4791221 0x1656457886b1832 0x172a2cbc86b1316))) (q (q (w 0x189428e81750c92 0x25243c3817f01ee 0x32042e54175895a 0x3dac72c80188b4f) (w 0x17064a4879310c2 0x3743ce883309d5 0x22844a486f30b82 0x170e3ce904a8b83)) (q (w 0xb8a2e4c5251229 0x69c1f942e38656 0x2e4c50b88648c5f 0x4f45cb46498b52) (w 0x19de26682d101c6 0x39123a8c0dd10d5 0x9dc82647579e06 0x19fc7c642778eee)))) (q (q (q (w 0x243c22985648cff 0x1d66063849e88a7 0x28b23bac9dd1691 0x4cc43f47598eb2) (w 0x1f2a3c2c8af0eb2 0x3c7c43e88590b4a 0x16d23c7c949131a 0x21a4465895b1dfe)) (q (w 0xad43e747f180e2 0x23643b8886a8f9f 0x22ec4a48a2d08a6 0x1e143fa87f31f76) (w 0x7e41968cae88a7 0x1bf41e7432d8bae 0x2a447e68b85065a 0x21ca196c5d703b6))) (q (q (w 0x264c36e47718f1e 0x21944df83ff0f1f 0x114c70d47fd80e2 0x114e36c88af0bfe) (w 0x31c06e81f91141 0x20064af8a7e8fff 0x3f7a41ec6d91afd 0x22847ea80d51592)) (q (w 0x31c03780751252 0x4cc4a4894d0f26 0x6467b8460910f 0x24a44508fdf07f2) (w 0x1fcc063806f00d6 0x4cc2ef87f5129a 0x36cc3ac8e66919f 0x233c43f48df88a6)))))) (q (q (q (q (q (w 0x237c229878510ae 0x3a445047858db2 0x1116222894c81d3 0x1b642e048cf90fe) (w 0x177c3c28891119e 0x1d4c1cd478588a6 0x237e70f8462919f 0x264371837905dd)) (q (w 0x3cf204cc6dd0dd2 0x22ea177c8570926 0x3c3c39848f78db2 0x1cc617082bd857a) (w 0x19c03482e1057d 0xafe5a48a2d0eaa 0xaf6170809b0579 0x6da229c4531121))) (q (q (w 0x2420e88c11a36 0x184c47f48c18bae 0xb4457d83a7077a 0x324c1b888c10016) (w 0x175c5698c2f177e 0x230650689da8c27 0x2b14063890d1469 0x119c2498a25097a)) (q (w 0xdc428e813313a2 0xf1c46088570ca2 0x21fc3c284530c26 0x1c540d6860a91fb) (w 0x15ec2be847b113a 0x1b0c36285bb0f9a 0x1b6446c81551176 0x106c40d87a70fd2)))) (q (q (q (w 0x177c68e8a910646 0x402a0d6c8a10cb2 0x4cc7ca89930e62 0x206c249846107f2) (w 0x215c466830100d6 0x184c43f88fd035a 0x22ea0d6c78508a6 0x12f456280c7121a)) (q (w 0x14744e88467144a 0x21fc328813306e2 0x21aa20dc4530f0a 0x23640aa88bb05c6) (w 0x6b445086d90266 0x6b63c2841b10fe 0x22ba171c3c71181 0x6e42a041ad835a))) (q (q (w 0xdc467e8beb0a3a 0x114e36c8c728837 0x6b60d686d90bfd 0x124c14d829d1509) (w 0x386c099875888f7 0x182e3ac88568a83 0xe7e24f839f13b5 0x102610a84091325)) (q (w 0x1b92305c07b0c15 0x10c14686139dfe 0x16744a6837906ee 0x234415a8743138e) (w 0x256a361c13310d2 0xe5a081c1030a62 0x15044484715851a 0x6b4469473190fe))))) (q (q (q (q (w 0x21ac38a83b08e87 0x1c403b803506f2 0x21fc09986c30e86 0x22bc44881ad0e62) (w 0xa3c23e8966806b 0x34bc7d1800e8d87 0x20cc45080f31042 0x1bcc38084510bbe)) (q (w 0x5ec36987531292 0x64450400f8262 0x215c063806f1252 0x3c3ac8a2d0e03) (w 0x21ba007c4510bbe 0x21ca38ac51d06e2 0x1b3c76c400f801e 0x215c19181db1396))) (q (q (w 0x21e4403806b02ba 0x1e9e31889da8f0b 0x1fa6696853b0bba 0x34bc0d185e313b9) (w 0x1e143f488570aa6 0x21e436987531daa 0xd40d68871001e 0x1e167e78928801f)) (q (w 0x177c4a687590e01 0x3d72380c13308a2 0xcc41bc87e9842a 0x25147578285110e) (w 0x1d643a9872910ae 0xc0422885df0da6 0x3c46988d90266 0x3e45781ad006a)))) (q (q (q (w 0x6b44338ec90731 0x21ca1ccc00f006a 0x221e43e8cf10cbe 0x17041b8851d088a) (w 0x3c01a84510bbe 0x1c5444344458732 0xcac074865e8b83 0x22a4451885f1da2)) (q (w 0xd40d68445115a 0xfd43c440e9801e 0x228425680dd0a12 0x124423186510752) (w 0x2164678815d100e 0xd400780e90732 0x228460c886a8733 0x1116369870d0ca2))) (q (q (w 0x3a400780350732 0xeac312400f915e 0x17347d08ead018e 0x386c00e88a10a76) (w 0x1e1c44784af0802 0x1fd43e989490f26 0xd600e88a1095a 0x18943cb80150229)) (q (w 0x1a2406385870572 0x14ec2e68fa11d5a 0x25243c98567085e 0x3a60998fd5095a) (w 0xf6400a852102cd 0x10bc03d86251c9e 0x12b44a487930ace 0x215c0bc81159faa)))))))) (q (q (q (q (q (q (q (w 0x10bc01a80e981d2 0x3f543c987d30ace 0x64c0d689490fea 0x21fc09984ad030a) (w 0x177c007801d1142 0x4cc0884035915e 0x7445080dd10fe 0x59e1958df28223)) (q (w 0x3740888871115a 0x74450803510d6 0x1f4c0744035801e 0x6140c985df0fea) (w 0x1714797801d1142 0xfe43c3891c81d3 0x1aec74385670e76 0x3a4435870b01ba))) (q (q (w 0x17146bf84eb095a 0x64c45081ad1e5e 0x3a601a800f003a 0x44640385e31041) (w 0x118c28e83bd0b4d 0x4cc40d849111be 0x5fc2568e9d0222 0x740c5818f1142)) (q (w 0x4460748035001e 0x330480f85e3104d 0x62c01a80e90222 0x215a007c00f02fe) (w 0x40c4a64035893e 0x11c41f0866681d3 0x223c2a0887c8207 0x243c3bb84588223)))) (q (q (q (w 0x11c4305894918a2 0x215a1ccc54110e6 0x102478743e18ada 0xde40d78edb0ede) (w 0xa140378331066a 0x215c39485531766 0x22143ac86d316e6 0x4441cc886d1b66)) (q (w 0x2032088c3010bbe 0x228442b80eb04aa 0x415c3788d6f1d6e 0x3334456888318a2) (w 0xe6603d83e084ab 0x44608882551145 0x1d5429682e10725 0x31443b883b11692))) (q (q (w 0x33c4439885910fa 0x21a43ff87f084ab 0x1ff472580e485c3 0x22840fc85150946) (w 0x137c17085a520ae 0x31445b98da50a3a 0x31c03b813308e2 0x1e4c37b879f129a)) (q (w 0xddc15040e59292 0x2d245c98eff06f2 0x1c4072870b10c2 0x1d0c0888255129a) (w 0x37ea072c1ad001e 0x1df43c98889080a 0x57400887ff01a6 0x21b44a68b731292))))) (q (q (q (q (w 0x3b4432f85310a5a 0x221442d84171f1a 0x4440728db3111e 0x3960d6800f0e86) (w 0x14643cc83a91555 0x14b445080c706f6 0x2d243bb851d0a62 0x3144768890f1542)) (q (w 0x333419588711292 0x220c45688a310be 0x1d0c0d6811101ca 0x44639888ae81cb) (w 0x1d5472280d909a5 0xa2414689930dce 0xec47628ba307fe 0x21f442c8cf110ee))) (q (q (w 0x1b4c038873d0ea6 0x1dfc3a884b684ab 0x16ac4c984db0dd6 0x1dc46683ff1c96) (w 0x1c412a8133129a 0x22bc44889490f26 0x1d0c07281ff0222 0xdc2072c00f0bbe)) (q (w 0x1dac3c742559366 0x11dc23c857b159e 0x1bc44cd807500de 0x21cc38a856d10ae) (w 0xa86310845110fa 0x1b745b987bf0c89 0xa1445c86631eba 0x2ecc1bc855305ca)))) (q (q (q (w 0x1bdc3e486d30e52 0xb8419a8a1085c3 0x31c0fc88a101aa 0xb941bc807500de) (w 0x215c2a98bb3129a 0x177c15081330ada 0x90431442a18602 0x1c5c376865b0ba6)) (q (w 0x26fc3b08c291daa 0x15ec3a987e30f76 0xcc419a847708f2 0x266c36986f70fea) (w 0x1c5443b865f1222 0xb862ef887d10e6 0x9ac1bc83770001 0x25143018285168e))) (q (q (w 0x1bd442b87791daa 0x1b4c3ac87530e52 0x4cc18085df1196 0x228406a8a108727) (w 0xcd41bc80c71252 0x1d4037894d0662 0x1d6442b85531766 0xa8417081330726)) (q (w 0x39400781ad11a6 0x228406a88148543 0xcc419a83790ca2 0x215c2a98bb3129a) (w 0x21fc09988d90eb2 0x3940d682a111a6 0x2407842a1915e 0x2dc49480f3135e)))))) (q (q (q (q (q (w 0xe4e2e0887885c3 0x7fc15080e5035a 0x1ffc4a643e1801e 0x3c1f082a110d2) (w 0x100415084828803 0x21844dd865e880b 0x356447d84be8813 0x2b340dc87090552)) (q (w 0x10243ff89ad1832 0x101445081330bae 0xf843a1840104aa 0x3c0d681ff0bae) (w 0x2c921f0c2a101ca 0x19444c988a10dce 0xa344038d2d07f2 0x2d240ae873d0512))) (q (q (w 0x21e42e086d30762 0x6b443e885919e2 0x100615080e5001e 0xdc41e382e113d9) (w 0x10142d788a0880b 0x39400781ad116a 0x100409983e10542 0x31c06e825c880b)) (q (w 0x207a12ec869129a 0x574407448381e6 0x1474241865f05c2 0x3412170c371078e) (w 0x11e406a8761206e 0x415c4a68b730af6 0xcc419a886516e2 0x120e099832b0e16)))) (q (q (q (w 0x120c20480dd1299 0x101412e82e11142 0x10041f082a101ca 0xa840728401088a) (w 0x31c4948f5484bb 0x22b442f832b1542 0x394150825d10e2 0x15b470d8c7281cb)) (q (w 0x3c8411c425d83fe 0x3efc02880591e8e 0x9d411d89db093e 0x5fc389805183b6) (w 0x3c74e825d003a 0x8e673381ad01ca 0x33940dc80071aa9 0x1d5439e82a91d4a))) (q (q (w 0x7fc2eb870b0da6 0x228443580dd001e 0x12aa12ec0e5003a 0x136c8278b2b09fa) (w 0x1c472586eb0946 0x25243c988911882 0x3a9415482b30026 0x233446c832b0eaa)) (q (w 0x374007887f11a6 0x1b4c39e88a110d6 0x64c11c825d003a 0x8e645781ad01ca) (w 0x39400781ff0bfd 0x14a4290898683ff 0x25dc50490210c7e 0xde41bb80010c12))))) (q (q (q (q (w 0x3e54805875b0722 0x14442b8285042a 0x13ac64886f70f92 0x3cbc2e28963116a) (w 0x22840bf81ad0bbe 0x64c0078e9d003a 0xc0422880e5031e 0x109a000c1ff0472)) (q (w 0x11841de803d009e 0x27cc4b685e3090e 0x4007d0630922 0x39474e817f03fe) (w 0xfc11d40018472 0xaaa01ec2611bf6 0x378c03781bb06f2 0x6e4009803d10ae))) (q (q (w 0x1d4c39e82b31d4a 0x22d438586d30eaa 0x3740c781931e5e 0xf600e88a110d6) (w 0xf474e817f001d 0x8e4228800103fe 0x25a2000c1ad01ca 0x8c4005867315e2)) (q (w 0xc8c4ed827512be 0x1fac36981db049e 0xf668e8e1a801f 0x3e0078d1d1ccd) (w 0x872072c3b110d5 0x281472241ad9a86 0x1ba20ddc71f0ba2 0x18345fe41ff80ee)))) (q (q (q (w 0x37941af421d96ea 0x26a42c8821d0246 0x6e406388a1109a 0x25c47438b250b46) (w 0xe743a587350e82 0x343210ec32b056a 0xddc5fa81eb0c6e 0xcac03f865906f2)) (q (w 0x8fc37481ba8473 0x3a1c1ac801703d6 0x1d2c39a874112e2 0x4bc09582391d8a) (w 0xcac15a86210bbe 0xd7c03881ac802f 0x7ac6868737132a 0xddc06980d917ea))) (q (q (w 0x5c3b489a306f2 0x1fc32c8621043a 0xcac15a88570536 0x21fc46c807b10d6) (w 0x2244000800f0e26 0x215c3d3853a801f 0x1f24081401780f6 0x27434f8bb48207)) (q (w 0x3bbc36e8761145a 0xde43e986e50dda 0x11dc23c807500de 0x2ecc3fa8331066a) (w 0x1b6a0ddc5530de2 0xa343ab400f801e 0x3baa10ec37906ee 0x33c425c4239865a))))))) (q (q (q (q (q (q (w 0x123c450886f0472 0x3c00085df0cb2 0x244211cc87310fa 0x215c2b6850d10de) (w 0x8e443c84711e9e 0x8e6007800110e6 0x976007832d1c35 0x2364150c5251265)) (q (w 0x123c450825d0ea2 0xe6212ec00f0002 0x15aa155c25d001e 0xace2ce8289051a) (w 0xb863a583c30205 0xcb643482b311a1 0x2b445087510542 0x175c000825d0556))) (q (q (w 0x2d22007c239001e 0x3c45d42398e16 0x35645148cde801f 0x23a456d8315166a) (w 0x224212ec5d703f2 0x48c704400f801e 0x2ee40588a488543 0x2c60ed89b91a62)) (q (w 0x60c03180cb05dd 0x32e2c8891b17d2 0x149406584970291 0x122c01d82631142) (w 0xce400540cb8832 0xec058848d0293 0x2fa42498a3484c7 0x2364065826310ae)))) (q (q (q (w 0x522065c00f0002 0x2c601d80b1154a 0x212c5ef86fb1eed 0x106442b82851702) (w 0x2344058887d0076 0x32c00780011172 0x234c60286f08293 0x32c05888570292)) (q (w 0x21020a4c001001e 0xdec5ef86fb1eee 0x52443988b51766 0x106406580b110ae) (w 0x2c6000800f0076 0x265c4258e310b21 0x60c30d88a101ba 0x21a445c82b51856))) (q (q (w 0x8d2065c41910fa 0x1bdc3cf414981ba 0x15e430d88a10d16 0x30ac0c142358832) (w 0x22ec20c823504c7 0x400780b10196 0x2c3c285800a8163 0xec05885d71276)) (q (w 0x1b64007c001001e 0x2134092860a8163 0x32e000858d1122 0x399c15d8b870015) (w 0x21fc06585751942 0x5a065c001001e 0x32e44880cb0162 0x146409280c71459))))) (q (q (q (q (w 0x163452d83c1109a 0x21aa11ac00114ee 0x21344ee81250ed2 0xf3434385148557) (w 0x31c5818c670a86 0x21ac5ba832b1be6 0x8d4000800f0556 0x32c46c800f10fe)) (q (w 0xaae15b8f36846b 0x1dd4516875502a6 0x21b442c8cf101ba 0x3740b342ef8ab2) (w 0x8d445082ef10d6 0x32e00080cb11b2 0x16245a680bb16d1 0x6c471440bb8bae))) (q (q (w 0x1b045c28e21092a 0x2fcc005841303be 0x15b42eb8bdd04ba 0x2c405d850f02cf) (w 0x4007825d17ba 0x1212058c0cb0bae 0x175c54a84c11af2 0xfd428e8830846b)) (q (w 0x2d244ee8c650b96 0x33c403688071b36 0x2a82177c86d10b2 0xcb443583158656) (w 0x128c26680bb05de 0x1d4411a86d916d2 0x2c42eb80ad1142 0x224400780010196)))) (q (q (q (w 0x29dc4cf8c008163 0x3c058841904c6 0x2c62ff800f8002 0x21ac38580dd1be5) (w 0x32e1de901c8177 0x2e62177c02b03e9 0x3ad42e58dd9002e 0x1b640c7817f1012)) (q (w 0x2e6c0c2884d0b1a 0x2c4000800f003a 0x2c07388ec802f 0x172c24d8d9b1b6e) (w 0x81c00743398a96 0x16345ba8338840f 0x21340bf8017040e 0x3c00e8b9b030a))) (q (q (w 0x201a00bc0b10002 0x81e435802d1be6 0x46219cc81f1be5 0x2c0158f791c06) (w 0x366c05f8db70412 0x2dd42a585cb0936 0x81c43f83390b1a 0x5fc00b886b01ba)) (q (w 0x213436c818f1142 0x3c00e8b9b030a 0x98a00bc0b10002 0x21342c680170832) (w 0x400780b1030a 0xea46628ea4802f 0xb43fb86250dde 0x22843a8886b0bae)))))) (q (q (q (q (q (w 0x59c24284a3003a 0x163460b8b750db2 0x3c0c280b1109a 0x232208cc0170002) (w 0x366c2e58c4f0e5a 0x59c11a800b0232 0x1b645ba801d02fe 0x2c4426858d182e)) (q (w 0x175c000800f030a 0x13040a74119802e 0x5c08c891b17d2 0x614058884d0b1a) (w 0x399a007c00f0002 0x277447982791396 0x21cc0a68878802f 0x28f443540b190da))) (q (q (w 0x2d2437a8f27024a 0x46643f89dd0da6 0x1a2c45d4017802e 0x228437b879f11b2) (w 0x53600785dd16c2 0x22ea0b3cfcd10ad 0x1e7c44888d31b4a 0x5c2c8814d0dee)) (q (w 0x5e2ff85790002 0x5361d18b611755 0x5042b980810f01 0x81e2888d308103) (w 0x1564ed80550475 0x76c09182070ae2 0x1c0c42b87591f9a 0x3c00080170bba)))) (q (q (q (w 0x3f3457883ce8413 0x1c0c0a888570646 0x82458685fb11b2 0x3c2ee86f70fc6) (w 0x8241d0814c8413 0x5c00785dd0002 0x212c15a85a2829b 0x21aa104c87d10d2)) (q (w 0x1f3c43542359d8a 0x1d2c036807b04c7 0x21fc3fb86ef0dee 0x53432c889111b2) (w 0x21e423886f0829b 0x222a19cc86d10e6 0xce4755807b0376 0x177429d885710aa))) (q (q (w 0x21f20ddc14d001e 0x300a196c88f065a 0x10921c8c58306fa 0x10ac0b7857500b2) (w 0x20e43cc819d1332 0x201c1ba87730722 0x3b1443784df10ae 0x169457686c30762)) (q (w 0x216471a80b10672 0x1564436887310f2 0x1bdc3cf874b0bba 0x1c6c03d8e448163) (w 0xde41bb81eb0dca 0x19d41d88ec51a1a 0x1d2c44588671d92 0xce63fb86ef0dee))))) (q (q (q (q (w 0x4de21c81371555 0x4dc08c81530f31 0x16946d28c5109be 0x1e7c2ee80010ab2) (w 0x25243bb86f70f92 0x4662ef800f0672 0x2d2c1ce82b50439 0x4647c6885b082e)) (q (w 0x1fdc37786f70e96 0x3b1208cc5df0672 0x2e8c1d882b5043a 0xce408c88610e16) (w 0x1d2c377832d0162 0x5340dd86f70fee 0x5c00780010bbe 0x3cbc05d88a0802f))) (q (q (w 0x14ec70d40b1803a 0x31cc0c980b1007a 0x3c2ee801712c6 0x23cc1bf8814802f) (w 0x338438f81cc807b 0x46647980751e1e 0x30bc01d88dd0015 0x53601d8eec826f)) (q (w 0xcc408c8f7b13fd 0x5420ddc215066a 0x6ec21a87e107be 0x340c28180db094e) (w 0x215c23183a9177a 0x1a2c23388cd029a 0x15642ef852520ae 0x1e7c36987290ea6)))) (q (q (q (w 0x25243c386f70fc6 0x228446c887f0602 0x3c2ee8017026e 0x29c20e6c8bb0002) (w 0x245c50482450d42 0x33c448883b11d8a 0x177c439871510b2 0x21ac195841a843b)) (q (w 0x14940a4886a865b 0x177419688a10fee 0x87419688a10176 0x23643698753039a) (w 0x5c00785dd0cb2 0x21f43bc83b88177 0x140a10ec2e510ae 0x118c3cc83a9094e))) (q (q (w 0x1494770846708f2 0x1bdc3cf90570d16 0x2e04196c9490f0e 0x156481e84d71c4a) (w 0x1b0c198880520ae 0x14940a488670812 0x2c920a4c6f70fee 0x524430870b056a)) (q (w 0x1bbc0e6839311b2 0x2ec68f88a10fee 0x5c00785dd0002 0x76c4af800a802f) (w 0x5e2ff80168177 0xec2638a9b1589 0xdec18281f08293 0x73637b874b024a))))))))) (q (q (q (q (q (q (q (q (w 0x28b42bc812309e9 0x50466743059336 0xd2c3f680eb0016 0x2d145488d4d05da) (w 0x3ac40e4339898e 0x48c0928337199e 0x44ee860b1692 0xd2e43f88d9002e)) (q (w 0x20ec3ac900b10ad 0x3c1a588891a76 0x208c2dd434b90fe 0x13d43cf80eb0af2) (w 0x1ec4c886f7199e 0x2d141a5833910ae 0x22ec00b8001098e 0x347470690568673))) (q (q (w 0x236419c88a11cce 0x1f9219cc6db1176 0x360c4b1819300a2 0x3c19c817f003a) (w 0x14743da8a088673 0x263454788910b4a 0x37e412280c706ee 0xcac0728aa11696)) (q (w 0x19642ef834b90d6 0xc5606e831486f7 0xce42ef84e51121 0xe4646c88a10a4a) (w 0x5c000887f06f6 0x22ec32c833911b2 0x2a8428e81e686f7 0x21ac1a5832b0cbe)))) (q (q (q (w 0xe44768886a83cf 0x177c43f81e71142 0xce446c80170002 0x218415988b483cf) (w 0xdec0f38873110a 0x28b20f3c5ff0672 0x6ec466416b82d6 0x177c1918a9110ae)) (q (w 0xce636987290602 0x28240f884e307bd 0x35406d8339122e 0x266c3a5843502d6) (w 0x14942ac86f720ae 0xce65ee800a83e3 0x228400781f110fd 0x79c45d80010292))) (q (q (w 0x20e20f8c01711b2 0x215c005803d182e 0xcc41c78ced13e6 0x197c76a8323066a) (w 0x415c233803b10f2 0x266c2bc86f70e96 0x14940b580d5018e 0x46201ec1491142)) (q (w 0x197c14283350662 0x4663698729118e 0x2e4c504865f14e1 0xde436987290376) (w 0x4640dd8b4b06ee 0x36c01e814d10ae 0x1b4c0b5872901aa 0x524450852520ae))))) (q (q (q (q (w 0xc04000800f0bbe 0x7c446c801703ce 0x19dc005403d9176 0xf46cf8d83014e) (w 0x40f3803b002e 0x2b140638a62807b 0x21ac263851d0656 0x1d440b5411986e2)) (q (w 0x5c08c88a10a4a 0xf40f388d90002 0x46418a88a08293 0x79c0a4887310c2) (w 0x400b88d9007a 0xf6292816a802f 0x28b200bc5ff002d 0x31c1824119837a))) (q (q (w 0xf1c263851d0a36 0x1b6400b414986e2 0x162c52d8bba829b 0x34f430541bb8b12) (w 0x16344ee8ed51122 0x15d20dec6f70e96 0x76c3ac812300aa 0x1b640de8e6703cf)) (q (w 0x6f60008017001e 0x740bf80511035 0x6f40c78e671d3a 0x36dc2aa41bd801e) (w 0x391c2a58d0f077a 0x2fec61785cb20ca 0x6840f8c58d04aa 0x2ecc4ee8f3d0922)))) (q (q (q (w 0x215c00088d3002e 0x3c0de85dd0a76 0x152c41a4255829a 0x7c60bf81f0860b) (w 0x7c41a5c4911035 0x177436c8e9d031e 0x400b800f04aa 0x267c52641f1837a)) (q (w 0x95600081bd002e 0x1d2c42b8ed504c9 0x53412a86f703ce 0x9964ee8001001e) (w 0x2a1bdc1db00a9 0x3d721c8c821167a 0xcdc1c883791f96 0x251419182e5043a))) (q (q (w 0x215c4698ed5050a 0x1b4c0f3874b0e52 0xec18085df0dee 0x3c12a8265182e) (w 0x53400081f1037a 0x305c1a58a4e83cf 0x3a740c7803b0b1a 0x40de81f103ce)) (q (w 0xaac43641bd802e 0x54c6f98755145a 0x277411a820883cf 0x1324040800a83e3) (w 0x1dcc28c85150782 0x37458188a10a86 0xcac42b81e7018e 0x163443588d91746)))))) (q (q (q (q (q (w 0x1d2c37a88d303e2 0x17740a686f70da6 0x5c00780010ab2 0x150c5474081837a) (w 0x2a8445080c71606 0x21ac46c832b062a 0x5c000808110fe 0x2e3c4934081837a)) (q (w 0x7c60de886a83cf 0x228467883f50da5 0x7c42ee80811a3e 0x82600781bd029a) (w 0x3741048f8f1541 0x53468f88a103e2 0x53600780810bba 0x79e1b881bb03cd))) (q (q (w 0x4c020809f1bf5 0xb7c51682bf0eaa 0x37422888792086 0x228406e8f8f1542) (w 0x53436c81f103ce 0x20604080170002 0x6e404fcedf10ad 0x3e3c6f9887e829b)) (q (w 0x7445080dd10d6 0x79e04081bd10d6 0x17dc34b874d0c3d 0x1e9469c83a90946) (w 0x366c137851d07ca 0xaa475281b91036 0x1fdc3aa87870dde 0x63c06e85b11292)))) (q (q (q (w 0x3a742c686d91f1e 0x74450886b03ce 0x400b808102fe 0x172a0f8c00f037a) (w 0x5fc74e858d0696 0x7c4040818f002e 0x6cc77d40018002 0x17dc251861f0d2e)) (q (w 0x6e469488ab1a72 0x1e1c37782a91d4a 0x3744a487f70eaa 0x7c400082098a3a) (w 0x21ac0f386d91f1e 0x6f4040801d1142 0x23544514001802e 0x180c4708128802f))) (q (q (w 0x1b4c37a82b50266 0x6f6490807c8103 0xcba0f3ced300f9 0x34c43a481b90646) (w 0x7c67698cd91a96 0xc7a10ec0d509d9 0x277c0dc8f2d0f06 0x1fdc3d8866f0752)) (q (w 0x3542178c9a846b 0x9560088fd520d2 0x2fa4450846720ad 0x79e2ed893b03ce) (w 0xfc1fc89931bf5 0x11441308cd708ca 0xaae3f488bc84cb 0x115422b864b10ad))))) (q (q (q (q (w 0x1bdc3e488851d56 0x215c14d8a6a857f 0x29cc6528f9e8537 0xc5646c88911c36) (w 0xde40f581c318ed 0xad4762897106ee 0x236407288c510d6 0x196443f83151122)) (q (w 0x1fdc37786f70e96 0x184a18ac8bb0002 0xddc1bc80430e72 0x3944358ec506be) (w 0x253422488a1037a 0x1bdc3a588af1f76 0x1b4c37a87f70dde 0xddc06c8f06865f))) (q (q (w 0x14041af86e3050e 0x83c43582631d8a 0x79c130863b01ca 0x21fc197893b0832) (w 0x1d2c31085db11b2 0x1bd43fb86ef0dee 0x196445d80010da6 0x3cb44b841e7862a)) (q (w 0x22ec0f3901884c7 0x1ec63c889083cf 0x1ac2d4881b07f2 0x173c76788571f96) (w 0x12d2143c8c5119a 0x137437680810efe 0xddc1bc81b901a6 0x1d5459286890d0a)))) (q (q (q (w 0x3b14686860504f2 0x21ac07282b50656 0x1cf43d887d5050e 0x1b4c2e787f70ea6) (w 0x21fc46288d9119a 0x2d72040c00103ce 0xa1e28e81550d7e 0x20d401580e70051)) (q (w 0x1f414386c5066e 0x145a143ce2311b2 0x54406384a30a3a 0xcac3aa86890cbe) (w 0xea4143886b056a 0x386457f881b0372 0x234c2e78e230d86 0x1f8c46288d9119a))) (q (q (w 0x1fdc3ea87b10dee 0x79c000887f0102 0x3c742d440819176 0x1f7c352834f0c52) (w 0xddc1bc86ed0f8a 0x18420a8c7f70faa 0x2e4c0a881f303d6 0x2020a8c5cf1692)) (q (w 0x11437441e78db2 0xd3c51685a90022 0x1f7c35282b906a2 0xddc1bc86ed035e) (w 0x3a1a0f9c7f70faa 0x92421b42879606 0xcd41c78da70cce 0x7c2124c5fd0662))))))) (q (q (q (q (q (q (w 0x2c4e280ed046a 0x14ac43588a10576 0x1ec43778835050e 0x1474462887f0fee) (w 0x1d2c4a288571092 0x5ca0f8c5db0dee 0x2e45158a691902 0x68415d800b01c6)) (q (w 0x21ac7968d0c81c7 0x206c42481f101c6 0x25140ae851d10ae 0x27741248b930336) (w 0x1f243a585db06ea 0x21fc3fb86ef0dee 0x38e31088d3118a 0xaa46f389550015))) (q (q (w 0x215c5d888350576 0xcdc19a827910d6 0x3b145d983230662 0x18840718b4911e6) (w 0x1bdc3a588d90102 0x21fc00086d30dea 0x722071c1e711a6 0x1c7431f83d708fe)) (q (w 0x1c3c6d386670ef6 0xcac19a838f0dda 0x233446986f70f92 0x21fc1bc83770036) (w 0x10b431f866082e7 0x13841ec87608343 0x2e4c0cd8e5b1806 0x1bdc3f1837702e6)))) (q (q (q (w 0x173c57f8e1910fe 0x1fdc3d888c5119a 0xa24715417391a6 0x3b145d98331066a) (w 0x6840b98b4911e6 0x173c70c8aff0036 0x234c71180e3119a 0x1f243d887bb118a)) (q (w 0x1bdc3fb87f50e96 0x236404085b30002 0x1d7c3e1401b83ce 0x10b41ee8c830a5a) (w 0x3692040c90f1336 0x22c2071c47108b2 0x37455041738db2 0x28045c1800a8343))) (q (q (w 0x2c845ae8d730bb2 0x2a7c2bc858f1336 0x79e2d984c709ea 0x22840aa817b1b55) (w 0x23dc09185b303ce 0x21fc46c8125109a 0x79e000801b1f76 0x2820f8ca73063d)) (q (w 0x153c1d3428782f6 0x67c1438891081a 0x13044509023106a 0x15cc2ba84f50946) (w 0x213480c88bb0b1a 0x25243c381e7118a 0x156443f812511b2 0x48c00d80011f76))))) (q (q (q (q (w 0xc7c162802e83cf 0xa1e07781d91afa 0x1c41468289072d 0x3bfc1ab43158b3a) (w 0x28b4369815d00ce 0x19e0338098865f 0xba04cc6f31291 0x271a198c1f114e6)) (q (w 0xc8c1548b93173e 0x1f40f88a731afa 0xd3e191895683e3 0x29cc19882c50641) (w 0xcd40e489de8663 0x2d9a0e4ce5b075e 0x31a40db4357858a 0xfc72a435f92ca))) (q (q (w 0x9946fd86df07a6 0x8de2288261046e 0x7c442b81bd0e05 0xa7a0deca2d018e) (w 0xac14e8095031a 0x19c40d8467033a 0x228407e80d50f9a 0x1f40c3884d037a)) (q (w 0x22bc00886d91176 0x1bcc37b879f0e96 0x61e51680c71292 0x336417484a3201d) (w 0x1ec44a48793050e 0x2cfc25b418d8fee 0x376c725899309b6 0x1c40c688cd1882)))) (q (q (q (w 0x44381889110ae 0x31c4a48793115e 0x8d427d88c5145a 0x234c4628a2d018e) (w 0x79c43f88d9030e 0x16aa0c6c0010036 0x17540e483771e1a 0x1ebc3ef871d049a)) (q (w 0x2bfc37586e10372 0x224470b807113be 0xc0446288af0e06 0x1fbc10786b2837b) (w 0x6f42f189dd11e6 0x19c45d881b0346 0x228407e80d50b92 0x6c0c388d3031a))) (q (q (w 0x1f8c3a5887f0022 0x25243c986f30dee 0x1b4c37a87f70f62 0x44628a2d018e) (w 0x22ea0c3c1e711b2 0x22440748315134a 0xdc1d340e9915e 0x24c4049809500c2)) (q (w 0x206c6ca819d01d2 0x22844268067106a 0x73406980cf04f2 0x61c43580e50b2a) (w 0x443a586f3018e 0x236437b8949145a 0xde43f81e70036 0x3ec428e832317b1)))))) (q (q (q (q (q (w 0x2a049c4c7151e 0xcc447b40e9882a 0x9c657831c830f 0x2f747ca800b0552) (w 0x2fa423185d9119a 0x224440d803b0926 0x61c42b807b00d6 0xbc18f418791b2)) (q (w 0x277c41a81b906ae 0x24c4508e1701a2 0x1fdc3d8870310ae 0x24e46980c7118a) (w 0x333c11e88470015 0x11720c6c03b098e 0x68c4b680950902 0x22ec40d849100ca))) (q (q (w 0x3542e4883500ce 0x24c0c688a101a2 0x31c008818711a6 0x236437b8a2d0e96) (w 0x6c000887f118a 0x2402032c03703ce 0x2a3c54c85d911d6 0x228441a84c7015a)) (q (w 0x73406e80cf109a 0x28b4063887f10d6 0x79c00d800100ca 0x40b4005401b806e) (w 0x14742bc8816806f 0x2d22032d0451b4a 0x1b9c1854067869e 0xa9c4504093837e)))) (q (q (q (w 0x19bc6ca89fa812b 0x3467dd817d018e 0x61e4808a51074d 0x22840c6c2a10f39) (w 0x384406d8896837b 0x1ddc3fd83af095e 0x6fe4a487930f0e 0x31cc053801d0dbd)) (q (w 0x1e4c7ef83f9037e 0x401980b11292 0x7445081930b8a 0x64c6bf84eb0036) (w 0x5e470840b18036 0x228446188ad111e 0x72600e89490f0e 0x22ba0f3c0011189))) (q (q (w 0x7445081e7037e 0x2244000801b0392 0x7c60bb801a8393 0xfe40c7834b08c1) (w 0x1e4c00e88a11fbe 0x7240f888af1292 0x2aa2058c0b10036 0x1dc03890510a52)) (q (w 0x74450856702f2 0xfec3d482e68393 0x1f8c3268565094a 0x1eb44a487930dee) (w 0x3df211ac7630fb6 0x2aac0e487a90ab6 0x1e1c3bb87ad046a 0x22841d789490f26))))) (q (q (q (q (w 0x2aac0e44235803a 0x22841d785ab07fe 0x18fc77241c9803a 0x9362ff801a847b) (w 0x7445085290729 0x72411a85d4853b 0x2bfc4a487930eee 0x234c2fe88911c2e)) (q (w 0x1fdc3d8801d1142 0x79c46c81f10db2 0x400d80b1049a 0x206c2f188348163) (w 0x3a740c5818f02fe 0x22bc058801b049a 0x79e11e87608163 0x16fc33e846b0c8d))) (q (q (w 0x228403b850900e2 0x1bdc3f187c9003a 0x7c614e89490f0e 0x21211ac2ef0015) (w 0x23340f88189018e 0x234c2fe8fd715fe 0x3a7470b86d90b1a 0x228446c88c51122)) (q (w 0x743fb87b10162 0x62612680010036 0x9bc2338f2d2041 0x277c2e6833f0a3a) (w 0x224470b8e2315fe 0x1b6446988d9118a 0x22840bf81891d3a 0x1e1c37b87e30162)))) (q (q (q (w 0x743fb87b11292 0x62612680010036 0x206c248830504dd 0x93442681891dfa) (w 0x62c0c2818f02fe 0x1b5400dc0b10036 0xe7c2ee89888163 0x7c600883148313)) (q (w 0x28b2126c28d0739 0x21fc4358fbb03e2 0x4440f8c8d31122 0x3ed443641118162) (w 0x936193824c84df 0x2d0a14ec33d0585 0x32e474840ed81da 0xf541e8429f8246))) (q (q (w 0x4452585190a6e 0x1c428e857b018e 0x2444487894d16e6 0x1adc76988d308e2) (w 0x1ec42b813309f6 0x1b72150c89110fe 0x16d41d9899300e2 0x2444255890f07fe)) (q (w 0x21d4436826f10ee 0x6c08882a0854f 0x413407b42a18162 0x35412a83ab0dd6) (w 0x2dcc2bd80450022 0x4cc5b89069129a 0x1e4c3c3862110fe 0xeb407b42e79292)))))))) (q (q (q (q (q (w 0x1bac3b0904d0a8e 0x15ec022801101aa 0x2dc4834894d16e6 0x1e4c17382a70266) (w 0xa8445089490f0e 0x100a150c0b10222 0x22ba153c8a10a46 0xccc00542a18542)) (q (w 0x147428c82870752 0x253462887b1018e 0x3b446988c50fee 0x3142143ce671122) (w 0x11c44a4894d04ee 0x22445b8857d11a6 0x21fc14382779142 0x44615080b10222))) (q (q (w 0x264c3798a4b01c1 0x1dc4a4894d18a2 0x11c457a857d00e2 0xc0427d8ddb11a6) (w 0x21fc13b889110fe 0x22ec45780b10222 0x38405881f081c3 0x17744c48e1a81c3)) (q (w 0x7c65a685748223 0x16446d289dd07cd 0x1b3440042778af2 0x1ec42b81db1da6) (w 0x62470d42878036 0x1545aa4189850e 0x81c4e7827713b6 0x185c2ee81db1f9a)))) (q (q (q (w 0x3840c48e1b0036 0x3c2a088c1890222 0xde41a88103051a 0x18844698ed506ee) (w 0x2c443f85df0d6e 0x1fdc3ea86f70e96 0x18aa081c01b0c16 0x1e6446683fd0872)) (q (w 0x369428f852306a6 0x15644698c511daa 0x49437b879f0e96 0x1eec08188a10c16) (w 0x21fc07081110fea 0x234a081c8910162 0x15145dd411184ee 0x215a0c4c3a10746))) (q (q (w 0x444493807b06f6 0x6c0c4825d0daa 0x1b040128dca8223 0x107c00581df1ab2) (w 0x2c1c5ee8b0904a2 0xb1438241898bae 0x186436689cb1d02 0x276461283ce83bf)) (q (w 0x386c0c481db03be 0x38408181110036 0x3a2471c8e8083bf 0x9d411d824b0282) (w 0x76c2cf805513b6 0x26e41a18f468283 0x1334348800b1d02 0x27641e28141156a))))) (q (q (w 0x185c1d183a11312 0x6c0c481df1c36 0x224407081030222 0x446826846c8207) (w 0x1dc7a687c10dd5 0x2dfc29780cd145a 0x40b429988771916 0x17c0058821007e)) (q (w 0x243c2ed8a231da6 0x1f5413789110a3a 0x1e1c3dd82a70fee 0x215c26f879f0eee) (w 0x244437b89490fea 0x21e41378f4f121e 0xfe2ac801b10ea 0x66c3411a4d))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644890810),(1,17531416866987303042629638),(7,136355214319802),(11,70730425570698803507068954),(12,2332729673507765141262236626665482),(13,2031802),(14,1761313),(22,1116992772810154017),(23,101716906598566),(24,6752269527285920596103),(25,126458870415393),(26,127005875159086),(27,8670987648567543480454),(28,995415378846400626),(29,14698537099),(30,8080218893171848118294),(31,326709291991337531973889645483710097080352),(35,58830448975883),(36,11437499287489785290790),(37,8264555720170210017302),(40,4746655840237035087323690811236497),(42,70730683757550851753107622),(43,1121499123834839191),(45,594267440659900176538755268723),(46,936862535705043083),(47,5050914267818050115006633964879987),(49,14161666199),(50,7139990078500473355283763900833824),(51,824191721117319194),(57,74962256289203565623631904),(60,9150666024533581226016),(62,1035928528602734689),(64,60150021258161001077572885187320447008),(65,963884132261617799),(66,123708749561889),(67,136903090692231),(70,842273747042017394),(71,1058464124160827537),(72,71032730763038616022532234),(73,421970241867849670449804223631259066351634),(74,117651435421722),(76,287),(79,9150666051479267491886),(80,34458186293667916167774230),(83,1008920128266493985),(84,65894242384129611611045921),(86,8338914727845095194738),(88,1974458),(91,8634116677870652891271),(93,571984519989683841333472575603),(97,116562125734033),(101,1040445326933696657),(102,9187316318855106994291),(104,5801308953488906842218192614342688),(107,11437373171306787553299),(112,1008926177124368416),(113,7140235158587364105593138566135835),(114,100063678693408),(116,8634067138824708964486),(118,8486470661088258187378),(121,127008023109785),(122,4462664967887481000125215976611985),(123,12618090910408166268998),(124,7969961764346053001242),(125,8302021239699354017990),(126,10552519497145412935712),(127,121510599196879),(128,11878760480),(129,69823731151933646819827744),(131,972895730905170071),(133,132503030603822),(134,1080983769819512859),(135,124255217016946),(136,1010193832474650401088538771488),(137,1085468127255675049),(138,299616249887921613549110247446),(140,1842015682263515158),(148,517946396431958042),(154,1824007880823758854),(155,8523413695980551921847),(156,27202970889757340920266758),(164,69823546725036846612226080),(166,9150666051479266508839),(167,123709286916303),(168,7342529416892083051269769405071392),(170,136354475982937),(171,788225053955506321),(173,8855473096556791849002),(174,7583760401),(175,12550856818),(176,8855473083357954695207),(178,132502560841774),(179,1040455772025577518),(181,8080110801832988901398),(185,132506587021408),(186,68009751716821545016410145),(190,157232310468630),(192,67707889498576275437781052),(193,1058466873409659014),(195,7933054828629254676630),(198,86446867058562753167286304),(200,1585329197751664657),(202,116004315774998),(203,53332421509149),(204,102816619053134),(205,1080990362527006776),(208,391845606932799520),(213,111234457600773039487164461),(214,32038231518424478720802822),(215,222104838832168),(221,8523409193480704680050),(222,86446867058566609511047200),(223,4464630036425815547983),(226,31131758528153741401669642),(228,7018540703383674711204482638946330),(229,30829305680793252013359110),(230,32439284269085),(234,61484056442545548688442607980019204146),(240,8523413684433464967302),(241,6936818045462168944774),(242,70729023424457031457062934),(243,1010270297401720953201092100168),(248,8855495625552529277082),(249,297140369993849804640953368608),(250,7859263322892843270280),(251,1612345298024603689),(252,1058472920454709362),(253,8338910223695779127410),(254,72544072541012140537995378),(255,222656406372362),(258,127006882013353),(260,5030631862747944149651495550648375),(261,136355549880457),(262,7416487435123968778406),(269,17531121683048928624328710),(270,19109802615014026643901938234648879110),(272,102815948431406),(275,50029926727699),(277,9150666024530091565088),(282,527426233476203905599208038538),(283,21377026328424071203255110891062785102991641935878),(284,9150593966938469662752),(285,1053944579131490442),(286,13577312603838975025229),(289,60149737269758787654810196241998233606),(291,34760565381062160053256230),(292,111225640025576760706310201),(294,1441214006856851488),(295,1950154857059385376),(296,1058470170803470504),(298,7017998481112405523214116505993239),(299,846853145309220564801958363154),(300,8080516178031825469574),(301,132502292406318),(303,63229100089351),(305,1396182408629731377),(306,4746623651680836168893726309089286),(309,1360118426701742121),(311,8855364999164914704442),(312,8523238035801391882410),(313,579423646312085170754906849436),(318,93698650796019503876988961),(320,1121499123834781831),(321,16174415905),(325,132503030833198),(328,109412029908202684592807978),(330,8892172917275247042606),(333,8892154881982526660654),(334,1121514516997644435),(335,66498963696989239449387035),(337,13577312588992681992237),(338,1117019163707097185),(341,411099983824577139094696388581190034382892),(343,8855274910680901091346),(344,100061396860954),(345,508950192562036768),(349,1058469619772547207),(350,4206132398073284255767),(351,60152110579100131999609017030832554055),(353,968375087236817043),(354,100617462112370),(356,102816485367922),(357,1121511768084078706),(359,102816619585650),(360,100617327632498),(361,102816350888050),(362,100065960714272),(363,819754100241612915),(364,569516195771272647961903939699),(365,837769598262763635),(367,34457595853725325345546272),(368,8356649896469834682729152777682976),(369,70730683825120790692946095),(374,115461137539186),(377,12415631392),(379,7969808679346279465096),(380,9150666051477992169518),(392,1080993118353318027),(406,34396228847257104832622603901237198876),(407,4169229903275090984977),(412,8338914710249687531634),(418,1121523314097201198),(419,75263159303789047847223432),(420,1116996623853338792),(426,7505387856700126030729720984199195),(431,1058446529827037329),(436,30239187271703),(440,127008090284239),(448,2250764014361208225820),(451,1042420474522404676952757035030),(452,12685099164),(453,53330005327897),(459,17833685179344264362016774),(472,66524144861216),(474,1085496714557874315),(476,50180425797706665224329715836525076522),(497,9150666051479267237934),(501,1058466323519627468),(502,1058466321505951790),(503,53198934889711963091337350),(504,86446866914381592246206496),(505,455612715245090992391564951686),(506,1950106471165780000),(507,1441245343005392928),(515,240187571662398902717919789084),(517,560804450630298467830773527373399300587526),(522,1053963273782313099),(523,74962256181103973447884832),(528,13356496605560697380906),(529,6899870505871676227698),(537,1035930730847658123),(541,129205166882862),(542,8855495628299160141870),(543,1067473522573025395),(544,111611974221965),(545,527426234951974958342899630214),(548,4464630033127280664608),(549,554663031952743786334015193110),(550,102816485187731),(553,132504976212001),(559,1080993118353318063),(567,11806974655894640771104),(570,1080987069696835665),(573,596757828733772546174040121489),(580,1121523315238363340),(588,72845861093901949281116299),(590,1058470170803527726),(597,481935193277063238),(599,12766687180113188610067),(606,118211795902578),(608,120410819158130),(610,117112149532786),(611,120410953375858),(613,118211661160562),(614,120410684416114),(616,1121513417150193778),(618,32038784983802034270830602),(620,136904701567183),(627,1053944578527281198),(628,977399330868158599),(629,1008926175781453851),(630,19109802615014026643901938234648838150),(632,1121514516997365874),(633,777461105199508220569635397678),(634,990912328974418034),(636,604182446987125824255425675357),(641,1540279456911474758),(642,1540279456911474710),(643,1058470171138973835),(644,1540278906820018198),(659,8264825971336050040848),(663,1837521980254421017),(666,132506654728361),(667,36271058496239748084465688),(668,1121520566727778418),(675,72544035606949261717733408),(677,123709622419609),(680,75263048690874751508447377),(681,62126165450784),(686,103371201177185291808202822),(688,1558296054712647754),(689,72846451511323793389117610),(691,1558295504352788506),(692,8154447287109207810198),(705,1837521980522823709),(712,121510733349021),(713,508960090112991264),(714,10552519497147426201632),(715,86446867054045415550410784),(716,74962256262121486197055520),(717,6936818041063652671602),(720,8338914727844826472562),(722,12987052816778052313120),(724,58830449360938),(726,11437526324480443850790),(730,117269752542751101043810383),(732,824256598410469415),(734,10552596076484711604256),(737,57494912166266088324436146942078353434),(739,986406529787338887),(747,129208120270962),(749,15436898419),(750,15705333875),(753,8301967166263631487121),(767,1835041),(770,13208413748962376736809),(771,10201727009),(775,891425031574052344718489354278),(777,2029376059480614297610),(778,1085494518957334697),(786,47834259308566),(791,4543715363933071692003986176606342),(793,127007485247511),(794,71031328720404924974973062),(795,311),(804,614088988361052308435596820512),(807,972895731106496535),(817,7464223873909382567510261274902572),(818,560846487607681651636061303842872865718304),(820,71032730817071915745009831),(821,1067416340786896938),(822,129207784317098),(823,118211393142934),(829,1121520566324584562),(831,1117005969500536889),(832,7343088965789655503642497999257626),(837,12987052816778924843040),(838,134705409581170),(839,134704335896755),(841,134155586912370),(842,134155586650226),(844,1099002567986659442),(845,124258908258418),(849,75262532168530987465097330),(850,112443752355270242096021554),(851,136905641074802),(852,136905640812658),(853,134704470073458),(855,136355885252723),(856,136355884990579),(857,11409432625),(860,7416487435122425118868),(862,118211594076249),(871,131953543487632),(873,432),(878,213856219643910),(879,1035945575932575878),(880,216055242899462),(882,213308745809960),(883,34456636623030742931537938),(885,224851335921670),(886,224853617901608),(887,3449143),(888,4464621025927287398432),(889,3514655),(890,3547451),(891,413),(892,1013430326910378119),(894,1085494518957334663),(895,896319142465953906),(896,571990866813037042330451271712),(897,1687599),(901,1117015865104793657),(902,3547423),(904,9150602992287317287026),(905,1687696),(907,3187043),(908,103366643826827),(912,3186987),(914,70729835076710823032340616),(915,3481903),(916,3547439),(917,127008760848519),(919,9150602976892342558834),(921,8523287577596651708530),(922,3383607),(926,3547447),(927,8634112177563386011744),(930,1058466323385409671),(931,7859263338288086687922),(932,116010826260627),(935,14943150779229098213398),(936,12214525975),(937,3547457),(939,6287799533827022899667315317899304),(942,3252597),(943,222656742391880),(944,224306009833544),(947,3318087),(950,972895730300936330),(951,3318091),(953,1040455773166362759),(955,3514703),(962,1058472920455176375),(963,3514711),(965,129206173704365),(966,3383643),(968,69823509831548701609443443),(969,3514715),(974,1288077325875019802),(976,129205167063086),(977,1085485721588998279),(978,48384350666807),(981,3357699279667998572614),(984,3449191),(985,3481959),(988,36271648864101102147436584),(989,3416427),(990,3481963),(995,3948067152569081397327),(997,2454411749915450809180565459435543),(1001,3416435),(1002,3449203),(1004,1121514516997619865),(1011,1008903635055517729),(1017,3416411),(1018,416),(1019,420),(1020,424),(1025,8633918497494601515146),(1029,871584749544235018415329902624),(1032,8670956121173276205203),(1039,136351656902713),(1042,2213875024315052933142),(1047,8855274856800871374880),(1049,284757040223115861970487869462),(1054,132505781616673),(1055,1040432681274720302),(1057,8523413693780991590574),(1058,179771359182854),(1063,594278926598772041047759052832),(1064,1053958323832209555),(1065,8597025012095827361942),(1070,117659959230487),(1085,124256760250451),(1094,7505070978810781986970028349177906),(1101,1040449725651345608),(1103,8892299034010014236811),(1109,1040445326731444279),(1115,616567892599378012461369319538),(1127,238048294338592),(1131,1117016964952383602),(1133,986407080079966322),(1137,13893189713),(1138,13893189833),(1139,1121499123901980838),(1143,9150621011627119288416),(1144,9150621011629736509529),(1145,4026925088),(1146,1288079525166710806),(1148,8043748798918967836787),(1152,119311441690777),(1159,53332488618016),(1160,53332220182560),(1161,3099395317540793450536),(1163,66528238829624),(1164,517972787932479526),(1167,72543592885088743304986653),(1168,118211393020039),(1169,9150666051479267770566),(1170,13208332681418425950255),(1172,127008023109782),(1173,119311240388806),(1174,13893214406),(1175,544997684231667760),(1176,116562259992721),(1179,2250768520160596983833),(1180,129205167055014),(1181,8670987648569691291822),(1182,11142297321521979711530),(1183,13893156945),(1184,1657386792259289135),(1185,846779546565165170),(1186,1441214006924009504),(1187,972895731307430002),(1188,428),(1189,7932924208295196278922),(1191,6936818031165765992494),(1192,13960339527),(1193,409860005374984217),(1198,1040450275608043655),(1200,1040440377856114857),(1201,15033565217),(1204,1044962120431952007),(1205,842271545871089778),(1206,123708951281809),(1207,972895731106128019),(1208,1396182408629731366),(1209,11806461172968749006865),(1210,136355885252793),(1212,109962371203209),(1214,8043748803866770071667),(1215,986391134678147211),(1216,11409866798),(1217,120410483581133),(1222,3514721),(1223,3579082725449796026397),(1225,50032745381907),(1226,3416379),(1228,707150362641645626),(1229,53332488683552),(1230,102814874558598),(1237,75264635128894884081279129),(1238,2066283055127843782678),(1242,963870386218524806),(1243,96768768712843),(1245,9150593984536427307062),(1246,72544072590571531473723507),(1248,123624987840968476690931730),(1249,842269349062525062),(1250,986407080079843475),(1251,32438948806682),(1254,100617461899411),(1257,968390482010407057),(1258,121508719665298),(1259,8634062628076712550547),(1261,127005875364010),(1262,12483526717),(1263,13208413754460270542886),(1264,238046415110166),(1265,8670811987840976789619),(1266,102816149790859),(1267,8670987641972487217325),(1269,842274297670213779),(1271,131957301846188),(1272,1080987070167130256),(1273,127007553347719),(1275,120410080493651),(1276,11140472878),(1281,8486484158686758821927),(1284,66527433523256),(1285,102816753819802),(1286,1053962173465280683),(1287,136355885252797),(1288,1918659564040838266886),(1289,32340684347767820887670790),(1290,467996951341241270804879163528),(1291,1117021357562339383),(1293,114363102060679),(1294,136349642858551),(1295,579425459663930110100767072390),(1296,8486470650642897944723),(1297,8486488680436113793171),(1298,132505379938511),(1299,8855491060922825105507),(1300,129207784136843),(1302,2147696662),(1303,1967609156999509520645767469121554),(1305,986406529451647123),(1307,990912328639144083),(1308,12685009069),(1309,11745444009),(1311,119302850658359),(1312,132505044328583),(1313,1044962121572802695),(1314,13355960682153647882282),(1315,481918149437308975),(1316,1058466323049865370),(1317,29319734988387194905903110),(1322,7748465774756885626994),(1324,1121496922798055538),(1325,1013431426891849943),(1341,114363102093451),(1344,7896138809287613046923),(1345,75264487744112170787610739),(1346,596757828733772546724802691217),(1347,842273746773524594),(1348,100617260679225),(1349,842273747041992818),(1353,124259646742642),(1354,1017933926604423282),(1355,1058466322915647686),(1356,118211594494102),(1358,96767426256942),(1359,120410617782426),(1360,265743168031686678),(1361,1017928977057505394),(1363,12618036865013211848759),(1365,1504253408134668358),(1366,6774587279018832520536411041497158),(1367,481935743771099215),(1372,8634044614227690414194),(1373,12765628837499559862301),(1374,12175256457150223441930),(1378,1040449725517127830),(1381,1099002566443196530),(1383,1747449987975569480),(1384,968390482009923719),(1385,1085494518957400233),(1386,130306356666570),(1387,100617126207534),(1389,1017933926738837618),(1390,65289853400927223210492040),(1391,65894464024291018871464051),(1395,1058459725509836934),(1396,118761685926023),(1399,517972787932512298),(1402,3579082731498519478331),(1404,1080993118353580239),(1405,124259109585010),(1407,13208413754460270772294),(1409,10200997911),(1411,1121523315976364201),(1412,1121520564311597170),(1415,1040455772629491847),(1416,8338770595064497520754),(1417,129206576603275),(1418,1058469621718966407),(1419,98967926169768),(1420,1080992019110232231),(1424,1117016966630621298),(1426,1396163716999209010),(1427,73752592536779443454320793),(1432,9003029041347177382002),(1434,98416425255046),(1437,11806425144171730042905),(1443,26391433527334),(1444,4026990624),(1445,6510051384),(1446,1080993118353596618),(1451,544757697290793403921059741836),(1453,4132561606655254822952),(1457,1121523315976626377),(1465,436899196801646618),(1468,1085496717980950733),(1471,1630361895557636173),(1476,1040450275608019079),(1481,3758489632),(1482,118207768879242),(1488,70730056608798486438461555),(1489,544997681010171936),(1490,846779546564911218),(1492,579422134970316159343226077299),(1494,842274297670320242),(1495,534854176828936409132123234440),(1497,62126433886240),(1502,1540294300318351379),(1503,1085496717980852429),(1504,136903762043084),(1505,71032730754029767500349595),(1506,1121523315976560841),(1507,8560329705974532849870),(1508,136903761952921),(1511,517946946456313882),(1512,16711385121),(1513,842273746773524627),(1514,968376736504135827),(1518,1017933924591100018),(1519,120410416431258),(1521,1121511768487010418),(1523,70730646958599258543751206),(1525,1044962122311327951),(1531,13893156939),(1532,112443752355270242096283730),(1534,986399382491603098),(1535,534854175943384603354314457224),(1537,224857711607857),(1539,842274846687944858),(1542,1121520566459342962),(1545,9187460451637516640371),(1546,129206509478033),(1553,132505044304017),(1555,1017933926738862194),(1558,990912328840200339),(1559,1040455772629557383),(1560,1121520564580032626),(1561,1044962121035858055),(1562,1044962121035997319),(1564,12766200861180407021594),(1566,1040449725315375251),(1571,6899902034917157068915),(1576,508960090113040416),(1577,6936818041062712983666),(1580,8375664079363223412871),(1581,56826413437437135541125235),(1582,972895730905047175),(1584,102816082641050),(1587,1013428126947156118),(1588,100617059377297),(1589,1098981675721973874),(1590,1058448728716075162),(1593,123159127375905),(1594,118211392749703),(1597,224854087524358),(1598,213308745850927),(1599,222657211752454),(1600,123709890822301),(1602,1441184319908610073),(1604,102816485294234),(1605,8634112156672665083962),(1606,113261912653878),(1608,128657893703713),(1612,1035927981598785670),(1614,109413152407687),(1615,124807925784691),(1616,120960977551507),(1617,11140997169),(1622,71032730812578761746538634),(1625,1117016964482875506),(1626,986407080079450226),(1627,1099002568590942322),(1630,1040448076048335047),(1635,72844680538322124993282214),(1636,1121523865061097589),(1637,114363102445643),(1638,8855419053355559501905),(1639,986406526230118514),(1640,121509928083658),(1643,1053962173465280650),(1645,11812552750),(1646,1098993770350174322),(1648,6125438744705404038538038238920710),(1649,1017933924859535474),(1650,8338910223695174844530),(1657,65288783381671362860073107),(1658,9187537021625127215218),(1662,1040455773166624934),(1663,1040449725651321031),(1667,8855446083207043825808),(1668,63779392602162),(1669,616562451916671906465533198450),(1670,11437499272096421175334),(1671,986402131471908998),(1672,8523368657782637453447),(1675,8855495625550381531290),(1679,74962256293718162583183475),(1681,8486511180284925698087),(1682,8670987648570161209459),(1692,1540279456911474743),(1698,851283145722814619),(1700,824256600088977543),(1701,569518312461471699435135221875),(1704,986399381686542483),(1709,102816753819818),(1714,1035945575932190859),(1715,119857237205085),(1716,101717107900569),(1717,1121511768352768114),(1720,9150634525731381903510),(1723,1017931725836279922),(1725,8634062630277010899082),(1726,968374537145409671),(1727,123159932780577),(1728,71031291772857637833588850),(1729,15033663521),(1730,103371644007166285533864018),(1731,8634112154473641828406),(1732,96768768680071),(1733,127005338452103),(1735,1058448728514551943),(1737,123159933321309),(1738,968391028141899890),(1739,127005405601927),(1740,788223404620783751),(1742,96768768532615),(1743,15033630753),(1744,132503232192687),(1745,129758144512139),(1746,12987016787981905813536),(1748,8523220017003292156018),(1749,66194370657973198062354454),(1750,102815948218414),(1751,950359589014364275),(1752,990912328639144093),(1755,986405429805555859),(1756,1121523315976298665),(1757,1396207701826396210),(1763,70730241089747271422132338),(1766,981901830581215370),(1768,981896331680506002),(1769,1117015863091470423),(1770,1117015867252736089),(1771,343),(1773,128657490829387),(1774,972895727415115923),(1775,1116992773346951200),(1776,123708951306438),(1780,128105185665196),(1781,1053962173465305226),(1782,1008921775722152029),(1783,896308694488260742),(1784,66498484158208914712928410),(1787,517973337956999210),(1789,2877899250978227568646),(1790,963853889651212320),(1791,9150593986729276547159),(1792,69823509827029160740732951),(1794,120410617364573),(1795,13208386729564038815782),(1796,129207314800794),(1797,70730646787462470421659686),(1799,824257699667894444),(1800,103367400792108542871592982),(1801,11812593703),(1803,126457662332999),(1804,108203325485551235583762470),(1805,1425487),(1806,70730646931632093517660294),(1809,136354877808745),(1812,8707921672960638042284),(1814,108203104088588605979025455),(1815,8671010147324763955334),(1817,1080993118353195178),(1819,1058472370632253579),(1821,4243233054552609906714),(1824,132503701938349),(1825,981870491076845706),(1828,103366643605651),(1833,842273747646120104),(1835,8043694750228364476572),(1840,990912328102273181),(1841,1058466323049701515),(1845,103916332548273),(1848,71032730812568866141888668),(1850,846779546565165203),(1851,1080993118353236138),(1852,9150666051479267631279),(1853,61146921975063847792725458119500890152),(1854,120410617364555),(1855,968375087236792467),(1858,114363102224523),(1859,11437499272096421175318),(1861,846779546028318867),(1862,8523382168583667310797),(1863,828762948898177171),(1865,8265123242997524987979),(1867,8486186851289478258711),(1870,1277985),(1872,9150620988537844391975),(1874,1396163716999208998),(1876,6287829244992428595538186706436102),(1879,1441214007192444960),(1880,175925887426585),(1881,61479228978963046655519744161149763624),(1888,126454038577185),(1890,1441218405239021600),(1892,1117024661197946937),(1894,1013430326775996573),(1897,7932937721842857205875),(1902,8043748803868984664179),(1904,15200626076826045120544),(1907,1657386792527863825),(1911,213858971246598),(1914,8634058125025498710151),(1915,70730646931628243549544618),(1917,136355885293748),(1918,123709756661965),(1919,213858702778378),(1923,2176950012070290743302),(1924,4026990640),(1925,7504788693721075031186426613301288),(1927,27179474962),(1928,16106528815),(1931,1080977165501472815),(1935,12986944727088460570656),(1936,103916131229862),(1940,842272098311438490),(1941,11812519982),(1943,123157785034785),(1952,8080516178031825715357),(1955,117657945956491),(1956,8707921672962383143112),(1962,981902378725490711),(1964,12027736552154121953286),(1965,131955220676655),(1966,6125540257300004097690147737665578),(1967,119857237680263),(1982,12618036865563303231567),(1984,123151476981792),(1985,1116994424628740273),(1989,103916399558813),(1990,1117005969499996217),(1991,16643465271),(1992,75263491412736369298186390),(1994,481917599077490714),(1995,13577731441902855397424),(1997,8855491099955487432747),(1999,1179727),(2005,1035927976699158551),(2007,1035927981262946350),(2011,8855495615104014434443),(2013,14631256091),(2014,6899911046515867697290),(2015,98967926202513),(2017,8671005645374336917638),(2021,128655343083563),(2025,1058470170803527819),(2026,517964540790104090),(2027,886401642377635721902182555727),(2029,136353267449976),(2031,12765664862997775466522),(2032,9150638968851158327395),(2033,1008909131271200861),(2034,1080972771884539985),(2035,7600878292671192629274),(2036,136901614207129),(2039,842273747645841542),(2043,128650578813027),(2045,12416524334),(2047,968376736571383955),(2051,1360149213027319846),(2052,12765664863547799822362),(2053,481918149437284378),(2056,1080993117078151307),(2059,8671005662968670707846),(2060,16644964449),(2061,96722330548270654896406560),(2063,119856431841313),(2064,62129386946608),(2065,1540297598853333017),(2066,945838393240854617),(2070,1058470171944280203),(2071,1657386792527724591),(2073,59487983428382150590640564383324520527),(2077,123323420545417065324085277),(2078,1040451924674601105),(2080,12987016787981905428497),(2086,1837521980254511180),(2091,544988887064903712),(2092,91277847448039477437923375),(2096,131951059927073),(2100,12765664862997775466555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f460187b903cd 0x20ac8168c850a66 0x215c769805f0016 0x147426f828d0512) (w 0x151c170807b1b4a 0x288c2ed86b7117e 0x1bdc3e4879f0e96 0x1e7c6d288d28283)) (q (w 0x46429741898dee 0x173c5bf88351496 0x314428e805f119a 0x1c401b818911a6) (w 0x288c2ed8ed300ee 0xfc0a087f50f76 0x6c07081030162 0x11a420340379c36))) (q (q (w 0x2ef4157811102a6 0xfe4a48787075e 0xfc238903b080d 0x1bac1d786f70f3e) (w 0xebc5de807700e2 0x228446289490f0e 0x3842ac80b1006e 0x3a201bc8910206)) (q (w 0x19428e8579196a 0x234c2638c511b4a 0xdc36a810301da 0x6c37b879f01c2) (w 0x3544e0904c807f 0x23141d780a11556 0x234c2388c511b4a 0x1e7c3bb803f1142)))) (q (q (q (w 0x40c2ac86f71292 0x6c07080370daa 0x7ca01bc8bb1122 0x28ba01fc5e50c02) (w 0x124592812b03da 0x1bcc15a80dd0f3a 0x17e3fb86ef1292 0x1bdc3e4866511e5)) (q (w 0x1d41bc839681d3 0x93471d8bb3025e 0x21aa081c6f70e96 0xacc4694037806e) (w 0x2244058803710fe 0x17e02f887e806f 0x20d2088c1ed0395 0x12ec67f41198a92))) (q (q (w 0xc3a0a0c5150a32 0xad4743812b0222 0x62623389108223 0x22ac0e5c93f1221) (w 0x79e770904c83bf 0x7b61b8853d1135 0x81e0318b350d35 0x7b2125c5431605)) (q (w 0x47a12ec8a11826 0x8c00f8f911256 0x3262011c5f903c2 0x284213ac465193a) (w 0x75404e82eb0c02 0x1ec41ad86890d0a 0x1b4c37a87f70faa 0x181446c41d5818e))))) (q (q (q (q (w 0xbac0ea86e50232 0x90410c86851dfe 0x2f3c15a81290b9e 0x3643fb87d50f62) (w 0x8f208cca2d019e 0x95c2c28b7f0bc2 0x37ec3bf879b2082 0x1bdc3e4879f18f6)) (q (w 0x1fd43dd89490f0e 0x284095812f024a 0x9040d641258266 0x2f3c09480d30086) (w 0x365404741338022 0x6b62988592811f 0x28b20eace13061d 0x8667ca900b057a))) (q (q (w 0x7563fb86ef03a9 0x381c82083db0b05 0x37ec37581391c16 0x79411d82b70372) (w 0x1bdc3cf85590076 0x11c13087f70f62 0x21d443b825f1916 0x21141db404788a2)) (q (w 0x4e606e80d901a6 0x1d415b82ad1425 0x8ee3fb86ef061e 0x1040e180751d51) (w 0x24040838186847b 0x5f2083c3a70776 0x61e386873d047a 0x11c46d283af1559)))) (q (q (q (w 0x25ba11ec5230a3e 0x8f445042578992 0xdc4478406580ca 0x39f42d4423d8a3a) (w 0x1fdc3ea86890946 0x8f611e8dd484ef 0x215a0e7c1cf10ad 0x89442b42318462)) (q (w 0x8be1178856844b 0x215a0ecc1d910ad 0x74442b41dd83ba 0xa1e4b4885683a3) (w 0x215a146c29910ad 0x76c42b422d845a 0x74e0e9885683b7 0x215a14bc29710ad))) (q (q (w 0x9b442b42938526 0x88e111885684db 0x215a14cc9e510ad 0x28e442b42a193ce) (w 0xabe51d8856854f 0x2f0a159c26110a1 0x316442b42bd84c2 0xba6623885685cf)) (q (w 0x215a0f0c26103c1 0x32b442b42ef9b32 0xc2e6a48856860b 0x215a18ac93910ad) (w 0x367442b431d9afa 0xcce4ed88568663 0x215a19fcd8910ad 0x185442b434b9d16)))))) (q (q (q (q (q (w 0xd4673c8856869f 0x215a1abc2611c51 0x31a442b435b99ea 0xe461308a2086f7) (w 0x24ea16cc26105b1 0x44c42b439384c2 0xe5680888568227 0x215a0f1c1e310ad)) (q (w 0x126442b4399876a 0xe7e2cd8856873b 0x200a1d5cdb910ad 0x1dcc42b43ad84c2) (w 0xeee6cb8856876b 0x215a1e0cd1110ad 0x252c42b43c39486 0xf4e1308ba0878b))) (q (q (w 0x215a1eacfbd10ad 0x31b442b43dd9ce2 0xf8629a885687bf 0x215a1f2c50710ad) (w 0x25fc42b43e79b16 0xff6540885687f7 0x215a200cd4510ad 0x331c42b44039c1e)) (q (w 0x101e7178856880b 0x210a204cda110ad 0x3bdc42b441b84c2 0x109e6c08856883f) (w 0x1c92216c43310ad 0x36a442b442f84c2 0x10d622f88568867 0x215a048c2610121)))) (q (q (q (w 0x363c42b44378dfa 0x9c613888568873 0x215a222cc6110ad 0x380442b44559386) (w 0x11666f4885688af 0x215a22ecb0f10ad 0x390442b445f9f7e 0x11ae542885688d3)) (q (w 0x215a236c9b710ad 0x158c42b447798a6 0x93e127885688f3 0x215a23fc66910ad) (w 0x55c42b44238846 0x12067e1885682af 0x215a02dc05b10ad 0x79442b402f805e))) (q (q (w 0x120e3f3885683cb 0x215a242c59710ad 0x11c42b42bb8576 0x7560ea8856808f) (w 0x215a1afc35f10ad 0x8dc42b40cd819a 0x9961328856846f 0x215a02ac05510ad)) (q (w 0x9d442b40bb8176 0xb8e171885684eb 0x215a23dc47b10ad 0x984011405180a2) (w 0x98600e88a08047 0x3caa243d0091141 0xdd4479448b804e 0x123e0dc8980891b))))) (q (q (q (q (w 0x43482686431dcd 0x37ec275844b1e0e 0x4ac0098e0918f6 0x37402481230082) (w 0x125645084510f3a 0xc3c06b80df19c1 0x10c26a40d78386 0x3c2a24bc875127a)) (q (w 0x125c15a837901ae 0x2ecc126855305ca 0x1ca437b874b050a 0x1fdc3ea86d30e7a) (w 0x934192849681af 0x21e441782851766 0x1b4c39486f70e96 0x34242fd8cc8892f))) (q (q (w 0x14541d484a30bd2 0x1cf418780c70a32 0x12663fb87b10da6 0x3643728eef0265) (w 0x2e4c550824506ee 0x3bbc51640d99696 0x12643728307038e 0x1254479854906f2)) (q (w 0xca419284f3106a 0xdc12680d90646 0x1bd445d88c511a6 0x1d2c3e4870d0e7a) (w 0x6c31086f70da6 0xe5a06cc87f056a 0x9341bc806f00ea 0x234c37b874b1d5e)))) (q (q (q (w 0x22842a48498838f 0x231406b88350386 0x1adc2a98b3b0646 0x234c15a86f70e96) (w 0x36400d8621092e 0x35e00d86d70bfe 0x3667dd81331459 0xec40887450015)) (q (w 0x1c340e6884d037a 0x23c41a41338da6 0x254c45080c71036 0x22bc2ca8a2d065e) (w 0x35c18088d31f76 0x21fc09986d30e1a 0x22440328c50811f 0x188445d88c511a6))) (q (q (w 0x25243bb86f70f3e 0x23c07080658ab2 0x17fc00d86d701ae 0x93a047c01b0dae) (w 0x1b5404740d78652 0x374050408f8036 0xe2c41a40a1918a 0xca449b8eb08267)) (q (w 0x6f637b874b106a 0xde41bb81eb0ead 0x1cf45a48b931a1a 0x23a0f5c2b50da6) (w 0x14744cd400f801e 0x1e7c6d2901a849f 0xbfc37b83230e96 0x36dc44884f90712))))))) (q (q (q (q (q (q (w 0x1ab416d80a311a6 0xed41d381410016 0x2be400e8b631782 0x21cc02f886c8147) (w 0x7ac1938f0a85b7 0xb6c15a835906f2 0x1adc04785df0c42 0x1fdc3ea86d30dea)) (q (w 0xb741078af9001e 0x1b5471983ab036e 0x17fc00788a1011e 0x368c1d581b70146) (w 0x3c36a865706ae 0x2a051c301011e 0x328451482bd076a 0x104c69281f1169a))) (q (q (w 0x28e04780a316f2 0x4a4344812313ed 0x4a63fb87d5056a 0x1734107863110fe) (w 0x1b442f6851283e3 0x1a24191869d0946 0x173415a8e870d0a 0x1fdc3ea86d30e7a)) (q (w 0x9bc35980e8857b 0xaf443c887310da 0x28c35b85df03e2 0x5040638489003a) (w 0x506047800f1782 0x632137c28501d1 0x18e410781291e5e 0x4a6369870d0832)))) (q (q (q (w 0x17e448805f1175 0x17a0c6c48f061d 0x28c2e681290bfe 0x1b5432b81411142) (w 0x7c431c405f801e 0x28e02f84130146 0x27bc00e8e8d006d 0x17c04780a3087e)) (q (w 0x36202fc00f0daa 0x21fc2ff80a38c42 0x12b4457405f80be 0x22ec17088d281b3) (w 0x22440f586f509e6 0x3aca094c6f70da6 0x154c5d9824d064a 0x1d2c3ea82b511a6))) (q (q (w 0x177c31086f70fee 0x3c047887f0d6e 0x1b5402f81418bfe 0x1e2c66d405f801e) (w 0x28c02f82250832 0x3c36a814110fe 0x11c413781288147 0x21fc31088d31122)) (q (w 0x3c05185df0d6e 0x3c36a88bb011e 0x8942418cda8147 0x50202fc0a300be) (w 0x1b5c007805f0daa 0xa841d3405f801e 0x81c0fc867b1a16 0xd6c22e83e50016))))) (q (q (q (q (w 0x28e2eb8bc515f2 0x17c007887f038e 0x1a6a02fc037011e 0x1b5c02f408f899a) (w 0x2441d3405f801e 0x17a004c0090cf6 0x1b5400786d70bfe 0x11c3ce400f801e)) (q (w 0x1c3443c887301ba 0x11e450800f0da6 0x171c0318bc10a25 0x95a02fcc750792) (w 0x21fc00581bd0a92 0x24601d801b00be 0x84c5224047808e 0x1b7c1cb811107f2))) (q (q (w 0x1e74024812f0026 0x1b4c39e870d01ba 0x4a645087f50f76 0xc943eb85cf0d49) (w 0x2c94777812f0222 0x1cf438680dd0f3a 0x1fdc3ea82b50da6 0x37c0f24141919a)) (q (w 0x228402382b50282 0x1adc007803b0122 0x462023c0370036 0x502048c8c51f76) (w 0x2444508129001a 0x1d2c46688d3049a 0x6c35b800f0dee 0x11c070887f008e)))) (q (q (q (w 0x289c45f40478bfe 0x37e36b801a8123 0xe3c6864047808e 0xad452381c320b2) (w 0x11c43f88cd118a 0x3c36987290e7a 0x4bc0098110808f 0x4e02480dd0f3a)) (q (w 0x2282024cb6303d9 0x177401b80490026 0x3c369873d0e1a 0x11c43f80010bbe) (w 0x17fc02380010dae 0x1b5c00080468027 0x40c46640018026 0x3c000887f11a6))) (q (q (w 0x11e00788cc8027 0x4c02381771c75 0x3382000c00110fe 0x15241b8401381a6) (w 0x15342608b26808f 0x12681e86a70b1e 0x67402e80f50015 0x206c2bc893115a2)) (q (w 0xcbc07c83a1074a 0x15247dd88af01a2 0x436d8301015a 0x234c369870d0bb2) (w 0x21fc0de81cd109a 0x2e42a840d1801e 0x1a400582071036 0x103409283a7001a)))))) (q (q (q (q (q (w 0x5ac54a8bdf0a3e 0x165419181230076 0x228406e81a10f3a 0x436d830101a2) (w 0x2334369870d0bb2 0x73442688d3118a 0x1a6007887f037a 0x156405680a11141)) (q (w 0xc0403480e11122 0x1a600785d90002 0xa3c23e8e7b11e5 0xc9402485231036) (w 0x22840d0859503be 0x7340de8047109a 0x21fc0008301006e 0x1a42ef86db0d6e))) (q (q (w 0x934369870d0f92 0x22ec46986f70e96 0x233482c88c48093 0x1b4c39488d3050a) (w 0x1a6007804910fe 0x10409a8abd1221 0x174c4e3904d0c5a 0x1c5c0e083031142)) (q (w 0x1bb480380470ede 0x3f2c44881af0dca 0xddc1bc8327119a 0x3b8439487bb05c2) (w 0x1fd45d985530266 0x21fc00086f70da6 0x177c00786db0d6e 0x234c024828500d2)))) (q (q (q (w 0x2c406f85ff1176 0x3e0ee8c328003 0x336a023c00110d5 0xa740db82251cee) (w 0xe542ed80870016 0xfe483488ae8093 0x21fc02488a10dbe 0x33404387f50fe6)) (q (w 0x11c36d85db15f2 0x19740f988f28093 0x3f7a034c6270c02 0x1f544a4879306aa) (w 0x12b43fa87bb0fee 0x11840c488ba8143 0x271428e8bc1081a 0x1b6c043803b0016))) (q (q (w 0xea401f40ad808e 0x3eec12f826500ce 0xfe3fb87b1115e 0x19c0ae81f703e5) (w 0x1fdc3d88fbb007e 0x231401fc8cd1fee 0x21fc35b80ad11a6 0x19e36d8049008e)) (q (w 0x231470385cf00d1 0x234c27381b9119a 0x1fdc3d886b70076 0x2292034c7f50f76) (w 0x41a403488a9007e 0x21c35b86df07f2 0x11c43f89490f26 0x19c45086db0092))))) (q (q (q (q (w 0xa3c0f38190807f 0x3f2024c79f1036 0x106452c86d30e1a 0x2c27888a10dbe) (w 0x1b6c043803f072a 0xec19c4067808e 0x2b6236840280d3 0x2e66c9898f1099)) (q (w 0x5c40d480bf020d 0x104457a857902de 0x13e1fc8dd1009e 0x145458c868f0da1) (w 0xd0c0758549063e 0x6a45ab40d18fb2 0x27c4250844701a2 0x13c47284611a0e))) (q (q (w 0x22bc40d847d0172 0x117c43f88bb11a6 0x2c05682791cd6 0x21c0348b091572) (w 0x1b6c01f80670bb2 0x64411b404f808e 0x159c4c9801109fe 0x22847dd88af145a)) (q (w 0x25243c986f70f3e 0x1b7c1fc88bb11a6 0x19c2ec8069009e 0x1b6c01f8047010e) (w 0x2c5c19e80ba807f 0x3341998f2b0462 0xfc023808703b6 0x1534090404f8db6)))) (q (q (q (w 0xd0c06080890116 0x3d1c58b805b1262 0x139c79582231d0a 0x33f406680350666) (w 0x11c02781db0bba 0x2952027c6db007e 0x133452c883f1ff6 0x21c01d800b05a2)) (q (w 0x5c44ee882480b7 0x22dc0828109053e 0x11641d58d070d1a 0xb140db845f1cd6) (w 0x1347a38343107e 0x18c107822307fa 0x3cac2738055018e 0xb8c43f80350666))) (q (q (w 0x11c0ed80a300b6 0xd636d804f007e 0x367c00589cd06bd 0x7471b80a712c6) (w 0xfe000803510d6 0x336c4e68483036d 0x2bbc6bf820f1a1e 0x173c36f83f90142)) (q (w 0x29c00e8d9f0066 0x287c66b404d84c2 0x6dc241846d19b6 0xdec02680691612) (w 0x324400d85d912c6 0x29c797801d007e 0xfe000803510d6 0x367c1af833b080d)))))))) (q (q (q (q (q (q (q (w 0x360a026c0a712c6 0x740bf896300a2 0xfc000886b009a 0x2c400d86d7006a) (w 0xfe15288ba806b 0x154c37b87c90491 0xcdc41a404d8456 0x154c2dc9006809f)) (q (w 0x1ca41bb83b880a3 0xa143698bb30aa6 0x16e6f0892280ab 0x22845e082d90a29) (w 0x206c0638255182a 0x3eec457806b145a 0x21c22887f50fe6 0xe4c310801b008e))) (q (q (w 0x19e43f80350bb6 0x292409e8cd10b3d 0x2c16884cd09a2 0x21c01d84190306) (w 0x251c4e9408b8036 0x2f2467940a19782 0x38dc07e800b033a 0xc8c60a80a11142)) (q (w 0x251440d80c713ba 0x22bc03588f51d5e 0x1bdc379874b11a6 0x6c02380871292) (w 0x11c033808b006a 0x5ec10e406790fe 0x21cc438883300ea 0x243a045c03508a2)))) (q (q (q (w 0x60c2bc88bb11c6 0x6c02380870832 0x6c045825c8143 0x28403385df0c42) (w 0x22ec38088ae8117 0x22c0508067008e 0x2457382508117 0x175c5838bc51612)) (q (w 0x21c01a80670116 0x6c36b801b008e 0x2600d86d70bfe 0x3c3c00187dd0d49) (w 0x2d1a001c07500de 0x25c0378fcb038a 0x21fc00583790556 0x2ecc2a9872905ca))) (q (q (w 0xd414280010da6 0x6c04388d30012 0x1a22033c03b008e 0xc11384b30136) (w 0x1fd45d987d305ca 0x21e4645882f10e2 0x2400d86b70002 0xf5c1db408b806a)) (q (w 0x17a481088a709da 0x180410a835317ce 0x1ec40e281af168e 0x3c3c37087650fee) (w 0x20b2050c06f00ea 0x35406488a11506 0xae40958f95145a 0xaaa051c0350036))))) (q (q (q (q (w 0x154c17283790142 0x114400082851766 0x2863698729006a 0x54413581f306b9) (w 0x3e6c4638091021a 0x1ca405180a1117e 0x1fd436989950f76 0x24023801b0d6e)) (q (w 0x19e033808b006a 0x176400d808700d1 0x3eec10c88cc80d3 0xd4000806910fe) (w 0x11e0338009008e 0x6600c817b1065 0x44698fcb00a9 0x11c43f80350bbe))) (q (q (w 0x17465e40018012 0x2004c93108c6 0x1b5c2ff801b0dae 0xb2a000c0b10036) (w 0x401b40358996 0xa1437880e88003 0x1604489403788e2 0x15619e802e808f)) (q (w 0x40ba000c0df0001 0xc7a02ec63d08ce 0x2033c0e703b2 0x600d86d70bfe) (w 0x6e0c986d71169 0x204c034c47320ad 0x2045c8cb1112 0x120400040a1869a)))) (q (q (q (w 0x8bc20c82748147 0x12742ed81990002 0x2b600084510832 0x2c600085db0869) (w 0x19205cc43b0001 0x3a72032c0b1015a 0x196000806507da 0x16a4218837d16b5)) (q (w 0x1a2c46540bb86fe 0x28dc1fc857915de 0x3060008d51016a 0x21ac3ce812317bd) (w 0x3264508aef07f2 0x28b45fc8eff0fad 0x15d42b781230946 0x15e426f85a907f2))) (q (q (w 0x31446d280710b9e 0x1e7c4358891118a 0x3363fb87d50dee 0xdcc1748daf1af5) (w 0x2312068c0011912 0x326369870d0192 0xfe42d485cf1189 0x83c02f84551466)) (q (w 0x233410780c90002 0x3262ff86db00ca 0x206fc2c10001 0xb2400040e1858e) (w 0x3a61c1800081cf 0x207ac2290001 0x8bc00040fd8466 0x4164b580008207)))))) (q (q (q (q (q (w 0x2083c1470001 0x50c0004109828a 0x4461b38000821b 0x208cc3630001) (w 0x4ec0004121827e 0x4a61b58000824b 0x2095c36f0001 0xdcc000412f86da)) (q (w 0x4d6050821e8267 0x209dc2cf0001 0x8b4000413d8442 0x5061698000827f) (w 0x20a1c2cd0001 0xe14000414586c2 0x5461b28000828f 0x20b5c0a11331))) (q (q (w 0xa64000416f93d6 0x60e551800082e3 0x20c4c7190001 0xacc000419d950e) (w 0x6a617380008343 0x20deca370001 0x30c400041c19a2e 0x71e1748000838b)) (q (w 0x20e6c0a10435 0xc1400041e598b6 0x7ae635800083cf 0x20f6c3150001) (w 0x2f4c00041f19b62 0x7e6505800083e7 0x2103cd5b0001 0x398c00042139ca6)))) (q (q (q (w 0x8667248000842b 0x210dcacb0001 0x250c000421d9cae 0x8865d68000843f) (w 0x2111cd510001 0x2f8c000422599ba 0x8b658880008453 0x2117ce750001)) (q (w 0x113400042318696 0x8de67180008467 0x2124c0a10701 0x267400042519b5a) (w 0x95e7c5800084ab 0x212ec3910001 0x1cbc000426b9ffe 0x78e0f1800084df))) (q (q (w 0x214cc94f0001 0xe7c000429f974a 0xaae79480008543 0x2159c3ad0001) (w 0x398400042b587a6 0xaf67e980008573 0x2160cbd50001 0xf5400042c59516)) (q (w 0xb261ee8000858f 0x2165c3df0001 0x3d0400042cd93ae 0xb463518000859f) (w 0x2169c7a10001 0x66400042d988de 0xb6e1fd80008333 0x2170c4010001))))) (q (q (q (q (w 0x15c00042e391ce 0xb9e202800080af 0x2174cc070001 0x1bfc00042ff9fc6) (w 0xc1639980008607 0x218acd770001 0x109c000431f90a6 0xce62168000865f)) (q (w 0x212cc2590001 0x7ec000433b886a 0x20e041800083f7 0x214ac2950001) (w 0x235c000434b8872 0x9c61388000869b 0x21a9c4450001 0x115400043559912))) (q (q (w 0xd66234800086af 0x21adc4770001 0x9f4000435d9d9a 0xd7e21e800084fb) (w 0x21b0c47f0001 0xa0400043639fde 0xd9621180008503 0xb7a046c08d0001)) (q (w 0x18d400042df8142 0xdae1f8800086cf 0x21b6c9e30001 0x57c00043118622) (w 0x57e05082428003 0x1b9a049c0a10125 0x2840c342438142 0xe0508002830f)))) (q (q (q (w 0x234a050c0651199 0x1adc05088bb019a 0x17fc064820f0db6 0x32615781b68143) (w 0x8fe11f824111e5 0x26c04e8d870d11 0x8fc0e6409b81a6 0x51c06440438086)) (q (w 0x73602f8fae813b 0x21ac3ce812306a5 0x7341b7c8a1047f 0x1b6c05086d30e1a) (w 0x233402180cc839b 0x26c00886b71176 0x1f540688123145a 0x2840e688d30fee))) (q (q (w 0x10e2ff80650db6 0x23e1ab8105011d 0x3f940318e05121d 0x10341d383bf0052) (w 0x1b1c08f409b97be 0x1a540d380c710ba 0x48c088810d145a 0x28404d88ba8143)) (q (w 0x80c14b82010a72 0x2c02f833f03a2 0x1b6c0e281b7046e 0x4f402180650bb2) (w 0x4446e3409b827e 0xa5c19f40a195b6 0x128c70b8624819b 0x3743ce81231af6))))))) (q (q (q (q (q (q (w 0x228443586d30e1a 0x26c2ec813f0142 0x2a04dc04300ca 0x34626385a10e22) (w 0x1764369870d06de 0xec04d804300ca 0x2b6c02f8104823f 0x1c3411f405f8076)) (q (w 0x17c0e6c8a10da6 0x10c03285d9023e 0x2a4c20a405f8136 0x32dc26380d10d6a) (w 0xfa41a340d1984e 0x51c0b188db036e 0x27541398bc1074e 0x13d454f800501e2))) (q (q (w 0x131c0958dc7199e 0x4143638cb4823f 0x34429c811f020e 0x168456d8cb7184e) (w 0x26c02180650bb2 0x1e74435404380be 0x26c02181cc80bf 0x248404140438bfe)) (q (w 0xc8c03183168137 0xdd41fc8b490aee 0x2f9c09785a90372 0x42445988ef0e7e) (w 0x26c1ab901906c6 0x83c46984510332 0x44413b411f827e 0x6e444a83c50552)))) (q (q (q (w 0x83c39f8be71fae 0x1ecc45988b1027e 0x408c41441638ff2 0x28418584a3112a) (w 0x4ec5ee81830016 0x23bc4a4878702c6 0x47c80c88b9110a 0x10c46980650bb2)) (q (w 0x26c12c40a1827e 0x7644c0411f8076 0x2bfc0dc82be82c7 0x22cc477873f1c32) (w 0x1ef480c88b91162 0x73646987f90f66 0x22547be830b1ba5 0x1e1c80c88b10016))) (q (q (w 0xb6c56d84a31292 0x66409d8bdd0306 0x1764050811f039a 0xb8a032c0650086) (w 0x149a050c341039e 0x11044cd847d07de 0x15dc6f68dfd1142 0x1d2445d81a504da)) (q (w 0x8cc4e6829d1d1e 0xd5c08481b7067a 0x284469813d0502 0x2a0c1c04300ca) (w 0x21c12c41a58212 0x11d46fe41cd8076 0x76418e830b02ae 0xb6c084800b0502))))) (q (q (q (q (w 0x1940c181cd0266 0x5c416341578086 0xdd41298b490646 0x28410980570256) (w 0x41c0b18362839b 0x1940ab8183039a 0xd5a032c8bb0086 0xd0c167816f00ce)) (q (w 0x367c6c186db0142 0x23ca021c04300ca 0x15e4487406593f2 0x12ec231857308ce) (w 0xa3419f40678792 0x230c553888e82af 0x22846c289bb0a4a 0xdd476288d88307))) (q (q (w 0x4bc43586f70e96 0x14743278a2c839b 0x118c25d84671222 0x7462e383c9074e) (w 0x1c340e8805f1141 0x22ec0218a410da6 0x42c1d88fda80bf 0x19ac33c41d184f2)) (q (w 0x244423388c5119a 0x147424585188403 0x40c1078d710402 0x1e7445042018662) (w 0x55c43581d10402 0x17c369870d0086 0x48c09f81090016 0x37dc30280ba8403)))) (q (q (q (w 0x22cc39f82391082 0x80443088b91162 0x73408687f90f66 0x40c10780430cb2) (w 0x29044c183a68177 0x375c0c14201944a 0x130411c800b0402 0x1a6c1ba84a3099a)) (q (w 0x2b6c09f8043025e 0x8de08185d90176 0x6dc26086ab0d31 0x60a0abc1570402) (w 0x25243c38adb10f6 0x8dc084800b02ae 0xd642ec80bb027e 0x21820abc1030086))) (q (q (w 0x1b4c38681570f3a 0x2b6c45082370246 0x2ee08185d90176 0x1e7c29280c11185) (w 0x6f42bc86f71336 0x752060c8a1016a 0x2284060886101ba 0x6f454f84090ad2)) (q (w 0x2cd405a80e10446 0x4fc107804306ae 0x2ec0a281110552 0x19c1d340b58206) (w 0x232a033cbdf081a 0x415c40580c195de 0x47451f8d8682af 0xea40108ddf0c92)))))) (q (q (q (q (q (w 0x286c33c846304f2 0x1bdc3cf815708ce 0x19c4508103041e 0x6cc30e82f103ca) (w 0x514520865507f2 0x1034081800705ae 0x2ec08880b517be 0x9da033c04306b2)) (q (w 0x230a05ac8b30e7e 0x3fdc462411d9fc2 0x1fdc3ea81578d12 0x2d40338d7b0946) (w 0xaa409f8103041e 0xcfa033c0bb0222 0x41407382a10812 0x2ec088814500ce))) (q (q (w 0x322033c043027e 0x21aa05ac35906aa 0x336c005805f03a2 0x2d409181070212) (w 0xb8202fc0670086 0x4a409983750202 0x2d60b2896280cf 0x11aa05dc0430206)) (q (w 0xebc0ca41658216 0x3740b28c731af6 0x258c019810d073a 0x21ac05d8d9f1b06) (w 0x10c1ac805f04c2 0x17c36a804280bf 0xb9c2ed836080bf 0x2ee08182cb058a)))) (q (q (q (w 0x2c1a581d9062d 0x84c094838d040e 0x41c0848cdb0516 0x40c08982cf0176) (w 0xb04174826a8177 0x31c6d588ba8227 0x22840b782c71baa 0x2c0898f2b05d2)) (q (w 0x26c08f813d0076 0x47e02f80430daa 0x360c4b1837b04ad 0x17c04d81e3023e) (w 0x42c4b188f2823f 0x78c1ba811f04f2 0x47e021805f0136 0x288c0c1cad706ad))) (q (q (w 0xdd41798748832b 0x6545d4800703c6 0xd4c05d813f1af6 0x4ec1168cb2832b) (w 0x123409741bd8daa 0xa2c146821303a3 0x17640de819504f2 0x10c08f85ff0176)) (q (w 0x26c00540bb80be 0x4240c18cda823f 0x1c4a0c1c05f0176 0x42408f81830216) (w 0x17c02180bb020e 0x17e77a8f2a8087 0x2ee0138adf0ed9 0x218a08fc0071e56))))) (q (q (q (q (w 0x4aa0c1ce1912e2 0xea448c419586ea 0x31d41ab41bd86d2 0xea450641d5862a) (w 0x80663a80a283cb 0x4a40828ef51301 0x217c148885a840f 0xa44445422390c6)) (q (w 0x79a116c8bf1152 0x1405d42379452 0x22840638d4b1302 0x1b4c38685c3145a) (w 0x22a205dc9490f26 0x7b211cc8832066 0x3f7c7aa423f8372 0x22844a48a2d0f26))) (q (q (w 0x12b420588a884db 0x17c1d482790c4a 0x148c70e8cd7001a 0x1bdc06e844b0082) (w 0x2dcc826819084e7 0x36c4338dfb0dd6 0x1e740228f5501aa 0x1c34450826d02fa)) (q (w 0x11637b879f0da6 0x36e11b81c703cd 0x14620c8c07702bd 0x233441a8549037a) (w 0x157c82041bd818e 0x173c12f85a91bf6 0x83c37b879f119a 0x114466b83c91f5e)))) (q (q (q (w 0x4b42ed833b0672 0x234c46288af0262 0x21ac06781bc838f 0x1c340e3817d118a) (w 0x33e2ed833b0da6 0x2284022827310d5 0xcec19c8451019e 0x11636d80430bb6)) (q (w 0x31c10084851141 0x33e3698a2d0e1a 0x6f6721834b04a9 0x33a0e3c02703d9) (w 0x10c08183530246 0x18c2748ae8819f 0x303418a81d50016 0x334375804883ab))) (q (q (w 0x4b40988e1d001a 0xce443588d30f3a 0x1b4c38686f71142 0x4f40db81d5115e) (w 0x1262ec81c50672 0x81c087809d0295 0x176402481c506a6 0x10c19c8045019e)) (q (w 0x264c0af40458db6 0x27603880770093 0x14dc18383d90bd5 0x3c7c071857b145a) (w 0x23144488c511b4a 0x25243bb879f115e 0x33e37b87f90f66 0x33a071c1230171))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c3a982d90652 0x234c27d833b0b9a 0x4b60e38518819f 0x11443586b7019d) (w 0xdaa067c6db0086 0x21ac06788a10132 0x38e071817c819f 0x36944c986dd0b69)) (q (w 0x376c628807100ee 0x1bdc3cf88cd1122 0x11406788d3115e 0x11645d81930086) (w 0xb6203bc5db01b5 0x2364369832b0ea6 0x2d402286d510d6 0x98a05ac0450206))) (q (q (w 0xbac12440cf8e7a 0x36bc0f49025122e 0x954119812f036e 0xec4122832b02a6) (w 0x1d4c76283750432 0x2046fb40db8da6 0x359c46688c50b9e 0x36c040c7f90f7a)) (q (w 0x9e4122805f06ae 0x196410783b11d8a 0xd6436987530672 0x4c419583f68263) (w 0x4c646c86d30ea6 0xaa44c087351b75 0xcac1fb81290e96 0x2d4098804482a7)))) (q (q (q (w 0x2282098c86b0086 0xd5c6b383150d16 0x9e41ba805f0532 0xcac1d88ec507ee) (w 0x1bdc3cf86d30ea6 0x2d419c85d911b2 0x1b5443581310086 0x5944b188bb008a)) (q (w 0x4c605a804506b2 0x20408f80db06ad 0xfdc450820f027e 0x3b1413c824507ea) (w 0xd6432c832b0762 0x21ac46c86d30ea6 0x20605a8043008a 0x16944c987cb0125))) (q (q (w 0x233444883ff1e3e 0x1e7c369873d118a 0xec476282450dee 0x236436987530656) (w 0x10c040886b115e 0x20645d80b50262 0x23346ed85cf0091 0x1c43fc87bd118a)) (q (w 0x11436a80808093 0x1b540e488b88103 0x1ddc3c985b702ee 0x1f1c1d789490f4a) (w 0x32440198d7f18e6 0x4c4040826110d6 0x1160218045016a 0xa92040c09b0549))))) (q (q (q (q (w 0x22ec04081e7000a 0x24e02280430bb6 0xbd44ba8dcd08f1 0x390c059831b044a) (w 0x3d7c36d83990016 0xb1410f808d08a2 0x40c04981990276 0x3872046c0450086)) (q (w 0x20445d40938136 0x22c44c4081808a 0x203403488928117 0x112444040699106) (w 0x2b3c2548aae816b 0x264c37586dd0ec2 0xffc78f80710b4a 0x1e7c0458069016a))) (q (q (w 0xa3410940698dee 0xa54002831d023e 0x1f414d800d00d2 0xd4c0ec8254801b) (w 0x2aec107884b1302 0x22b444788cb0522 0x1ef44a487931186 0x258c00640698ff2)) (q (w 0x10c80c80690536 0x36040808d008a 0x22140df82610139 0x22cc45c873f1d26) (w 0x1ef400688b11146 0x10c04680810ff2 0x2c507829e801b 0x114457d831d01da)))) (q (q (q (w 0x66409d81fb0436 0x10c04685d9001a 0x1b5419d400d808a 0x1f62ed88cd00d3) (w 0x24641d4825f04c9 0x6dc19e82e30372 0x1fe050807f04a2 0x19040fb82e50491)) (q (w 0x3b9c0ae88f3032e 0x1f2440d828f08fa 0x173c3fc87b30dee 0xff4099407f80fe) (w 0x94470e8213027e 0x22ba040c0870142 0x176c03488d300fe 0x258a03ec8c500fa))) (q (q (w 0x1f203fc01d0102 0x176c034807f0daa 0x22ec0218045001a 0x28b4091813280fb) (w 0x12202bc0c700ae 0x224423884ab0766 0x234c46288cd115e 0x176c034807d0086)) (q (w 0x173c0c8407f801a 0x3436a807e8103 0x12b41ff87aa80ff 0xcc6bf8c73075e) (w 0x202019c2611922 0x264c3fc87bd00e2 0x228c4598e93110a 0x1f4019807f1162)))))) (q (q (q (q (q (w 0x3402185db00d2 0x230a006c0450002 0x15fc7ea40338182 0xd5c2648d7a8087) (w 0x13042b940458206 0x1be404740698b12 0xec05683530bb2 0xcba03ec00d00d2)) (q (w 0x2ba459085d9042a 0x1a426384f514b6 0x283c34a407f801a 0x21ac06783b08103) (w 0x1b4c0e682a911b2 0x9e407288d88117 0x23e0a28080811b 0x150c1e480fb0a2d))) (q (q (w 0x31c3ce8b031142 0x2764a486f3145a 0x4241ab80a190d6 0x2d60458123001a) (w 0x150c1e48ddd06ad 0x31c58188a119ae 0x48c0068a2d0f3a 0x21ac4a486f3027e)) (q (w 0x2d604580b50206 0x68c5ff81f515d1 0x2c0c2a18f9f0056 0x1e744508a2d018e) (w 0x2524379886b1122 0x43408483570183 0x2d40458123001a 0x36e1118864819f)))) (q (q (q (w 0x8b434083690305 0x22bc44888cd11b2 0x1e4c3d986d30e7a 0x48c51680db1292) (w 0x33c36c87f90f7a 0x341078103016a 0x19b466d40cf8116 0x386443340db8bb6)) (q (w 0x2740dc886310ca 0x1fe43d98faf1302 0x48c00688d90db2 0x27604580cf01b6) (w 0x48c00680c10015 0x43404e8109020e 0x1b64058409d8116 0x33c20f800d0163))) (q (q (w 0x2cc05d40c1813a 0x1bcc2e188a10a2a 0x28b406389490f26 0x2c0c2a1812300ee) (w 0x170c4358a2d1142 0x33c0458123001a 0x1dc4a487930de6 0x2b7203bc09d0182)) (q (w 0x6dc1a4840f0a96 0xa9c42e801f162a 0x28c157827503da 0x40c00680e30402) (w 0x2b419c808b037a 0x54c43540998132 0x26608188d90132 0x123409480a10209))))) (q (q (q (q (w 0x48c0068cdb04f2 0x2d419c80770116 0x26605a8099083e 0x207c581823f1359) (w 0xd2c096886b0a86 0x22c091800d0146 0x25604a886a813b 0x2760458123013a)) (q (w 0x228200fc01f03d9 0x176406880a185aa 0x28e0458077013a 0x67c01082f71965) (w 0x31c581854318ce 0x52c1ab886b145a 0x44409f8123062a 0x28c03b85d9012a))) (q (q (w 0x340458123013a 0x20604081288043 0x9e14c80271301 0xf4435c8f8319b5) (w 0x4640138f5f018a 0x319c6ca808101ce 0x28b4063886b1606 0x840458123001a)) (q (w 0x176418a80990146 0x48c04a8077013a 0x43474e40218116 0x207c50a8128804f) (w 0xc3c75282a90646 0x1b4c39e81ed0372 0x9840bf80dd0206 0x95400f834b10d6)))) (q (q (q (w 0x7e01080b91d3a 0x3a74042806306b9 0x79428440779dfa 0x252406e84ad0f0e) (w 0x1dc4358261115e 0x107c0068021003e 0x7c006802100ee 0x1a4c27b8b2080ef)) (q (w 0x320430380a902da 0x37ac1018297004a 0x51402f81b719ae 0xd34672800b01ce) (w 0xd4c03e813d1d3a 0x7c2ec801d02fe 0x1dc00680210672 0x3394088841e80bf))) (q (q (w 0x17c74e810d024a 0x1764010801d00ee 0x3f5c462405f803e 0x233444888d311b2) (w 0x84130800d0db2 0x7c02f87f90f66 0x23c6f8842480ef 0x163415c8353027e)) (q (w 0x17640bf800d00d2 0x1dc00f805f1d3a 0x3340db405f8042 0xd4c034c13d06ae) (w 0xaa40738b25005a 0x1b4c39e834d19ca 0x21ac130801d00be 0x1dc00f85d90042))))))) (q (q (q (q (q (q (w 0xaa4088818c80bf 0x1b4c39e80dd19ca 0x17c74e810d024a 0x21ac00f85d900ee) (w 0x7e010801d04c2 0x22bc4488e111189 0x17e107812a8043 0x7e00686d7003d)) (q (w 0x3422880b10331 0x41c0054077803e 0xaec042c10900fb 0x22e05c801f001a) (w 0x3a741ba810105a5 0x8dc2ed8255043e 0x7c00682bb0116 0x1de05c80770206))) (q (q (w 0x73c03182f3062d 0xdd4006825706ba 0x26c01d836303c6 0x27341ab408b803e) (w 0x26c01d83630266 0x13c019408f803e 0x23c3a4857707f2 0xdd415581f91692)) (q (w 0x4cc1ab820f03c6 0x66404d803b06c6 0x1dc045801f08a2 0x73c03181f28067) (w 0xcc74e825706ba 0xd8c09983570dae 0x26c006803b03c6 0xd8c18c4033803e)))) (q (q (q (w 0x9e40db8171039e 0x51c5a488f30646 0x78c04d837501d2 0x3872027c01f0136) (w 0x3872045c09b027e 0x4cc15583570586 0xc8c13c817106c6 0x78c1ba8b4911e6)) (q (w 0x7c01980770136 0x74045404f809e 0x1dc019804f06a6 0xaa40ab4033803e) (w 0x1146bd831d0946 0x1fc3fb87d5027e 0xc82027c353003e 0xd8c166874905d2))) (q (q (w 0x35ec09e801f06ae 0x1fe0198077027e 0x1fc0038ba904dd 0x13c2ec801f027e) (w 0x13e1a980770066 0xb1a03fca891691 0xc7407780df005e 0xd5a045c01f03b2)) (q (w 0x4fc09e808b0226 0x7fc0d7408b803e 0x7bc14481b705ba 0x1fc5a488f3039e) (w 0x224409e88d300e2 0x5e4010407186ea 0x864a4878704c2 0x1c62ec81fb00e2))))) (q (q (q (q (w 0xd5c13081d900fd 0xdd40388097095e 0x1e1c44888af025e 0x22c00f89490f26) (w 0x13e03b8033009e 0x84c1b180cd1035 0x4fc448806d009e 0xd4c00f8033027a)) (q (w 0x3436c800d0dae 0xc7473f800a8067 0x460088a2c809f 0x9c51680c70641) (w 0x48c084835703b2 0x1b600f80330222 0xc4c05986bd0335 0xf1402783570646))) (q (q (w 0x44409f801f063a 0x24c00f404f8066 0x122038c13f00ee 0x1c444880210022) (w 0x1b445788d9009e 0x8603b80330246 0x84137810f0015 0x4fc03b85d9003e)) (q (w 0x8600686d90066 0x277c462404f80ce 0x2c02984650752 0x236400f809b11a6) (w 0xc430340678372 0x51c0db800b05de 0x5fc00f815901d2 0x4a40198121024a)))) (q (q (q (w 0x840278185109a 0xcc03389808063 0x50c3fc87b30042 0x2242027c01f0062) (w 0x41c6a582390092 0x44063816306c6 0x1ecc0108123145a 0x13c01981430ff2)) (q (w 0x12600f80770062 0x8e44468ddb1fbd 0x12400e8261004e 0x1f5401882a9009e) (w 0x1fe43fb87930f66 0x1dc01981231292 0x4ec57d80808063 0x1dc2ec801f0062))) (q (q (w 0x1b5c00686d90042 0x374312400d801a 0x15746ff89bb095a 0x7e4a487871142) (w 0x860db81d3013d 0x328c14b802d1e11 0xf8c1ab402d9e56 0xce2ee800d0063)) (q (w 0x35ea024c37500c9 0xdd4016404f899a 0x3a7407481b703a6 0x234c006813d025e) (w 0xca016c133039a 0x38401040338206 0x177409e800d0066 0xcc2010c02d0206)))))) (q (q (q (q (q (w 0xce0fe83cd040a 0x1cf4646867f1649 0x1a401988a10da6 0x39c0a082a105f2) (w 0x4fc0a28021020a 0xd4c01682a9001a 0x40c1e38a0c8043 0x3cac2f78a0c805b)) (q (w 0xed45d440338206 0x177409f800d06ae 0x112445d40658206 0x10dc1ab4067915e) (w 0x17741a781b701c2 0x73409e800d0042 0x8cc0db406d8206 0x42c1dd83e106ae))) (q (q (w 0x1b436c8d8312c6 0x1b6010800d027a 0x1c6450844910c1 0xa82036c06d06a5) (w 0x1de006814507c2 0x173441e83ff0b51 0x1a46598453009e 0x32444b180e908f6)) (q (w 0x4bc0e6817f1d3a 0x83c081813f00ee 0xd4c010806d0db2 0x3468f80948043) (w 0x8409181030bba 0x340848030809f 0xc608180210bba 0x247c45d824b1459)))) (q (q (q (w 0x213428a851d10d6 0xd5c05581250166 0x84091800d076a 0xc4081804f0bba) (w 0x1a42e188a080d3 0x252437987930062 0x40c0108123009e 0xcac0a68ea48063)) (q (w 0x21ac369873d11b2 0x1774006803104c2 0x3f9c45040318206 0x7741da845d04b6) (w 0x48c006810906ae 0xc408185dd0042 0x20dc0218860809f 0x228451680dd08ae))) (q (q (w 0x1fcc8048dfe8087 0x3743838709070e 0x1c442f40698f3a 0x22846c9806910d2) (w 0xb41ab81250db2 0x84091800d08ba 0x13c01881030bba 0x14541278016805b)) (q (w 0x2ac09280b31b26 0x3436c83b506ae 0x40c2ee80210246 0x5e016804f0062) (w 0x1b64016c06711b1 0x13c00b80679142 0xeec1ab40178062 0x360c4b181250216))))) (q (q (q (q (w 0x3401880170db2 0x31c01440178042 0x9e40d44031945a 0xf341058030809f) (w 0x21aa018c1dd0786 0x150c41a86d301ae 0x145428d85f10db6 0xd5c08780ab0166)) (q (w 0x3401081230062 0xc601080a1002e 0x10dc1e186730351 0x4241ab809500d3) (w 0x3401880210246 0x544034829880db 0x3400b80310042 0x6cc12d862e80d3))) (q (q (w 0x3bec2f889750aae 0x2a6428a851b09de 0x43c05980a503d6 0x1a47af814b1c86) (w 0x1b640108151027e 0x1b400680170062 0xc60108123012a 0x3417c82991d39)) (q (w 0x224421088ae80d3 0x83c0928ce50b9a 0x4443fc87bd003a 0x9c0a880690206) (w 0x5c0188e9d0042 0x1b6412d896280d3 0x3a7414c81dd00d2 0x340a880170062)))) (q (q (q (w 0x327c23240178042 0xc6164821d1302 0x336c00582531f6d 0x146a034c00d07ce) (w 0xa1a036c0ab0166 0x5c66d40718ce6 0x95474e4077811a 0x5c010800d07ce)) (q (w 0x1e3461c401780ee 0x1772010c39b0e96 0x5c1a881db03da 0x7e40174077801a) (w 0x2e4a03fc1db0442 0x187c1d184cf004e 0x328c18285f705da 0x10cc0058303005e))) (q (q (w 0xc8c09f83c500fe 0x1dc09d822104e2 0x3400b81db11a6 0x3c8410c800a804f) (w 0x59c0db831f004a 0x4fc2ee8ad30bea 0x9c0ed8103027a 0x5c199800d002e)) (q (w 0x1c41984025801a 0x1fc219800b0606 0x4ec0ce8271027e 0x5c0ed8027004a) (w 0x37b47c04017801a 0x24b423383a70986 0x1b5c2f9803308c6 0x4f41d581b70466)))))))) (q (q (q (q (q (q (w 0x17740068017178a 0x3fc61640258206 0x116c20686d1074e 0x347958bdf0bde) (w 0x38409782fd03f2 0x4f41d581b706ae 0x9e0068017178a 0x228428e8dd70ab9)) (q (w 0xbc01986d0805f 0x941d483c7004e 0x38409782fd03f2 0x17741d581b706ae) (w 0x4f400680170206 0x1bac82688ba804b 0x141451680150082 0x25243c387510c4a))) (q (q (w 0x3430b83a70856 0x2f1c3684015802e 0x128c26188a1002a 0x25c09f8d7b008a) (w 0x4bc17e81f90dae 0xeac0db835701c2 0x4f400680170bba 0x3e200ac103004a)) (q (w 0x247c666851d024e 0x3332013c8bb121e 0x10c017c90f024e 0x546c988bb004e) (w 0x1b5c119884d004a 0xeac0db835701c2 0x3400b81030bba 0x3840e84015827a)))) (q (q (q (w 0x4f41d581b706ae 0x177400b801504f2 0x234a00ac00d0206 0x1bdc45d87c91f2e) (w 0x364312402584f2 0x22841d4886b01ba 0x11741da85f900ca 0x1774006800703ba)) (q (w 0x8cc6c140078206 0x17741d581b70dae 0x5c09e800d0206 0x1e0038357002a) (w 0x4241ab83b50129 0x1c09181030bba 0x17ec0124015801a 0x77422e83bb0bea))) (q (q (w 0x9a012c1030bba 0x21346c98043187a 0x54012835704aa 0x1c36b81110246) (w 0x45a00ac017001a 0x3fa401580bd0e56 0x360c6cf896304aa 0x1c36b801502fe)) (q (w 0x4f42ee83ab036e 0x1e00b800d0206 0x26f4078401586a6 0x22ba012cc3d0f22) (w 0x9e446787952012 0x228416986d71b26 0xc41ba8069187a 0x48c003800d002e))))) (q (q (q (q (w 0x9e00a808504aa 0x9c2ee80250129 0x54091800d010a 0x327c03688f8804b) (w 0x48c51680c703da 0x1fcc2438f54804f 0x48c3fa8a2d004e 0x9e36b8d930676)) (q (w 0x25243c98d931871 0x95401381230dae 0x5c00a8025010a 0x9e12880c8804b) (w 0x9400a825517a1 0x3400b800707ce 0x5614b8f2a800f 0x74c003804906b5))) (q (q (w 0x96006813d036e 0xf2c015c0cd0e25 0x4f40db8345004a 0x961a9800d002e) (w 0x1b1c08d885d1459 0x2940f581a71ad6 0xd5c14c89b50166 0x1b5c00783c7002a)) (q (w 0x18640e981510246 0x5c1a280070222 0xa5c106400f801a 0x1b1c28a83cf0e26) (w 0x2ac05981eb1ad6 0xd14088815106ae 0x3c00681d3002e 0x6dc007802b000e)))) (q (q (q (w 0xa62007c025027a 0x21740254015828e 0x2cc436386c9175e 0x119c4f885f11bde) (w 0x14c53d82ff08ca 0x8c40058981020e 0x540d384d9054e 0xf9c01380c90362)) (q (w 0x3400380170dae 0x5600780250246 0x32466d82930e25 0x1b5c2ff8015001e) (w 0x233c3ca400f802e 0x3cac13c88af0ac2 0x283406185f107f2 0xdd41aa84a306be))) (q (q (w 0x13346c984c50542 0x6cc1b286d70452 0x5c003800f038a 0x213c0c04015801a) (w 0x9645081a707e6 0x5445d802f0561 0x2bc4508d93004a 0x1b5c0058035099a)) (q (w 0xd5409f81f90452 0x213415082fb06ea 0x5c00781b306ca 0x2243674015800e) (w 0x3cac4f980630052 0xa82012c1dd0796 0xd5400a804f091a 0x5c00781c50366)))))) (q (q (q (w 0x11940104015800e 0x260413c83750be2 0x14c54e818905fe 0x1b5c1688357010a) (w 0x48c07381c5001a 0x1f42010c2290166 0x31c233866713c2 0xe9c5c48061089e)) (q (w 0xe42fd86170d96 0x5c46983c3097a 0xeec13c80050852 0xc8c1fa4027801a) (w 0x133c3a386d310d6 0x1b3c1e040299142 0xa41e180270d96 0x194c07380e9021a))) (q (q (w 0x940598123036a 0x8a41af80150042 0x1c0068017001e 0x52c2638094804b) (w 0x2cc0108005004a 0x3c11480150246 0x34003835f002e 0x367c07489aa800b)) (w 0x39c35480051d3a 0x5c00386d7001e 0x2c0170daa 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1499250),(1,916111901088962361707576287250),(2,1490990),(4,1040448076047851659),(6,1884206),(8,2147696647),(9,50179594204055519082160519977472548870),(11,2031662),(12,284757040223115861970487869450),(13,136905304703009),(14,1761313),(15,74961665939354409436602438),(17,338959623495970136505510162163166673575983),(22,9150593986730954252320),(27,4169423581151966388256),(29,14698537099),(30,8080218893171848118294),(31,1117019166458962054),(35,240188477950899200426019979293),(38,5030631847935060661167373980917792),(40,747771098652333547634081218592),(42,1121498024323104814),(43,1121496923938938912),(45,74962256293718163254272198),(46,1657454969026912303),(47,12617728043),(49,14161666199),(51,9150670547931263557664),(57,74962256289203565623631904),(60,9150666024533581226016),(62,120406926311558),(65,117661637206151),(67,136903090692231),(72,8855491124144945102947),(83,1008920128266493985),(91,8634116677870652891271),(101,1040445326933696657),(108,119854485659731),(116,12685058205),(121,127008023109785),(122,15772000427),(123,12618090910408166268998),(126,15771984011),(132,14698111123),(134,14698127515),(138,299616249887921613549110247446),(142,9150639029324633497699),(144,10537361547),(148,12617924778),(149,12617859226),(151,12617924762),(153,11946770586),(154,1342130966025822218),(155,8523413695980551921847),(156,2878016373708214689802),(163,12684992669),(164,69823546725036846612226080),(167,123709286916303),(170,136354475982937),(173,8855473096556791849002),(176,8855473083357954695207),(181,86322065752154),(183,101167351931027),(185,132506587021408),(186,68009751716821545016410145),(195,130870426294833415283015702),(202,11409768509),(204,12281856078),(208,128657021624367),(210,120406926246022),(213,111234457600773039487164461),(214,544997683828957216),(215,222104838832168),(221,8523409193480704680050),(224,1080993118353178778),(229,932353981027123232),(237,127005875298350),(239,8523328060508898517024),(240,8523413684433464639535),(248,120960977617053),(251,1612345298024603689),(260,5030631862747944149651495550648375),(268,12617703571),(275,50029926727699),(277,9150666024530091565088),(279,103366375325843),(282,527426233476203905599208038538),(285,284758549830665695489943715862),(286,9150593980686123450457),(289,4206132396423546994706),(291,34760565381062160053256230),(292,274748167525040156),(294,1441214006856851488),(298,10537361542),(299,12684951709),(300,986388935117717638),(302,1035946124077326383),(304,704545),(309,118209849516179),(318,11437674927875386957857),(321,16174415905),(337,13577312588992681992237),(345,1053940179675463727),(346,8634040113378720899119),(348,120960977551517),(350,129207784521867),(367,4206249492763375951904),(369,136901547188390),(372,101716369662106),(392,131957167767691),(406,34396228847257104832622603901237198876),(430,123709756686493),(433,100617327558790),(435,8670816491989286207622),(438,1058445979601313907),(440,127008090284239),(472,66524144861216),(501,1058466323519627468),(523,74962256181103973447884832),(525,8523413693780991590447),(535,70729835063185730029289519),(545,527426234951974958342899630214),(549,554663031952743786334015193110),(553,132504976212001),(613,118211661160562),(620,136904701567183),(634,990912328974418034),(641,1540279456911474758),(644,1540278906820018198),(681,62126165450784),(691,1558295504352788506),(712,121510733349021),(716,74962256262121486197055520),(724,58830449360938),(726,11437526324480443850790),(734,10552596076484711604256),(749,15436898419),(750,15705333875),(753,8301967166263631487121),(767,1835041),(770,13208413748962376736809),(771,10201727009),(775,891425031574052344718489354278),(777,2029376059480614297610),(786,47834259308566),(793,127007485247511),(795,311),(817,7464223873909382567510261274902572),(823,118211393142934),(837,12987052816778924843040),(850,112443752355270242096021554),(855,136355885252723),(856,136355884990579),(873,432),(882,213308745809960),(887,3449143),(889,3514655),(891,413),(897,1687599),(901,1117015865104793657),(902,3547423),(912,3186987),(915,3481903),(916,3547439),(926,3547447),(935,14943150779229098213398),(937,3547457),(942,3252597),(943,222656742391880),(947,3318087),(962,1058472920455176375),(963,3514711),(968,69823509831548701609443443),(969,3514715),(974,1288077325875019802),(977,1085485721588998279),(985,3481959),(1002,3449203),(1019,420),(1020,424),(1039,136351656902713),(1103,8892299034010014236811),(1164,517972787932479526),(1168,118211393020039),(1169,9150666051479267770566),(1170,13208332681418425950255),(1172,127008023109782),(1175,544997684231667760),(1182,11142297321521979711530),(1184,1657386792259289135),(1186,1441214006924009504),(1188,428),(1192,13960339527),(1198,1040450275608043655),(1200,1040440377856114857),(1201,15033565217),(1206,123708951281809),(1207,972895731106128019),(1208,1396182408629731366),(1209,11806461172968749006865),(1212,109962371203209),(1214,8043748803866770071667),(1222,3514721),(1273,127007553347719),(1281,8486484158686758821927),(1284,66527433523256),(1291,1117021357562339383),(1294,136349642858551),(1300,129207784136843),(1302,2147696662),(1341,114363102093451),(1355,1058466322915647686),(1378,1040449725517127830),(1386,130306356666570),(1404,1080993118353580239),(1407,13208413754460270772294),(1409,10200997911),(1417,129206576603275),(1427,73752592536779443454320793),(1481,3758489632),(1482,118207768879242),(1489,544997681010171936),(1497,62126433886240),(1502,1540294300318351379),(1503,1085496717980852429),(1504,136903762043084),(1506,1121523315976560841),(1525,1044962122311327951),(1531,13893156939),(1534,986399382491603098),(1545,9187460451637516640371),(1553,132505044304017),(1559,1040455772629557383),(1562,1044962121035997319),(1582,972895730905047175),(1598,213308745850927),(1599,222657211752454),(1600,123709890822301),(1637,114363102445643),(1648,6125438744705404038538038238920710),(1679,74962256293718162583183475),(1681,8486511180284925698087),(1692,1540279456911474743),(1714,1035945575932190859),(1716,101717107900569),(1727,123159932780577),(1729,15033663521),(1743,15033630753),(1775,1116992773346951200),(1796,129207314800794),(1804,108203325485551235583762470),(1809,136354877808745),(1814,108203104088588605979025455),(1858,114363102224523),(1867,8486186851289478258711),(1870,1277985),(1872,9150620988537844391975),(1874,1396163716999208998),(1879,1441214007192444960),(1888,126454038577185),(1890,1441218405239021600),(1892,1117024661197946937),(1902,8043748803868984664179),(1904,15200626076826045120544),(1919,213858702778378),(1924,4026990640),(1927,27179474962),(1928,16106528815),(1931,1080977165501472815),(1956,8707921672962383143112),(1964,12027736552154121953286),(1965,131955220676655),(1966,6125540257300004097690147737665578),(1990,1117005969499996217),(1991,16643465271),(2005,1035927976699158551),(2036,136901614207129),(2051,1360149213027319846),(2059,8671005662968670707846),(2063,119856431841313),(2096,131951059927073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563650 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x140ed805505c5 0x702002c00d002e 0x388c71640078bb6 0x3643588c5119a) (w 0x3a84195804d10c5 0x1fe439390070aa6 0x5847648ea4801f 0x5fc0b48d82802b)) (q (w 0x176c57c815a802f 0x3c03c4021800a 0x3eac0bb8114801f 0x401c49e8ea11406) (w 0x9843fc8727050a 0x21ac00a800510d6 0x1fdc377800f04c2 0x83c00286210042))) (q (q (w 0x1ecc00688d2801f 0x3e00780050ff2 0x3c00281950455 0x54003800c8043) (w 0x1bbc010826110d6 0x3c3fc87f70f66 0x24f44624007800a 0x17c3fc8727050a)) (q (w 0x364358bb306ea 0xc22007c7210269 0x234a00ac2ad064a 0x4ca006c005001a) (w 0x1b5c6914021841e 0xaa40104025800a 0x64c012830f200e 0x1c9c435826101ba)))) (q (q (q (w 0x143fb86ef0ff2 0x1e003800d0036 0xc340378eff18f9 0x236419583b1002a) (w 0x360e187f70dde 0x6e43588c5000a 0x85c10886130475 0x173c48c8605048e)) (q (w 0x16b43fc87b3119a 0x863fb86ef0386 0xea403d8c23111d 0x47403589251032) (w 0x863fc87b30042 0x9623184931035 0x1c00dc6d50035 0x118c1d4801e804f))) (q (q (w 0x114c24986d91c12 0x1400e828300f6 0x7e00380270daa 0x183a014c19302e5) (w 0x285c2e7832b03ee 0x3c3c3db86d50cb2 0x70c186830f056e 0x1ecc130886b01ba)) (q (w 0x143fb86ef0ff2 0x9c003801f0052 0x3e00786e4800f 0x8ea00fc3db0271) (w 0x85c300807b0272 0x1fe43d98e2d07b6 0x3a013c1c31232 0x401c120802700de))))) (q (q (q (q (w 0x1d2c5d98945064e 0x70c3fc87270dee 0x119c66585a8801f 0x2bfc49782690752) (w 0x9e3fc87b31c32 0x14f42078ad51e91 0x2c05985151782 0x28a457c8c1312fa)) (q (w 0x228451680c7001a 0x48c4a486f30f3a 0x934670400d800a 0x3d6c00a8eaf050a) (w 0x34c46281c3001a 0x48c2ed8a2d0022 0x1c9c37b874b000e 0x6c3fb86ef0ff2))) (q (q (w 0x3382006c86b000a 0x461268325060e 0x244492801f0bcd 0x6e0e187f90f66) (w 0x3446286d50041 0x54007401f800a 0x23140e1801f0036 0x48c03d8a2d00de)) (q (w 0x343fb86ef000e 0x2eca006c86b000a 0x222c78b89450022 0x31c06988a11252) (w 0x1ec03a8a2d0f3a 0x1ca438686f70e96 0x136468f400f8da6 0x1edc0d581ae8023)))) (q (q (q (w 0x18ca00dcc7f002b 0x1b4c3868a2d0f3a 0x86133830c803f 0x34e2014c3a912d9) (w 0x3c3c2588bbd1eb2 0x1e1c3e480150ece 0x252437b8327064a 0x2e8c03a85531766)) (q (w 0xbe39e80208057 0xc650e86d31bbe 0x922019c7030009 0x3abc2a981ab064a) (w 0x1b4c3a98ba3049a 0x1d3c3db86f70f92 0x5ec70488af024e 0x1bcc2ef801f0246))) (q (q (w 0xd600288d31292 0x44450802b11a5 0x177c00280350bba 0x3cc018401188a2) (w 0x34019800509b2 0x3400880328057 0x228406c85088023 0x94704802b0752)) (q (w 0x7c3c3812302f6 0x3401980111292 0x22ea00fc00500d6 0x106c012c15503be) (w 0x1b6400285dd0daa 0x34019801f0022 0x75c171400d90d6 0x173435240118682)))))) (q (q (q (q (q (w 0xaa41b1875d0622 0x90409a81290e46 0xb8c0dc9007041e 0xc8c172837500de) (w 0x1adc46985531766 0x1ca43fb87d50c42 0x7e00286d50da6 0x6645a80191151)) (q (w 0x340198087003d 0x22bc06a8226803f 0x2c311803b0006 0x83c108822f0cc6) (w 0xdd417181b9200e 0x154c5d9832305ca 0x234c4668f111142 0x1f2404386b70602))) (q (q (w 0x1ca43fb87d50dee 0x177c00284d90da6 0x34019801f0daa 0x4ac3378d648057) (w 0x2c10783a900ae 0x6e404b90071232 0xb941ba82e30006 0x154c5d985cf0646)) (q (w 0xc0446988cd118a 0x1ca43fb87d50d6e 0x1b5400280870da6 0x7c00680330056) (w 0x1a2c1bf80468007 0xcb419a81ad1dc2 0x263437b88ad1146 0xc6a00fc2e51292)))) (q (q (q (w 0xae00583630432 0x3f4589805d0c71 0xc8c1ba802b083a 0x1f2400285531766) (w 0x1e1404188d30dee 0xaca015c033001a 0xc6002803b06c6 0xa8a01ac03b034a)) (q (w 0x83c7428f5d08ce 0x112a01cc2e5050a 0x5bc18d823d018e 0x1062ef800b06c6) (w 0xa145d9801f0aa5 0xea40aa80f6803f 0x206c00483a31246 0x7c68f89490f0e))) (q (q (w 0x642a983230082 0x1ac450806f08a2 0x347c2ef8c2f006a 0x10ba00cc0050bba) (w 0x5bc117831912f2 0x7e002800b06c6 0x7c01c8a7b0255 0xc8c1ba881b0922)) (q (w 0x1f2418085531766 0x6402d83bd0dee 0x1ca42ef8c2f00d6 0x234c00285dd0da6) (w 0xc00680330056 0x7e20e82bc8033 0xae002825d0015 0x83c005821900a1))))) (q (q (q (q (w 0x145d983750252 0x1b4c39488d306c6 0x3b7201cc5db003e 0x176c01c808315f2) (w 0x23342e780268073 0x1414288c511b2 0xc00c88d30072 0x22ea00cc00d0066)) (q (w 0x14741e386d90396 0x424174402786e2 0x3d4005831b0642 0xec2de825906c6) (w 0x1bcc01388a1005a 0x2a5a013c6d91292 0x30d40418edd0ce2 0x1e42013c0270796))) (q (q (w 0xcdc135883501d6 0xdc428e8a090646 0x4dc5f585fb11b2 0x19a016c0270bba) (w 0x30bc0168035806a 0xc00680270bba 0x3b72013c0330032 0x7c0158c5d07d6)) (q (w 0x20c80b401f8bb6 0x176c5df801f00ce 0x340198003004e 0x2484005401f8032) (w 0xfa015c25d0076 0x140158edd0db2 0xcc00180270032 0x20c01a4027801a)))) (q (q (q (w 0x3400c801f004e 0x3c22001c0030066 0x22b4142832b04fa 0x1cf413080051152) (w 0x32c5fe400d8da6 0x18c11a4019821a 0x16441d381f10986 0x360c4b1803b02fe)) (q (w 0x2f1436d401f9b3e 0x106420685dd003e 0x360c4b180330032 0x29c01840198006) (w 0x642ed800715f2 0xcc0018d83021a 0x7e74e80028033 0xe8c00583cb1245))) (q (q (w 0x10642ee82b50342 0x1b5c1ae858d0572 0xc00e8005003e 0x6600c80330076) (w 0x43400380830061 0x642ed8af9003e 0x1e0198003003a 0x3a43688619036d)) (q (w 0x1a74154812f1fd2 0x662e686830d12 0x6401186cd0be5 0x1fdc3ea817f06da) (w 0x98425686250752 0x1e4c5fb85668033 0x2dc0f040239292 0x8c09180190bba))))))) (q (q (q (q (q (q (w 0x34e4312851d0752 0x258c019886b01ba 0x35fc2568d9f1b06 0x98400289490f0e) (w 0x5a00cc0070006 0x2402c8121017e 0xd0c0b782570016 0xcc00c80a70022)) (q (w 0xc6cf8d8312c6 0xea40bb80228013 0x2600486da8023 0x124400689f302d5) (w 0x44312400da03e 0x21ac06e800d095a 0xcc36b800704c2 0x36004801f0006))) (q (q (w 0x51c0058d6902dd 0x62c1b38b13104e 0x20c80f816b0922 0x110c5934011803a) (w 0x1474248814f0c0e 0x140c0ba8c81018e 0x5fc1d483bd0c4a 0x12b44a487870066)) (q (w 0x258200bc00304c2 0x17340db86890552 0x17e40eb81b68033 0x3a435880170032) (w 0x20c36b8367028e 0x12b43fb87d5003a 0x2400f800d0022 0xc1308033000e)))) (q (q (q (w 0x34041801f04aa 0x46001801d0066 0x1ac427b80e902d9 0xef400b8c810d5e) (w 0xc01986d702fe 0x1774457805b04aa 0x7c36b80070022 0x7401980830012)) (q (w 0xa004c00d0006 0xa40ba400d8bfe 0x5d2008c2610922 0x388c4a0401792a2) (w 0x6423380168033 0x1b5c457801120c2 0x1bdc3e48033001a 0xc13080050012))) (q (q (w 0x1b640064003800e 0xdc38540038006 0x1cc2ef84170aa6 0x60018000800f) (w 0x154a004c1870da5 0x6ec27a400d8652 0x136401940118006 0xc19482de802f)) (q (w 0x6644358835000a 0x5c450800308a2 0x2441540198066 0x21ac0018005001a) (w 0x34c1938ce0801b 0x1d443582e51d2e 0x1b4c2a98bb30e52 0xcc2288199001a))))) (q (q (q (q (w 0x234c00282850006 0x2e4a006c6d50032 0x21ac00286d3005e 0x11440cc800d103e) (w 0x21aa006c0030066 0x11440cc800d1606 0x3202006c0030066 0x8242e58463077a)) (q (w 0x3a74130817f0db2 0x207c303849110d6 0x11440cc8d9f0dae 0x6600680030066) (w 0x3b040e186371d49 0x21ac13080050032 0x346cf86d7103e 0xc01984510332))) (q (q (w 0xc0048004801b 0x147c3af80148013 0xc943e48ee10a46 0x2ecc37b81df064e) (w 0x562ef82850aa6 0x660e1824312e1 0xc00684cb12dd 0x234c00a8890803b)) (q (w 0x1adc00b88a100f6 0x5e36a88bb000a 0x23140e180130011 0xc9c192872700ea) (w 0xa142a98bb30ff2 0x5c004c8d3000a 0x1a009c86b0daa 0xc00288d30292)))) (q (q (q (w 0x3b2400a8416800f 0x37416f803d00f6 0xc00280071142 0x3a003c0050b32) (w 0x22b419280750036 0x177c5d18553049a 0x1bdc3e4874b0456 0x1c007c00511a6)) (q (w 0xec2003c86b0026 0x1ec4478f8d0042 0x206a00ac7f70dde 0x1bdc3a588d912e6) (w 0x2b14265800b0f46 0xf1c29f889f172a 0x34002803306e2 0x1e00380030026))) (q (q (w 0x228406e80250029 0x21ac0098005000e 0xc00c8004800f 0x8406988c50dde) (w 0xec4762827b04fe 0x1bdc3a588d90656 0x1c00287f70dde 0x17fc000886b0026)) (q (w 0x42005c6d7000f 0x150c4ae801d00fa 0x3e3c16f4011801a 0x228443580050006) (w 0xe00580070022 0xc00386d9001d 0x22001c86b0016 0x21ac00380030db2)))))) (q (w 0x3a742f180328007 0x1c006800302fe 0x4001818f1036 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h32 h55 h59 h61 h62 h79 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),Z1867,Z2654⟩,⟨⟨(R u7 Z363 7),Z4103,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1189,Z2034,Z2932⟩,⟨Z590,Z1341,Z2179,Z3437⟩,⟨(R u15 Z778 15),(R Z1525 u62 62),Z2342,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R Z1899 u97 97),Z2700⟩,⟨⟨(R u1 Z424 1),(R (R Z4123 u62 62) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1230 u96 96),Z2063,Z2969⟩,⟨Z617,(R (R Z1393 u95 95) u123 123),Z2226,Z3517⟩,⟨Z818,(R u98 Z1735 98),(R u63 Z2385 63),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3952,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1081 18),(R u98 Z1938 98),Z2757⟩,⟨⟨Z501,Z4155,Z501,Z501⟩,Z1262,Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨Z653,Z1429,Z2254,Z3589⟩,⟨Z934,Z1780,(R u128 Z2473 128),Z3813⟩⟩,⟨⟨⟨Z288,Z4041,Z288,Z288⟩,Z1129,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2880 u55 55) u64 64)⟩,⟨Z536,(R u18 Z1293 18),(R u34 Z2131 34),Z3319⟩,⟨Z707,Z1478,(R Z2297 u61 61),Z3641⟩,⟨(R Z964 u81 81),(R u34 Z1813 34),Z2597,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3906,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R Z1875 u33 33),Z2665⟩,⟨⟨Z398,Z4109,Z398,Z398⟩,(R u32 Z1197 32),Z2042,(R (R Z2938 u59 59) u61 61)⟩,⟨Z598,(R (R Z1363 u31 31) u59 59),(R Z2196 u59 59),Z3463⟩,⟨(R u15 Z782 15),(R (R Z1549 u96 96) u126 126),Z2356,Z3724⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3931,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1058,(R Z1904 u97 97),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2070,Z2995⟩,⟨Z628,(R u32 Z1400 32),Z2231,Z3543⟩,⟨(R (R Z828 u79 79) u96 96),Z1746,(R u63 Z2394 63),Z3765⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3958,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R u98 Z1948 98),Z2782⟩,⟨⟨(R u15 Z513 15),Z4159,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1268,Z2103,(R u128 Z3110 128)⟩,⟨(R Z665 u79 79),(R Z1442 u96 96),Z2259,Z3613⟩,⟨(R Z938 u17 17),Z1790,(R u128 Z2481 128),Z3826⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4048,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R u7 Z1141 7),Z2013,Z2897⟩,⟨Z547,(R u18 Z1305 18),(R u98 Z2151 98),Z3325⟩,⟨Z718,(R Z1494 u95 95),Z2307,Z3651⟩,⟨Z970,(R u98 Z1829 98),(R (R Z2619 u55 55) u59 59),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1027,Z1882,Z2678⟩,⟨⟨(R Z402 u71 71),(R (R Z4113 u62 62) u126 126),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1205,Z2046,Z2958⟩,⟨Z606,Z1370,Z2211,Z3489⟩,⟨(R u15 Z786 15),(R u32 Z1618 32),Z2364,Z3737⟩⟩,⟨⟨⟨Z175,Z3937,Z175,Z175⟩,Z1065,(R u34 Z1911 34),Z2745⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1245,Z2080,(R (R Z3013 u114 114) u126 126)⟩,⟨(R u15 Z633 15),(R u32 Z1407 32),Z2240,Z3560⟩,⟨(R u82 Z906 82),Z1764,(R u63 (R u15 Z2402 15) 63),Z3787⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4022,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z1958,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u15 Z519 15),Z4163,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1277,(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨(R Z670 u79 79),Z1453,Z2269,Z3618⟩,⟨Z949,(R Z1795 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3832⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4055,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,(R (R Z1177 u95 95) u119 119),Z2019,(R u128 Z2902 128)⟩,⟨(R Z559 u79 79),(R u82 Z1322 82),(R u98 Z2158 98),Z3335⟩,⟨Z722,(R Z1498 u125 125),(R Z2324 u111 111),Z3670⟩,⟨(R u18 Z982 18),(R u98 Z1839 98),Z2636,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,Z1892,Z2682⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2053,(R Z2963 u125 125)⟩,⟨Z613,(R (R Z1389 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨(R u32 Z796 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2378 u126 126),Z3745⟩⟩,⟨⟨⟨Z187,Z3945,Z187,Z187⟩,(R Z1072 u81 81),(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,Z1254,(R Z2089 u33 33),Z3085⟩,⟨Z643,Z1418,Z2249,Z3575⟩,⟨Z917,(R Z1769 u33 33),(R Z2456 u64 64),Z3800⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,(R u82 Z1119 82),(R Z1979 u55 55),Z2859⟩,⟨⟨(R u15 Z529 15),(R (R Z4167 u62 62) u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1286 u81 81),(R u34 Z2119 34),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z703,(R (R Z1469 u31 31) u61 61),Z2276,Z3633⟩,⟨Z960,(R u34 Z1801 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3845⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4061,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1182,Z2028,(R Z2908 u119 119)⟩,⟨(R Z564 u79 79),(R u82 Z1329 82),Z2166,Z3382⟩,⟨(R u15 (R u7 Z729 7) 15),(R u32 Z1502 32),Z2329,Z3691⟩,⟨(R u82 Z997 82),Z1852,(R (R Z2646 u119 119) u123 123),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3900,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1008 82),Z1868,Z2655⟩,⟨⟨Z379,Z4104,Z379,Z379⟩,(R u32 Z1190 32),Z2039,(R (R Z2933 u59 59) u61 61)⟩,⟨Z593,Z1343,(R Z2191 u59 59),Z3445⟩,⟨(R u15 Z779 15),Z1532,Z2344,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R Z1900 u97 97),Z2707⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1232 u96 96),Z2064,(R (R Z2990 u50 50) u62 62)⟩,⟨Z618,Z1394,Z2228,Z3521⟩,⟨Z821,(R u98 Z1736 98),(R u63 Z2388 63),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3955,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1083 18),(R u98 Z1942 98),Z2769⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1264,Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨Z654,Z1430,Z2256,Z3591⟩,⟨Z935,Z1781,(R u128 Z2475 128),Z3816⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1130,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2881 u55 55) u64 64)⟩,⟨Z541,(R u18 Z1297 18),(R u34 Z2134 34),Z3321⟩,⟨Z713,Z1479,(R Z2299 u61 61),Z3642⟩,⟨(R Z966 u81 81),(R u98 Z1826 98),Z2610,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3907,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1012 82),(R Z1877 u33 33),(R Z2670 u50 50)⟩,⟨⟨Z399,Z4110,Z399,Z399⟩,(R u32 Z1199 32),Z2043,Z2946⟩,⟨Z599,(R (R Z1364 u31 31) u59 59),Z2198,Z3465⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z1550 u96 96) u126 126),Z2357,Z3726⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1059,Z1905,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,Z2074,Z3001⟩,⟨(R u15 Z630 15),(R u32 Z1401 32),Z2233,Z3546⟩,⟨(R u18 Z890 18),Z1751,(R u63 Z2396 63),Z3771⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3959,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R u98 Z1949 98),Z2783⟩,⟨⟨Z516,Z4160,Z516,Z516⟩,Z1271,Z2106,(R u128 Z3114 128)⟩,⟨(R Z666 u79 79),(R Z1446 u96 96),Z2262,Z3614⟩,⟨(R Z940 u17 17),Z1791,(R Z2483 u111 111),Z3829⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z4049 u62 62) u126 126),(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R (R Z1151 u31 31) u55 55),Z2014,(R u128 Z2899 128)⟩,⟨Z548,(R u18 Z1306 18),(R u98 Z2152 98),Z3327⟩,⟨Z719,(R (R Z1495 u95 95) u125 125),Z2311,Z3661⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),(R (R Z2620 u55 55) u59 59),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1886,Z2679⟩,⟨⟨(R Z403 u71 71),Z4114,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1211,Z2047,(R (R Z2959 u123 123) u125 125)⟩,⟨Z607,Z1375,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨(R u32 (R u15 Z787 15) 32),(R u32 Z1620 32),Z2368,Z3739⟩⟩,⟨⟨⟨Z176,Z3938,Z176,Z176⟩,Z1069,(R u34 Z1912 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,Z2083,(R (R Z3016 u114 114) u126 126)⟩,⟨(R u15 Z634 15),(R u32 Z1411 32),Z2241,Z3561⟩,⟨(R u82 Z907 82),Z1765,Z2435,Z3789⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R u7 Z1962 7),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u15 Z524 15),(R (R Z4164 u62 62) u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1280,(R Z2115 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z671,Z1455,Z2270,Z3619⟩,⟨Z950,(R Z1796 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3835⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4056,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2020,(R u128 Z2903 128)⟩,⟨(R Z560 u79 79),(R u82 Z1323 82),(R u98 Z2160 98),Z3337⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3680⟩,⟨(R u18 Z983 18),(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3917 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1044 u17 17),Z1893,(R Z2696 u114 114)⟩,⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2055,(R (R Z2964 u123 123) u125 125)⟩,⟨Z614,(R (R Z1390 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨(R u32 Z797 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2379 u126 126),Z3749⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3949,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1074 u81 81),(R u98 Z1932 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z488,(R (R Z4140 u62 62) u126 126),Z488,Z488⟩,(R Z1256 u17 17),Z2091,Z3087⟩,⟨Z650,Z1423,Z2250,Z3578⟩,⟨Z922,Z1777,(R Z2458 u64 64),Z3803⟩⟩,⟨⟨⟨Z276,Z4038,Z276,Z276⟩,(R u82 Z1120 82),Z1985,Z2871⟩,⟨(R u15 Z530 15),(R Z1287 u81 81),(R u34 Z2122 34),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨Z704,(R (R Z1470 u31 31) u61 61),Z2281,Z3635⟩,⟨Z961,(R u34 Z1802 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3847⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4062,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,(R u32 Z1184 32),Z2029,Z2912⟩,⟨Z565,(R u82 Z1331 82),Z2170,Z3385⟩,⟨(R u15 (R u7 Z735 7) 15),(R u32 Z1503 32),Z2330,Z3696⟩,⟨(R u82 Z998 82),Z1854,Z2647,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3901,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1872,Z2656⟩,⟨⟨Z392,Z4105,Z392,Z392⟩,(R u32 Z1191 32),Z2040,(R (R Z2934 u59 59) u61 61)⟩,⟨Z595,Z1344,(R Z2193 u59 59),Z3460⟩,⟨(R u32 (R u15 Z780 15) 32),Z1534,(R Z2354 u62 62),Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R Z1901 u97 97),Z2719⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1233 u96 96),Z2065,(R (R Z2991 u50 50) u62 62)⟩,⟨(R u15 Z621 15),(R u32 Z1395 32),Z2229,Z3524⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1739 98),(R u63 Z2390 63),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3956,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R Z510 u66 66),(R (R Z4157 u62 62) u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1265,Z2100,(R (R Z3096 u59 59) u64 64)⟩,⟨Z663,Z1436,Z2257,Z3596⟩,⟨Z936,Z1782,(R u128 Z2477 128),Z3817⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u7 Z1132 7),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2883 u55 55) u64 64)⟩,⟨Z542,(R u18 Z1299 18),(R u98 Z2145 98),Z3323⟩,⟨Z715,Z1481,(R Z2300 u61 61),Z3644⟩,⟨(R Z967 u81 81),(R u98 Z1827 98),(R (R Z2615 u55 55) u59 59),Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z1021,Z1880,(R Z2671 u50 50)⟩,⟨⟨(R Z400 u71 71),Z4111,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u32 Z1200 32),Z2044,Z2947⟩,⟨Z600,(R (R Z1366 u31 31) u59 59),Z2200,Z3467⟩,⟨(R u15 Z784 15),(R (R Z1552 u96 96) u126 126),Z2359,Z3733⟩⟩,⟨⟨⟨Z173,Z3935,Z173,Z173⟩,Z1063,(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,Z2076,Z3007⟩,⟨(R u15 Z631 15),Z1403,Z2235,Z3553⟩,⟨(R u18 Z891 18),Z1754,(R u63 (R u15 Z2398 15) 63),Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3960 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),(R u98 Z1950 98),Z2789⟩,⟨⟨(R u15 Z517 15),(R (R Z4161 u62 62) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,Z1273,Z2109,(R u128 Z3115 128)⟩,⟨(R Z667 u79 79),Z1447,Z2265,Z3616⟩,⟨(R Z941 u17 17),Z1792,Z2488,Z3830⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4053,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1156,Z2016,(R u128 Z2900 128)⟩,⟨Z554,(R u82 Z1316 82),(R u98 Z2154 98),Z3328⟩,⟨Z720,(R (R Z1496 u95 95) u125 125),Z2320,Z3665⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),Z2623,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1038,Z1887,Z2680⟩,⟨⟨(R Z404 u71 71),Z4115,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1212,Z2051,(R (R Z2960 u123 123) u125 125)⟩,⟨Z611,Z1381,(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨(R u32 Z791 32),(R u32 Z1623 32),Z2370,Z3741⟩⟩,⟨⟨⟨Z184,(R (R Z3939 u62 62) u126 126),Z184,Z184⟩,(R Z1070 u81 81),(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4137,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R Z2086 u33 33),(R (R Z3017 u114 114) u126 126)⟩,⟨Z637,(R u32 Z1412 32),Z2242,Z3572⟩,⟨(R u82 Z910 82),Z1766,Z2446,Z3794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R u7 Z1965 7),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u15 Z525 15),Z4165,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1282 u81 81),(R Z2116 u97 97),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z681,Z1464,Z2273,Z3620⟩,⟨Z951,Z1799,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3837⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4059,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2021,Z2904⟩,⟨(R Z561 u79 79),(R u82 Z1325 82),(R u98 Z2161 98),Z3339⟩,⟨(R u15 Z725 15),Z1500,(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨(R u18 Z984 18),(R u98 Z1841 98),(R (R Z2642 u119 119) u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1046 u17 17),Z1894,(R Z2697 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,Z2057,Z2965⟩,⟨Z615,(R Z1391 u123 123),Z2223,Z3500⟩,⟨Z814,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2380 u126 126),Z3756⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3950,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u98 Z1936 98),Z2753⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R Z1259 u17 17),Z2093,Z3091⟩,⟨Z651,Z1424,Z2252,Z3579⟩,⟨Z924,Z1778,(R Z2459 u64 64),Z3806⟩⟩,⟨⟨⟨Z277,Z4039,Z277,Z277⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),Z2872⟩,⟨(R u15 Z531 15),Z1288,(R u34 Z2125 34),Z3317⟩,⟨Z705,(R (R Z1471 u31 31) u61 61),Z2283,Z3637⟩,⟨Z962,(R u34 Z1810 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4063,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1186,Z2031,Z2920⟩,⟨Z575,(R u82 Z1332 82),Z2172,Z3397⟩,⟨(R (R u15 Z747 15) u31 31),(R u32 Z1512 32),Z2331,Z3697⟩,⟨(R u82 Z999 82),Z1855,Z2652,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R Z1874 u33 33),Z2664⟩,⟨⟨Z395,Z4108,Z395,Z395⟩,(R u32 Z1196 32),Z2041,(R (R Z2935 u59 59) u61 61)⟩,⟨Z597,Z1349,(R Z2195 u59 59),Z3462⟩,⟨(R u15 Z781 15),(R (R Z1548 u96 96) u126 126),(R Z2355 u62 62),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R Z1903 u97 97),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1234 u96 96),Z2067,Z2994⟩,⟨(R u15 Z622 15),(R u32 Z1399 32),Z2230,Z3540⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u15 Z2392 15) 63),Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3957,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R u98 Z1944 98),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1267,Z2102,(R u128 Z3109 128)⟩,⟨Z664,Z1440,Z2258,Z3602⟩,⟨Z937,Z1789,(R u128 Z2478 128),Z3823⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4046,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R u7 Z1135 7),Z2011,(R (R Z2884 u55 55) u64 64)⟩,⟨Z546,(R u18 Z1303 18),(R u98 Z2148 98),Z3324⟩,⟨Z716,Z1490,(R Z2302 u61 61),Z3649⟩,⟨(R Z969 u81 81),(R u98 Z1828 98),(R (R Z2616 u55 55) u59 59),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,Z1881,(R Z2673 u50 50)⟩,⟨⟨(R Z401 u71 71),Z4112,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u32 Z1202 32),Z2045,Z2948⟩,⟨Z605,(R (R Z1367 u31 31) u59 59),Z2205,Z3488⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1617 32),Z2362,Z3735⟩⟩,⟨⟨⟨Z174,Z3936,Z174,Z174⟩,Z1064,(R u34 Z1910 34),Z2736⟩,⟨⟨(R u65 Z447 65),(R (R Z4132 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1242,Z2077,(R (R Z3012 u114 114) u126 126)⟩,⟨(R u15 Z632 15),(R u32 Z1406 32),Z2236,Z3559⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1763,(R u63 (R u15 Z2401 15) 63),Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4017,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),Z1955,Z2795⟩,⟨⟨(R u15 Z518 15),Z4162,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1274,(R Z2112 u97 97),(R u128 Z3116 128)⟩,⟨(R Z668 u79 79),Z1452,Z2267,Z3617⟩,⟨Z948,(R Z1794 u97 97),Z2499,Z3831⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4054,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,(R (R Z1176 u71 71) u95 95),Z2017,Z2901⟩,⟨Z558,(R u82 Z1319 82),(R u98 Z2157 98),Z3333⟩,⟨Z721,(R (R Z1497 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3668⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),Z2630,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,Z1888,Z2681⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1214,Z2052,(R (R Z2961 u123 123) u125 125)⟩,⟨Z612,(R Z1388 u95 95),(R Z2220 u123 123),Z3495⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2376 u126 126),Z3742⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,(R Z1071 u81 81),(R u34 Z1917 34),(R Z2749 u119 119)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,Z1251,(R Z2088 u33 33),Z3071⟩,⟨Z638,(R u32 Z1413 32),Z2247,Z3574⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1768 u33 33),Z2453,Z3799⟩⟩,⟨⟨⟨(R Z244 u71 71),(R (R Z4033 u62 62) u126 126),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1115 82),(R u7 Z1971 7),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z528,(R (R Z4166 u62 62) u126 126),Z528,Z528⟩,(R Z1285 u81 81),Z2117,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z700,(R Z1468 u31 31),Z2275,Z3632⟩,⟨Z952,(R u34 Z1800 34),Z2525,Z3842⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4060,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2025,(R u128 Z2905 128)⟩,⟨(R Z563 u79 79),(R u82 Z1328 82),(R u98 Z2163 98),Z3341⟩,⟨(R u15 (R u7 Z726 7) 15),(R u32 Z1501 32),(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨(R u18 Z985 18),Z1850,(R (R Z2645 u119 119) u123 123),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u17 17),Z1898,(R Z2699 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2060,Z2968⟩,⟨Z616,(R (R Z1392 u95 95) u123 123),Z2224,Z3505⟩,⟨Z816,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2381 u126 126),Z3758⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2756⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,(R Z1260 u17 17),Z2094,(R (R Z3092 u59 59) u64 64)⟩,⟨Z652,Z1428,Z2253,Z3582⟩,⟨Z926,Z1779,(R Z2460 u64 64),Z3810⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,Z1126,(R (R Z2006 u71 71) u111 111),Z2878⟩,⟨Z532,(R u18 Z1290 18),(R u34 Z2128 34),Z3318⟩,⟨Z706,(R (R Z1473 u31 31) u61 61),Z2285,Z3639⟩,⟨Z963,(R u34 Z1811 34),Z2594,Z3849⟩⟩,⟨⟨⟨Z353,(R (R Z4064 u62 62) u126 126),Z353,Z353⟩,(R u32 Z1187 32),Z2033,Z2922⟩,⟨Z588,Z1337,Z2174,Z3424⟩,⟨Z777,(R u32 Z1514 32),Z2333,Z3706⟩,⟨(R u82 Z1000 82),Z1866,Z2653,Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
