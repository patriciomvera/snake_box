import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2036929 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115288719541) (lf 3326235) (lf 9518817198302440800262)) (node (lf 12013723795) (lf 1504246261309063238) (lf 3277173) (lf 12013723795)) (node (lf 1482921) (lf 1585320401323098144) (lf 827422) (lf 1482921)) (node (lf 1450033) (lf 134706483716275) (lf 136352327729216) (lf 1450033))) (node (node (lf 11208351879) (lf 35738221912093) (lf 3309875) (lf 11208351879)) (node (lf 84628054252200188107210772) (lf 12470512450370236071954) (lf 105562780467216) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 1612345298024710182) (lf 786467) (lf 127005875364007)) (node (lf 132503030849681) (lf 9298276040563618513076) (lf 868430) (lf 132503030849681))) (node (node (lf 11476885643) (lf 1745097) (lf 3293509) (lf 11476885643)) (node (lf 1288047087694594070) (lf 16443482325) (lf 12214255640) (lf 1288047087694594070)) (node (lf 12416589993) (lf 136904835915945) (lf 11677728814) (lf 12416589993)) (node (lf 8929043885775664726162) (lf 1024107) (lf 868448) (lf 8929043885775664726162))) (node (node (lf 44531361898505) (lf 14027399367) (lf 3375457) (lf 44531361898505)) (node (lf 53330676293661) (lf 14832787611) (lf 10469621788) (lf 53330676293661)) (node (lf 11879686285) (lf 62129454063665) (lf 126456051843126) (lf 11879686285)) (node (lf 101717107957927) (lf 3285391) (lf 133056342933606) (lf 101717107957927)))) (node (node (node (lf 1335435) (lf 136901614297257) (lf 3490079) (lf 1335435)) (node (lf 14161436819) (lf 1712209) (lf 3424633) (lf 14161436819)) (node (lf 1876149) (lf 126459139874978) (lf 16107044894) (lf 1876149)) (node (lf 62125695688721) (lf 134156727763122) (lf 786499) (lf 62125695688721))) (node (node (lf 13356032135) (lf 1441187618913386528) (lf 3506487) (lf 13356032135)) (node (lf 17044376608779) (lf 5973385299) (lf 9664462864) (lf 17044376608779)) (node (lf 8486285992611741450374) (lf 1044962122311188646) (lf 16107462768) (lf 8486285992611741450374)) (node (lf 106114751733905) (lf 2039929) (lf 16912449614) (lf 106114751733905))) (node (node (lf 918828892453707914) (lf 125358554317000) (lf 3440975) (lf 918828892453707914)) (node (lf 18144022470681) (lf 1540278906820018198) (lf 704536) (lf 18144022470681)) (node (lf 1400875) (lf 8855486620552901755048) (lf 11677810734) (lf 1400875)) (node (lf 7852171315) (lf 8389566525) (lf 16912449632) (lf 7852171315))) (node (node (lf 6493974569610265067656) (lf 15638077641) (lf 3514795) (lf 6493974569610265067656)) (node (lf 106113677893777) (lf 53332555767837) (lf 133051376877596) (lf 106113677893777)) (node (lf 26941189316623) (lf 1657386792259289136) (lf 136351656640566) (lf 26941189316623)) (node (lf 101167352135846) (lf 3449251) (lf 16241279082) (lf 101167352135846)))) (node (node (node (lf 4764803079) (lf 1116994424628740264) (lf 3260709) (lf 4764803079)) (node (lf 1237015) (lf 53331750412305) (lf 3219847) (lf 1237015)) (node (lf 56628540203047) (lf 1876195) (lf 11677319203) (lf 56628540203047)) (node (lf 106114751783085) (lf 112434676543674628493180980) (lf 16241279043) (lf 106114751783085))) (node (node (lf 1812045835) (lf 12953452704) (lf 3440961) (lf 1812045835)) (node (lf 1269899) (lf 7852466261) (lf 131951059927056) (lf 1269899)) (node (lf 3825541159) (lf 66528037642343) (lf 16644333688) (lf 3825541159)) (node (lf 8855234388183685070992) (lf 1693419987324829752) (lf 868438) (lf 8855234388183685070992))) (node (node (lf 43433863553039) (lf 47834057990151) (lf 3342675) (lf 43433863553039)) (node (lf 18144022437905) (lf 66526963769431) (lf 868376) (lf 18144022437905)) (node (lf 783720904639398026) (lf 68727060930667) (lf 138550143057966) (lf 783720904639398026)) (node (lf 12416622771) (lf 16980541676) (lf 16108003440) (lf 12416622771))) (node (node (lf 1812111379) (lf 1679437) (lf 3506535) (lf 1812111379)) (node (lf 417827) (lf 12839492372788570325020) (lf 1335326) (lf 417827)) (node (lf 1360112928808026126) (lf 132506990739632) (lf 12885606464) (lf 1360112928808026126)) (node (lf 1515577) (lf 3211529) (lf 136355548954736) (lf 1515577)))) (node (node (node (lf 2617434119) (lf 1458330) (lf 3309863) (lf 2617434119)) (node (lf 47832447000599) (lf 132505178579089) (lf 9663922192) (lf 47832447000599)) (node (lf 127005338443943) (lf 1892455) (lf 12886237248) (lf 127005338443943)) (node (lf 97318524493969) (lf 139104664576213) (lf 786510) (lf 97318524493969))) (node (node (lf 5033517067) (lf 680003) (lf 3547567) (lf 5033517067)) (node (lf 33537051025421) (lf 14564368595) (lf 10469212184) (lf 33537051025421)) (node (lf 7046897705) (lf 136905372803303) (lf 105564793733166) (lf 7046897705)) (node (lf 16308936883) (lf 136905574121656) (lf 16912449622) (lf 16308936883))) (node (node (lf 43433863667727) (lf 1646665) (lf 3490135) (lf 43433863667727)) (node (lf 53328528793617) (lf 66526963769369) (lf 16912449560) (lf 53328528793617)) (node (lf 4094042157) (lf 139104127393965) (lf 12214517814) (lf 4094042157)) (node (lf 1396146674501828646) (lf 3162371) (lf 16912449637) (lf 1396146674501828646))) (node (node (lf 3422773267) (lf 15906513101) (lf 3482023) (lf 3422773267)) (node (lf 1859747) (lf 14832738461) (lf 548894) (lf 1859747)) (node (lf 96768768688294) (lf 1990771) (lf 126456722931776) (lf 96768768688294)) (node (lf 66524816023607) (lf 3375385) (lf 138555109113976) (lf 66524816023607))))) (node (node (node (node (lf 1138823) (lf 136901614297269) (lf 3359007) (lf 1138823)) (node (lf 14161207443) (lf 1504246261309063182) (lf 3309941) (lf 14161207443)) (node (lf 1876137) (lf 1585320401323032608) (lf 1875998) (lf 1876137)) (node (lf 35737416622125) (lf 134706483585203) (lf 138551351017536) (lf 35737416622125))) (node (node (lf 13355835527) (lf 68723839311901) (lf 3359031) (lf 13355835527)) (node (lf 84628054252200188107210760) (lf 16309199059) (lf 9664225296) (lf 84628054252200188107210760)) (node (lf 127005338427527) (lf 128108608643239) (lf 1335392) (lf 127005338427527)) (node (lf 106114751766673) (lf 9150688575524852891828) (lf 16107044942) (lf 106114751766673))) (node (node (lf 13624500363) (lf 1876169) (lf 3342661) (lf 13624500363)) (node (lf 1288047087694594062) (lf 1540279456911474758) (lf 12885426200) (lf 1288047087694594062)) (node (lf 15637815465) (lf 136905372803273) (lf 11677769774) (lf 15637815465)) (node (lf 1482805) (lf 942187) (lf 16107044960) (lf 1482805))) (node (node (lf 44533509398537) (lf 14564270279) (lf 3440993) (lf 44533509398537)) (node (lf 53328528744465) (lf 1728667) (lf 10469687324) (lf 53328528744465)) (node (lf 15906250925) (lf 1657386792527921232) (lf 12214681654) (lf 15906250925)) (node (lf 101717107957911) (lf 3293443) (lf 136354877866086) (lf 101717107957911)))) (node (node (node (lf 1335443) (lf 136902151184565) (lf 3522847) (lf 1335443)) (node (lf 29139004497941) (lf 53331750412365) (lf 3449251) (lf 29139004497941)) (node (lf 1026919682631073954) (lf 133056209641634) (lf 16241279006) (lf 1026919682631073954)) (node (lf 62126769446957) (lf 133605831098546) (lf 15435874371) (lf 62126769446957))) (node (node (lf 40133852274697) (lf 1441187618644951072) (lf 3522871) (lf 40133852274697)) (node (lf 1270030489893355530) (lf 6241820755) (lf 15369109520) (lf 1270030489893355530)) (node (lf 8486322021408760414342) (lf 127558852591782) (lf 16241279011) (lf 8486322021408760414342)) (node (lf 132504104607913) (lf 1693419988130267224) (lf 786518) (lf 132504104607913))) (node (node (lf 1171471) (lf 1630279) (lf 3457359) (lf 1171471)) (node (lf 18144022470673) (lf 1777753) (lf 786456) (lf 18144022470673)) (node (lf 11745468587) (lf 9150666052578913616040) (lf 131953073193006) (lf 11745468587)) (node (lf 4094107701) (lf 68726792364093) (lf 15436914790) (lf 4094107701))) (node (node (lf 7674638256168252850312) (lf 15638143177) (lf 3539297) (lf 7674638256168252850312)) (node (lf 10805805200) (lf 68725987057741) (lf 136349911810076) (lf 10805805200)) (node (lf 1360113478899417126) (lf 132507057856721) (lf 138550679928886) (lf 1360113478899417126)) (node (lf 101167352135830) (lf 3482023) (lf 16643981418) (lf 101167352135830)))) (node (node (node (lf 1543626759) (lf 1116998273120764072) (lf 3309861) (lf 1543626759)) (node (lf 17044108140563) (lf 62127843434513) (lf 3383707) (lf 17044108140563)) (node (lf 88859811084653856798556166) (lf 1908965) (lf 11678277678) (lf 88859811084653856798556166)) (node (lf 97318524526737) (lf 139104933028083) (lf 16643981379) (lf 97318524526737))) (node (node (lf 1812062219) (lf 106115221553312) (lf 3473729) (lf 1812062219)) (node (lf 1286173) (lf 7852499029) (lf 133050571571216) (lf 1286173)) (node (lf 2751782921) (lf 66527500755017) (lf 16912449571) (lf 2751782921)) (node (lf 1466419) (lf 136905641238745) (lf 16107044950) (lf 1466419))) (node (node (lf 43432789794827) (lf 98531217785703672605851654) (lf 3359063) (lf 43432789794827)) (node (lf 35736342749209) (lf 53332287348761) (lf 16107044888) (lf 35736342749209)) (node (lf 1417261) (lf 139104396091597) (lf 105565330604086) (lf 1417261)) (node (lf 16443154611) (lf 16980541660) (lf 16241279077) (lf 16443154611))) (node (node (lf 5570207763) (lf 5167996941) (lf 3211625) (lf 5570207763)) (node (lf 1368227) (lf 16980353237) (lf 11677319198) (lf 1368227)) (node (lf 97318524510375) (lf 132506990543024) (lf 12885688384) (lf 97318524510375)) (node (lf 35737953558581) (lf 3293453) (lf 138554572243056) (lf 35737953558581)))) (node (node (node (lf 4765048839) (lf 1392794) (lf 3457327) (lf 4765048839)) (node (lf 47830836371463) (lf 132505178546321) (lf 10939924496) (lf 47830836371463)) (node (lf 100616656707719) (lf 57731273252903) (lf 639011) (lf 100616656707719)) (node (lf 132503030849705) (lf 139104664576181) (lf 827470) (lf 132503030849705))) (node (node (lf 9597722763) (lf 811075) (lf 3178821) (lf 9597722763)) (node (lf 121506840682651) (lf 16443416787) (lf 245784) (lf 121506840682651)) (node (lf 11879653543) (lf 132506789404873) (lf 11677491246) (lf 11879653543)) (node (lf 12282388627) (lf 136905573990584) (lf 827488) (lf 12282388627))) (node (node (lf 96216999387275) (lf 4899528713) (lf 3539287) (lf 96216999387275)) (node (lf 53330676293663) (lf 14564360392) (lf 10469228572) (lf 53330676293663)) (node (lf 11879686315) (lf 1080994217999302828) (lf 12214599734) (lf 11879686315)) (node (lf 1396146674501828630) (lf 3187075) (lf 16913309820) (lf 1396146674501828630))) (node (node (lf 5570256915) (lf 15906611405) (lf 3506545) (lf 5570256915)) (node (lf 10773348927599370633250) (lf 16980353181) (lf 639006) (lf 10773348927599370633250)) (node (lf 96768768688270) (lf 7852679219) (lf 12885770304) (lf 96768768688270)) (node (lf 66524279136297) (lf 3424537) (lf 66524279136297) (lf 66524279136297))))) (node (node (node (node (lf 1335431) (lf 106115288719529) (lf 3440927) (lf 1335431)) (node (lf 12013756563) (lf 1504246261309030414) (lf 3252619) (lf 12013756563)) (node (lf 1482925) (lf 1585320401054597152) (lf 15435874334) (lf 1482925)) (node (lf 35737416622097) (lf 134156727894226) (lf 639043) (lf 35737416622097))) (node (node (lf 11208417415) (lf 1581121) (lf 3424567) (lf 11208417415)) (node (lf 1269787) (lf 16309182611) (lf 9664315408) (lf 1269787)) (node (lf 127005875298439) (lf 127558852821190) (lf 868387) (lf 127005875298439)) (node (lf 132504104607917) (lf 9298262528114529304756) (lf 16241279054) (lf 132504104607917))) (node (node (lf 9887797121271134789642) (lf 1745101) (lf 3162439) (lf 9887797121271134789642)) (node (lf 1288047087694561294) (lf 1540279456911474710) (lf 548888) (lf 1288047087694561294)) (node (lf 15637881001) (lf 136905372803241) (lf 15369355310) (lf 15637881001)) (node (lf 4094074931) (lf 2072701) (lf 16241279072) (lf 4094074931))) (node (node (lf 82209907429036952849072140) (lf 15638012103) (lf 3473761) (lf 82209907429036952849072140)) (node (lf 53330676293657) (lf 120960373571738) (lf 10469769244) (lf 53330676293657)) (node (lf 1062946280693907596) (lf 1657386792527921200) (lf 131953610063926) (lf 1062946280693907596)) (node (lf 101717107859607) (lf 3326211) (lf 138553901154406) (lf 101717107859607)))) (node (node (node (lf 89070240874630) (lf 136902151184553) (lf 3178789) (lf 89070240874630)) (node (lf 10182981059645553156114) (lf 53331750412361) (lf 3539321) (lf 10182981059645553156114)) (node (lf 1368103) (lf 860261) (lf 16643981342) (lf 1368103)) (node (lf 62126769446953) (lf 2007157) (lf 868419) (lf 62126769446953))) (node (node (lf 9740205152083120300038) (lf 12953518256) (lf 3350935) (lf 9740205152083120300038)) (node (lf 1286299) (lf 7852433491) (lf 126453501706256) (lf 1286299)) (node (lf 1384489) (lf 127008761233574) (lf 16241680498) (lf 1384489)) (node (lf 132503030800529) (lf 1693419988130267192) (lf 1876054) (lf 132503030800529))) (node (node (lf 25840603766799) (lf 47834058006599) (lf 3490127) (lf 25840603766799)) (node (lf 35736342749213) (lf 66526426882133) (lf 1875992) (lf 35736342749213)) (node (lf 11611234443) (lf 7181459531) (lf 133052584837166) (lf 11611234443)) (node (lf 7852236853) (lf 139104664527069) (lf 868453) (lf 7852236853))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 3424615) (lf 7674638256168252833928)) (node (lf 12886220956) (lf 53332555702301) (lf 138548935098396) (lf 12886220956)) (node (lf 1360113478899417102) (lf 132507057856689) (lf 12885450816) (lf 1360113478899417102)) (node (lf 101167352037526) (lf 3514795) (lf 16912449642) (lf 101167352037526)))) (node (node (node (lf 2617368583) (lf 12013887643) (lf 3326245) (lf 2617368583)) (node (lf 30238650343447) (lf 62128917192781) (lf 9663873040) (lf 30238650343447)) (node (lf 100617059377319) (lf 1941733) (lf 12215148598) (lf 100617059377319)) (node (lf 132503030849709) (lf 136905641320661) (lf 16912449603) (lf 132503030849709))) (node (node (lf 5033287691) (lf 581699) (lf 3506497) (lf 5033287691)) (node (lf 33537051025429) (lf 6241820693) (lf 136349106503696) (lf 33537051025429)) (node (lf 3288670217) (lf 66528037642313) (lf 16912769148) (lf 3288670217)) (node (lf 11289920812058490978322) (lf 136905641238713) (lf 16241279062) (lf 11289920812058490978322))) (node (node (lf 25840603750407) (lf 127007083520135) (lf 3424599) (lf 25840603750407)) (node (lf 53328528793625) (lf 66526426882121) (lf 16241279000) (lf 53328528793625)) (node (lf 4094009387) (lf 139104396091565) (lf 12214362166) (lf 4094009387)) (node (lf 16443187381) (lf 16980476124) (lf 16242221170) (lf 16443187381))) (node (node (lf 1812127763) (lf 15906480331) (lf 3285391) (lf 1812127763)) (node (lf 1400995) (lf 14832803997) (lf 12214255646) (lf 1400995)) (node (lf 97318524510351) (lf 132506722107568) (lf 12885729344) (lf 97318524510351)) (node (lf 66524279136309) (lf 3522833) (lf 136355683172466) (lf 66524279136309)))) (node (node (node (lf 10134560903) (lf 11946770586) (lf 3522863) (lf 10134560903)) (node (lf 47832447049751) (lf 114912656949392) (lf 95667175669776) (lf 47832447049751)) (node (lf 127005875314855) (lf 1612345848116297798) (lf 1335374) (lf 127005875314855)) (node (lf 106114751783057) (lf 139104933028053) (lf 1876046) (lf 106114751783057))) (node (node (lf 10403045515) (lf 11953940565911115726914) (lf 3195205) (lf 10403045515)) (node (lf 990878240020267148) (lf 14832836821) (lf 1335320) (lf 990878240020267148)) (node (lf 12416524455) (lf 132506789404841) (lf 11677581358) (lf 12416524455)) (node (lf 16308953267) (lf 136904768684216) (lf 1876064) (lf 16308953267))) (node (node (lf 96216999387271) (lf 5436416009) (lf 3244381) (lf 96216999387271)) (node (lf 53328528777241) (lf 1810643) (lf 95667980976156) (lf 53328528777241)) (node (lf 11611234445) (lf 1135037413527748780) (lf 12214640694) (lf 11611234445)) (node (lf 1396146674501730326) (lf 3195139) (lf 15435907174) (lf 1396146674501730326))) (node (node (lf 5570453523) (lf 15906480269) (lf 3539313) (lf 5570453523)) (node (lf 1384611) (lf 139103053652125) (lf 704542) (lf 1384611)) (node (lf 96768768655502) (lf 64329148424243) (lf 131954281152576) (lf 96768768655502)) (node (lf 66524279136281) (lf 3490073) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1204363) (lf 136902151184567) (lf 3473695) (lf 1204363)) (node (lf 14161240211) (lf 1504245711217672206) (lf 3375481) (lf 14161240211)) (node (lf 1876141) (lf 1859683) (lf 868382) (lf 1876141)) (node (lf 62126769446959) (lf 134156727894194) (lf 704579) (lf 62126769446959))) (node (node (lf 13355901063) (lf 1441187618913452064) (lf 3473719) (lf 13355901063)) (node (lf 17044376608787) (lf 1744981) (lf 9664380944) (lf 17044376608787)) (node (lf 6715398561535624495238) (lf 127558852821158) (lf 1335402) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 9298276040562678857908) (lf 16643981390) (lf 132503030833297))) (node (node (lf 112711552966797) (lf 1876181) (lf 3359055) (lf 112711552966797)) (node (lf 1318945) (lf 1540279456911376406) (lf 639000) (lf 1318945)) (node (lf 15637749897) (lf 132506789159081) (lf 126455514972206) (lf 15637749897)) (node (lf 3557187605) (lf 8389566557) (lf 16643981408) (lf 3557187605))) (node (node (lf 82209907429036952849072136) (lf 14564335817) (lf 3490145) (lf 82209907429036952849072136)) (node (lf 53330676293649) (lf 1810525) (lf 10469851164) (lf 53330676293649)) (node (lf 1433647) (lf 1657386792527724592) (lf 133053121708086) (lf 1433647)) (node (lf 100617327796375) (lf 3350935) (lf 16107044970) (lf 100617327796375)))) (node (node (node (lf 1105927) (lf 864792845495992488) (lf 3195173) (lf 1105927)) (node (lf 116560313360530) (lf 62128917192783) (lf 3187075) (lf 116560313360530)) (node (lf 30239724216359) (lf 958565) (lf 16912449566) (lf 30239724216359)) (node (lf 62126769446929) (lf 68727597867123) (lf 16107044931) (lf 62126769446929))) (node (node (lf 110512261177481) (lf 12953518240) (lf 3375425) (lf 110512261177481)) (node (lf 1269907) (lf 5704933397) (lf 9664544784) (lf 1269907)) (node (lf 3288670247) (lf 1908841) (lf 16643981347) (lf 3288670247)) (node (lf 132504104607889) (lf 1693419988130136120) (lf 15435874390) (lf 132504104607889))) (node (node (lf 43432789811215) (lf 56630687948871) (lf 3162451) (lf 43432789811215)) (node (lf 53328528793629) (lf 53332287348809) (lf 15435874328) (lf 53328528793629)) (node (lf 11745452171) (lf 1941613) (lf 136351119769646) (lf 11745452171)) (node (lf 7852171285) (lf 139104597410012) (lf 1876074) (lf 7852171285))) (node (node (lf 1204243) (lf 13691871370) (lf 3457383) (lf 1204243)) (node (lf 319523) (lf 68725987057693) (lf 286750) (lf 319523)) (node (lf 1360113478899384334) (lf 132506990739664) (lf 12885540928) (lf 1360113478899384334)) (node (lf 100617260679318) (lf 3547567) (lf 133057014022256) (lf 100617260679318)))) (node (node (node (lf 4764852231) (lf 1458346) (lf 3211559) (lf 4764852231)) (node (lf 47830836387863) (lf 62128917192721) (lf 85771570872336) (lf 47830836387863)) (node (lf 96218610196615) (lf 2007269) (lf 12885426211) (lf 96218610196615)) (node (lf 106114751783081) (lf 136905641320629) (lf 704590) (lf 106114751783081))) (node (node (lf 2885902347) (lf 614467) (lf 3522881) (lf 2885902347)) (node (lf 51129237069845) (lf 7852433429) (lf 138548129792016) (lf 51129237069845)) (node (lf 7046832169) (lf 108807456308923179341512744) (lf 100067235512366) (lf 7046832169)) (node (lf 12282405043) (lf 136905574121688) (lf 16643981398) (lf 12282405043))) (node (node (lf 43432789794823) (lf 13423403142) (lf 3473751) (lf 43432789794823)) (node (lf 35736342749201) (lf 66526426882073) (lf 16643981336) (lf 35736342749201)) (node (lf 3020251149) (lf 132507057627309) (lf 12214452278) (lf 3020251149)) (node (lf 1499191) (lf 139104597410012) (lf 16644874360) (lf 1499191))) (node (node (lf 5570224147) (lf 14832771277) (lf 3457393) (lf 5570224147)) (node (lf 1466531) (lf 16980353229) (lf 12885426206) (lf 1466531)) (node (lf 96218744414351) (lf 1085497268139327664) (lf 15369502784) (lf 96218744414351)) (node (lf 35737953558553) (lf 3178773) (lf 138554706460786) (lf 35737953558553)))) (node (node (node (lf 10134610055) (lf 35738221977629) (lf 3277107) (lf 10134610055)) (node (lf 10134634630) (lf 1728595) (lf 100065222246416) (lf 10134634630)) (node (lf 100617059360903) (lf 1612345848116297766) (lf 1335382) (lf 100617059360903)) (node (lf 132504104607919) (lf 139104933028021) (lf 15435874382) (lf 132504104607919))) (node (node (lf 11476787339) (lf 1679561) (lf 3227973) (lf 11476787339)) (node (lf 17044242358287) (lf 16443449557) (lf 11677319192) (lf 17044242358287)) (node (lf 15637749927) (lf 136904835915977) (lf 11677646894) (lf 15637749927)) (node (lf 16308920467) (lf 1024115) (lf 15435874400) (lf 16308920467))) (node (node (lf 1187857) (lf 7047159881) (lf 3318163) (lf 1187857)) (node (lf 53328528777233) (lf 1810587) (lf 105563585773596) (lf 53328528777233)) (node (lf 15906218155) (lf 1974385) (lf 15369420854) (lf 15906218155)) (node (lf 1396146124410372118) (lf 3227907) (lf 131956831289446) (lf 1396146124410372118))) (node (node (lf 10403111059) (lf 44535523139655) (lf 3195253) (lf 10403111059)) (node (lf 1417385) (lf 1585320401323098192) (lf 786462) (lf 1417385)) (node (lf 96218677297294) (lf 134706483716307) (lf 133053792796736) (lf 96218677297294)) (node (lf 66524816023577) (lf 3244315) (lf 66524816023577) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9222fdc28f0501 0x124c20145fd84ce 0x3042ffc42f0807 0x16fc19885c68c03) (w 0x170c16c84d28c07 0xfbc21b46058be2 0x10d2303c22b086f 0x1826204822b07da)) (q (w 0x1222305c0a50431 0x183e218860d8916 0x121a308c22b075a 0x118a309c0c50806) (w 0xc14244c4890916 0x36c1824615875e 0x186619883aa8c2f 0x31430dc40308c1))) (q (q (w 0x187e24984868c3b 0x108a237c3eb08dd 0xb64264461f8c3e 0x188e0ff84d08c43) (w 0xfbc2054625875e 0x5ae088816a8817 0x132a313c1490435 0x61c115462985ae)) (q (w 0x106c23c84068c57 0x36c06b84a88c5b 0x3dc0df800c8c5f 0x7660fc81d88c63) (w 0x3121d3c1d5074d 0xf42319c0d5012a 0xe4c1c4463582be 0x17fe2ff80c48c6f)))) (q (q (q (w 0x119a31cc51f0019 0x18f621a863b88d2 0x11e4225463f8606 0x1136234844c8897) (w 0x321f4c3e90849 0x146400644258a6a 0x1466291800c88f3 0x105411e83e70885)) (q (w 0x10561f5841a87cf 0x108a20dc43302de 0x183c1d744238926 0x1906211842e8a47) (w 0x10240ee83ed0851 0xc5418b83ce8c87 0x115624584548c8b 0x19261638647880a))) (q (q (w 0x1012229c49308a5 0x1454006464b87d2 0xfbe1f7841c8a2b 0x16da20ec4550891) (w 0x11262b8855903f2 0x15a2326c2f70491 0x193e2ad855905a2 0x1022328c45308c1)) (q (w 0x7e42e343ed87da 0x107a204c55b0ae6 0xf8620881b507c2 0x147e2d6851f0215) (w 0xf42329c43b0479 0x195e18a8655862e 0x14d62ed85350215 0xeea32cc03d02fd))))) (q (q (q (q (w 0x56c10b465b8726 0xc5c1c3465d845a 0x86402082168cbf 0x18f631e82288cc3) (w 0xe1a331c19f0459 0x124c22346658726 0x179419c85f2888f 0x199e22584068927)) (q (w 0xcaa334c35306e5 0x312335c119067a 0x484195466d8c92 0xefc0de850a8cdf) (w 0x182406246718a1e 0x53c32c821a8c13 0x144e289800c8cb3 0x5ea28ec51d0019))) (q (q (w 0x18b40624673829e 0x3cc094467582de 0x19de0db82168253 0x19e618983170771) (w 0x19ee133826b06e9 0x153a33ec3eb08ed 0x84233fc53f05a2 0x85a340c0ff020a)) (q (w 0xd72341c1490366 0x74410c435d862a 0x1a1e24783d88d0b 0x1a2607d8001081a) (w 0x2345c1f70991 0xec21ecc3db07b2 0x135a1edc1dd0c3e 0xeba30fc1f703f2)))) (q (q (q (w 0x9a414e468d83fa 0x8aa14ec37106e6 0xfac219468f83f2 0xe341e943eb88ee) (w 0x1936179864c88ef 0x89c320c64103b5 0x1a4e102822c8d23 0xdba34ac34f07a9)) (q (w 0xb041ea46978676 0x113e247844e8583 0x160234cc3750af9 0x122c236469b83fa) (w 0x1a7607f821288db 0x10ea25ec4bd0019 0x10ee11e80010d0e 0x84207ec0fd0019))) (q (q (w 0x1a1e118822f0282 0x3ea183c307070d 0xc4418443e787ce 0x40c01782488613) (w 0x18f631e8300805f 0x11ea34fc2970609 0x6f40f7447b88d2 0x1a8e16983008d43)) (q (w 0x1a961db81450775 0xdec1f0c3e101f5 0x191c162437b8392 0x25c06046a78182) (w 0x1aae0de838a8d53 0x1ab613482610655 0x1abe0ed864b0189 0xe8a358c223044d)))))) (q (q (q (q (q (w 0x89a359c1d30706 0xce41ba45238a46 0xb1c32883048d6b 0x60419783748ca3) (w 0x1ade0ff822b0762 0x85a35cc04304dd 0x186c18246bb83a6 0x13c14880c30c37)) (q (w 0x119e23d84668d7b 0x12fa23dc1bd070d 0x6cc0ed46bf81aa 0x192e32581da8d83) (w 0x26425f46c38182 0xb1432380c48d8b 0x1b2630d80c08d8f 0x274324c6490181))) (q (q (w 0x47419e83268d97 0x1b3e06784dc8d9b 0x302221c4430479 0x1b4605280ad0d9e) (w 0x1b4e04c80e50ca1 0x116236ac2d3097d 0x10e4215445988d2 0xd8c23382fe8857)) (q (w 0x1b660d5822c8daf 0xd9a36dc2090779 0x9409446dd851e 0x302094c1e903d6) (w 0x117c24146df813a 0x120e11e83910882 0xef2370c14103d9 0x1b8e1a08327027a)))) (q (q (q (w 0x95a21fc43f0479 0x1b9619283270052 0xd22373c393079d 0x193437346e9827e) (w 0x1106220823c8dd7 0x1942376c4890755 0x76a377c09701aa 0xce41b746f1813a)) (q (w 0x1bd602780c28de7 0x7a237bc1f70455 0xeea37cc1eb004a 0x3e418446fb840e) (w 0x49e07981268613 0xe921d1c3170745 0x3e418543a5862e 0x70607b81c08617))) (q (q (w 0x4aa0a8c0f502a1 0xc5c1d0412b81e6 0xe9e18b83a68743 0xd221adc31506b5) (w 0xc4c1a543498626 0x1ace18b86b28697 0xe4219bc30d066d 0x3c40da4391861e)) (q (w 0xa8611c82a0836b 0x94a089c0ef0225 0xc3c1bd4253846a 0x1b4e16986d286f7) (w 0x21f1c3e30001 0xf7400043e587ca 0x61ef800087bb 0x3ea1efc40d01f5))))) (q (q (q (q (w 0x104407d440d881e 0x3ee20980fa881f 0xfea11ec43d0479 0x11a41fe43fb8916) (w 0xfd621c83f487fb 0x11fa208c48f0889 0x12441ee44138922 0x1036248840c87bb)) (q (w 0x211ec4910479 0x121421f4001890a 0x103e23a840e8873 0xf8a1f9c45f07e5) (w 0x117c22043e388be 0x10062168400887b 0x321f2c42d07c9 0x3e400640f381e6))) (q (q (w 0x3d607a800c81f3 0x3207bc0f70019 0x14b4006442d89e2 0x1106294800c887f) (w 0x32222c5310019 0x126c006445f8a4e 0x16002810a801b 0x42a004c0090215)) (q (w 0xc44185400b8016 0xc2e15d86b28217 0x1af21bdc0f106f5 0xb3421e446981b2) (w 0x1407b443d85aa 0x1040a844758012 0x10861f1842088ff 0x76a21ec43d01f5)))) (q (q (q (w 0xaec1c544858856 0x19f41b3448b870e 0x8ac30783b0891f 0xdcc1b78181065e) (w 0x2c00285128923 0x6cc183449b8012 0x7a40928512860f 0x1522278c1bd0162)) (q (w 0x862293c5510782 0x25c3534529837a 0x14c604c82c48a5b 0x1b1a307c02101e5) (w 0x1ace16b809701a2 0x121c35ec477075d 0xcda37ec4530d8f 0x152237fc40d08e6))) (q (q (w 0x1ada380c54d0786 0x1014201860d085e 0xe761ce83d28e07 0xfae11583eb06d1) (w 0x1c1605281b30431 0xcda24dc5450935 0x6bc11841398272 0x38c29c849d0e0f)) (q (w 0xdc224ec0c701ca 0xdd229cc37304d2 0x127425f4709835e 0x1c2e1cd8386893b) (w 0xa0401a801307c9 0x1dc1508451050a 0xeba009c2c3058e 0x8f423983ab0272))))))) (q (q (q (q (q (q (w 0x10e422e82f0806b 0x4e620c811280ef 0x9961968265064d 0xbc6137827507a9) (w 0x1234048840b0181 0x7c409283af0d42 0x29405784f10a26 0xe241c682f105ca)) (q (w 0x106627981bd0d7e 0xa2c15584770069 0x1a9c3648301051a 0x100c067860d08c2) (w 0x2b436884dd080a 0x27417882e5014a 0x14ec2a184190a6e 0x15241e085510632))) (q (q (w 0x14fc33f870109e6 0x86a01ac35f0a9e 0x10e605882e50086 0x1b3c3644035806a) (w 0xbc417280a5015a 0x154420c8537013a 0x1c0427985490782 0xa3c2a7853f0cfe)) (q (w 0xd621c80350a96 0xb8c1e983830431 0x1544380803505e3 0x4e201ac5490782) (w 0x29c0fd805707c6 0x76c06281df0152 0x6f429b809d0dbe 0x102c21582190366)))) (q (q (q (w 0x13cc067830108d6 0x153c288853b05be 0x1c0418c867f0a7e 0xd417d84dd05ce) (w 0xd62a483c10aa2 0xd409cc3090d55 0x10c0a843838e02 0xf5410d815f0087)) (q (w 0x102c36882e50a4e 0x14dc04e82c708b6 0x93c33f84f30706 0xe0e29f80350a8e) (w 0x4c16182ad0c31 0x118c22384530c1a 0x93c14782ff08c2 0xab605682188027))) (q (q (w 0x114c29b809d058d 0xc0410c8461037a 0x149c17d84dd019e 0xe0c17382df09e6) (w 0x151c12787010cfe 0x149a1c1c53f006a 0xf8e1c1870105e2 0xc0420cc49d0a95)) (q (w 0x118c1f182e70026 0xe0c14f82c308aa 0xde401a8547049e 0x153c288853b0e02) (w 0x1b02009c67f0a7e 0x6f40f440358856 0xf8e35c821c8707 0x922009c0130a81))))) (q (q (q (q (w 0x8b217ac2f905ea 0xa409342f9840e 0xf3e1a983ce8873 0x10e619384390649) (w 0x1b9222ec3430491 0x17f224ec32504c6 0xee213bc2bd04ee 0xf4a26ec39f0406)) (q (w 0x2140e044f1873e 0x1942288c2170436 0x6ec0f74543812e 0x15460db82188a9f) (w 0x302152c2a50715 0xd3c36b45fd812a 0x19342a586e7051e 0x1514197826b0672))) (q (q (w 0x9bc17246198596 0xe5c0dc83888cff 0x14dc36281da8d73 0x1afe0f881b3037a) (w 0xb1425f809709e5 0x114c35f8389053e 0xb2c23584610856 0x106225fc53f0726)) (q (w 0x12fc17f8301051e 0xb2c2a086190772 0x4c38085270726 0x106617383d285ff) (w 0x1c04293839305fe 0x17ec2a542ff8026 0x9241a686e706a6 0xcbc135831d0c9a)))) (q (q (q (w 0x112c23786bf0772 0xb0c22d84570856 0xe141c3829f0572 0xbfc2a38309049e) (w 0x149c1c985490a7e 0x4c38085450596 0xd3c1e842b98a82 0xa3c29f86d50dae)) (q (w 0xe4c1db832f0a82 0x4c29387010572 0xbfe1aa83d08587 0x193412483530dcd) (w 0xd0c18483850546 0x1514161854b0672 0xae42938393076e 0xe4c20c80130e02))) (q (q (w 0x4e00987010a4e 0x14c215cc1430691 0xe7412442c385a6 0xd3623383668693) (w 0x3121cec4890601 0x181c2354419813a 0xd8c23383048913 0x12fe168830486c7)) (q (w 0xf52279c6ed0609 0x3fc1ad452786a6 0x1506122835a8a63 0xa5c34f846706d1) (w 0x4e009853c88cf 0xeda29ec39f0775 0x254357454584ee 0x152610683bc8a8f)))))) (q (q (q (q (q (w 0xe922a5c16307a1 0x1afe1dc8619857e 0xd3614b834d0d3d 0x20e012808301e5) (w 0x1a7e0be81230611 0x1302360c14f0435 0x15a2362c56905ae 0x10407a46cf83fe)) (q (w 0x19a614c86688da3 0x157c00580090a29 0x1b56056821a8a2b 0x5f228ac0050a29) (w 0x25c26046d780ba 0x19b604b866c8dcf 0x8c228ac55f0a29 0x6fc10c46ed8346))) (q (q (w 0xa9631882a48e03 0x21610d8085042d 0x1c361df81bd0b89 0x70206fc0df09b5) (w 0xd3c1b3470f83a6 0x1c4e04080f68e23 0x5fa0aac1550d11 0x175a344c0f501e6)) (q (w 0x74c1e847158cf2 0x1bde0c386f68e2f 0xcb238cc1a50459 0xcb238dc0210046) (w 0x4442df471d8216 0x1c861ac83d48e3f 0x1262391c34306dd 0x1292392c05100b2)))) (q (q (q (w 0x1c9639284fb009a 0xd8a142c24f0509 0x1c7c2ad4363851e 0x1c9e127866c8e3f) (w 0x1282394c09d0589 0x1cae2b984f701b2 0xee2396c2ef0601 0x274357472f8282)) (q (w 0x15bc02c84f68e63 0x24002843e8e67 0x64400247358baa 0x3cc0bc4737832e) (w 0x1ce6004800501ea 0x5ec0bc803d0c1d 0x2c39c403d810a 0xf601e821a8c1f))) (q (q (w 0x2421647398296 0x140c0058503000a 0x2400584788e77 0xe9a23cc577000a) (w 0xd721c3c3870916 0x9e61b8837504f2 0x95a1aec39d075d 0x93c2b8439d84ca)) (q (w 0x4f40bc43a78af2 0x92c196448b8282 0xb0616083a28af3 0x85a39ec14b0435) (w 0xb041d0473f83a2 0xa4414b85a28583 0x82c10680048743 0x1d0e1c983d08e83))))) (q (q (q (q (w 0xf4c1e8827b06b5 0x1c0404383888e8b 0x1c6c091817c810f 0x1d2608b86d68e8f) (w 0x1d2e00f802502f9 0x1d360f681e90e26 0x1ba23a7c3c10a0d 0x1d461dc83bb04d6)) (q (w 0xafc12086e90779 0x86215fc751074a 0xe960e986bb0082 0xf52374c28f0605) (w 0xce41b847538c9a 0x1d5e1cf83d08eab 0x1d6639f847f0d09 0x140c1ba83430c99))) (q (q (w 0xf0c285475b89e2 0xdae1b585448ebb 0x1224180475f8a06 0x82c25d84f701ca) (w 0xedc1dc82cb03e2 0xdb427f82e7073e 0x1d5c3af875b0302 0x1d72244c39f09e2)) (q (w 0x1d76283875b8726 0x5041ba475f8d4a 0x140e2818277068a 0x141c281875b0771) (w 0x141a281c3450ebe 0x12ea3adc50b0786 0x83411640e581ca 0x140c3ae83d28ebf)))) (q (q (q (w 0xf4a244c4890e76 0xa6c12445038c9a 0x136c06e84ba8ebb 0x1d861a0832681bb) (w 0x1d8e193814302f9 0xf523b2c23f0695 0x81c1de476785ce 0x18a616886288ed3)) (q (w 0x18a426b82d30b8d 0x16dc31085aa8ed7 0xb4c26846218ed6 0xb4c2e2476b8b82) (w 0x644116476d89aa 0x5f401f81788edf 0x6ac0d2873a807f 0x1dce04c84ba8ee3))) (q (q (w 0x117a2fec0c90bf9 0x173c3a080090016 0x18823bac20d0416 0x1c4a3bbc2cb077a) (w 0x1c4e10c821b029e 0x18bc24c80e709fd 0x18be373855881cf 0x1caa373c28f0609)) (q (w 0x2c23a472b81ce 0x1bbe16986ee88eb 0x21a3a8c6790ea1 0x57c1ad4087837e) (w 0x1dee340822c8ef3 0x1df62d48291096d 0x1dfe24b829109c1 0xdc23c0c10d02f9)))))))) (q (q (q (q (q (q (q (w 0x17923c1c313062a 0xd2a2f2c5a9049e 0x13fa132c32704ca 0x38c25d434b851e) (w 0x1e1e00586888f0b 0x6440cb87370012 0x2400584448e6f 0xcb23c4c5d7000a)) (q (w 0x9f4024432d873a 0x9f603f82188093 0x19dc1cec47f0431 0x6ac349447f820a) (w 0xe1e0de83868cef 0x12ea349c35507a9 0xb0417f478b85ae 0x57c10b478d86aa))) (q (q (w 0x1e460ba87368f1f 0x175c2ea838f0bb5 0x10941c787348f27 0x14004800b088a) (w 0x2c07c438f8f26 0x111618880050012 0x3ca3cac1b708e9 0xa4c2d247978016)) (q (w 0x65c11647998966 0xf923cec20d0f37 0x1e52054c0a9014e 0x85a1f2c1a30352) (w 0x940f5479f837a 0xf423d0c1bd0706 0x15041d142c18582 0x7b22a0c7450582)))) (q (q (q (w 0xef23d1c021003e 0x5fa133c26904ce 0x58c1604269823e 0x4743ca47a58a82) (w 0xcb23d3c1eb03da 0x1c0a847a9823a 0x1d3e3a7850e8f57 0x13ea35fc6bf0ed1)) (q (w 0x18641de47ad849e 0x2641ed46198772 0x12f21edc1fd05ae 0x1426680090016) (w 0x1422f44bd899a 0x13362e7800b0012 0x1ebe005800501e9 0x2c00480050a39))) (q (q (w 0x4442ab459d8b3a 0xc042e247b18b3e 0xdb41dc47b38786 0x13323dac22d07a2) (w 0x1ede00587350786 0x1ed418b8393073e 0x1b6611681a50db2 0x1eda3dac3930771)) (q (w 0x111418a84750cca 0x1b64105820d06aa 0x1cd41e187748f6f 0x83422280f70cca) (w 0x12332c6d90416 0x83410586650caa 0x22332c7b70db2 0x8343db86650caa))))) (q (q (q (q (w 0xb6a32ac6d90416 0x90c18983b7048e 0x83432a800b062e 0xdc2121c6d90416) (w 0x69436c83d1076a 0x1322121c7b70486 0x3aa123c09d012a 0x1428c465585f6)) (q (w 0x18ba332c0090016 0x3542544247848e 0x2400640d181a2 0x19962de86648c5f) (w 0x1cd236cc1fd099d 0x44433a47358016 0x15a408885e28eeb 0x1ee602c82868f6f))) (q (q (w 0xc1a3ddc09d03b9 0xeb40ec831f071a 0x76630683e908da 0x89a183c0d30995) (w 0x152218fc1f701a6 0x9f4079446d8682 0x7a40f58025074a 0x19d2012c1d303aa)) (q (w 0x13430443a580b2 0xbec1e94549830a 0xc5c18983b68f7b 0x1f060ce82308f7f) (w 0x1f0e10b81e102f1 0x1bda3e2c1bd0711 0x1a72320c1f70c82 0x45c0be469d820a)))) (q (q (q (w 0x64c0cc851e822f 0x1f1e12384fc8def 0x19ca3e4c05d0c71 0x1c6c196405b80b6) (w 0x19ce17784e2865b 0x1d8238dc3390771 0x65428f47618232 0x4340bc47cb8336)) (q (w 0xe5c10583ba8f9b 0x1d9e1a787668f9f 0x19f431d83670606 0x1932219c433086a) (w 0xe4c1e947d18a72 0x1f560ea83d28fa7 0x5b234bc6ad0d2d 0xd5c22e46ad8c5a))) (q (q (w 0x1d721abc37306ea 0xd5e1ab82998532 0xafa22ec3c10b61 0x1d3215fc75103a6) (w 0x14e43a9403f807e 0x1ed413582b88e9b 0xac41c842b98cb6 0xdd2158c3ad0762)) (q (w 0x7b21c8c33b0536 0x1d46062810d0122 0x81c19c819f0251 0x108621081b48253) (w 0xc12347c1850d1d 0x47c01f461d8c3a 0x2407981ee8ea7 0x1d763ca800b000a)))))) (q (q (q (q (q (w 0xe1c148838f0c29 0x1e24222859d05a2 0xa442d3438783e2 0xe3e180830305a2) (w 0x2aa382c70503b5 0x5c2000c00107fe 0x86a0b8c0c50c5a 0x100422843ff82be)) (q (w 0x2ae03d82a10156 0x8e611a82390591 0x4340b4817d0025 0x10820b4c1810096) (w 0x1b7a03cc0f100f2 0x17a2078c09d0c96 0xf7a200c3c1077e 0x15c000442183e6))) (q (q (w 0xbbc26d445180a6 0xb3c14686508c5b 0x124c195424d849a 0xc0416884b4859f) (w 0x1dfc25f438f871e 0x1df425f477f89d6 0xe3c3bf82ef0bf2 0x129414784b0871f)) (q (w 0x56c10d43a18742 0xf042e044bf845a 0x1dfe1e0856a8efb 0x1ed60fb80990d21) (w 0xee415e826b05b5 0x64c0bd42bd8776 0x1cc425d47d78296 0x1b3c26047d98982)))) (q (q (q (w 0x1a6c26146cf8c3e 0x91c3b9461f8c3e 0x1dce02c80c48d37 0x4540be47db812e) (w 0x1b840be47dd8332 0x243d746e1822a 0x69c0d684748f5f 0x7260e480788fbf)) (q (w 0x86a3f0c02507a1 0x1f8e0af83d305be 0x1692044c08905c9 0x85a3f2c5a10786) (w 0xb7c10c439d873a 0x1cd23f4c3d50fcf 0x7e424f47358baa 0x10c17247eb896a))) (q (q (w 0x8641ea830b07fe 0x1b5417d80ad07a6 0xc2e24784068087 0x179c247c3c30bdd) (w 0x2407981e88fdb 0xffc16047ef800a 0x195c10c8475037a 0x1fce1e185ce8fe3)) (q (w 0xd540d387d10d25 0xbb417484428fa3 0x1fd617383028887 0x1e3e10b878f0f5d) (w 0x862110c22107bd 0x2bc28e47f78f2a 0x2c317451d8162 0x74c23a462f800a))))) (q (q (q (q (w 0xbf617e87208ff3 0xf4a390c4750fdd 0xffc3ca47ef8ff2 0x1be407a43ff86e6) (w 0xc9a3fcc2170cc2 0xb023fdc145027a 0xf042f347178e2e 0xd442d147fd8be6)) (q (w 0x7e42d343518b42 0xec02447ff8aae 0xee1b9806d00d6 0x24002800b0881) (w 0xdcc0d384a08093 0x77a035c2890522 0x15e2036c2170366 0x33c26f4579821a))) (q (q (w 0x15f41aa806a9003 0x56c3d7406b851e 0x20161e185b09007 0xf0c2f648078b6a) (w 0x179c12185ea9013 0x36424b480b8bda 0x11d41ce4497819e 0x203e0d581a5101b)) (q (w 0x1e3e32b878f0fd1 0x6c2005c00b0e41 0xf52390c101020a 0x37c24c47f58fea) (w 0x6dc1ce40df892e 0x8b432b81a5101e 0x32e06584e4892f 0x147428983a50859)))) (q (q (q (w 0x8643308091021a 0x10b60f581e90df2 0x41428ec39b0e89 0xe7c15e83d2901f) (w 0x36c06a84c29023 0x195c34987ee9027 0x39606d80e48fdf 0x35424a81a30979)) (q (w 0x33c25c481581b2 0x3aa06ec0dd01aa 0x205e117822d035e 0x12240cc6570015) (w 0xa3c30d40498ba2 0x9f4216481b8fb6 0x8b40c083e503d6 0x6a440c8109085b))) (q (q (w 0x8bc11680eb0346 0xcc4267481982ce 0x1f9440d836309ae 0x42c1a787ed04ca) (w 0x7840de83d50fde 0x18843f8878f05be 0x20641008207040a 0x1e3c0de880683c3)) (q (w 0x2064100820503c2 0x1e3c0de875a83c3 0x1f821b1c2050402 0x119433e8367069e) (w 0x119625d82d9060a 0x1cec23288110a19 0x6041a581a30352 0x8bc116850901d6))))))) (q (q (q (q (q (q (w 0x7841b184fb102e 0x59c02141e181ba 0xd8e07486ec8697 0xd8c1aa81a50539) (w 0x81c1a5429d85fa 0x2ec1ea42fd83c2 0x195c0058163097e 0x5ba1a5c22d045e)) (q (w 0x11961f7840b0ea2 0xa740b183a10fe9 0x59c24b81b0853b 0x8bc074846b053a) (w 0x1c44302429d845a 0xb2c17383bd07aa 0x50c1d083050606 0x11ac23e829d0356))) (q (q (w 0x3a40c0872508ca 0x78417e822f045a 0x8041028814853b 0xa74063822f0462) (w 0xbec34a834c853b 0x14241a581430eee 0x126411681810ee2 0x3ea1a5c22f01d2)) (q (w 0x4cc139804507e6 0x194141803902ae 0x111c0b7816d00ce 0x11ac23083ef07ea) (w 0x90c28682d9060a 0xa441a581c30e42 0x3a40c087250932 0x2cc17e822f045a)))) (q (q (q (w 0x13bc0b384bb03c2 0xe614e84fb0a02 0x80410281a30e75 0x38c11782310932) (w 0xa7425d8039018e 0x1163ed85708073 0x3ee23580678816 0x55e2bf83c30af5)) (q (w 0x3ec18182e70fa6 0x130c23c821300d6 0xa3c34c41c39026 0x3ec18241e18512) (w 0x5142c082d903c2 0x204c26182090282 0x70c0ea87bc84e7 0xe427b856f04e6))) (q (q (w 0x16041c981568387 0xc1417382d907a6 0x1ae03580fb0606 0x13dc40984c30ade) (w 0x941e940fb8072 0x1602012c30105ce 0x9416582d90a7a 0x15bc022840308c2)) (q (w 0xe427b88130986 0xa9c03b41c38386 0x78433483470492 0xa342be84a1035a) (w 0xc04145828f0522 0x15dc2b783c5060a 0x13dc40985750ada 0x9ce169857080ef))))) (q (q (q (q (w 0x11e4033846b00ee 0x15bc05980fb0386 0xe427b88130986 0x1de139830480cf) (w 0x1ae409806b0985 0x11420184610049 0x13dc2b784c31026 0x80c29e40258072)) (q (w 0x9416582d90b02 0xea012c0390986 0x12840d681e1028e 0xa2414782910afa) (w 0x1184012847900ee 0x3b403580450806 0x15bc261881300ce 0x85a012c03909ee))) (q (q (w 0x12ac31740398f5e 0x1cec1b184988077 0x12f41b18494808b 0x147c1b184a680cf) (w 0x13643ed850e80d7 0x3ee33985b880ef 0xbbc31687db0971 0xbbc275414780ee)) (q (w 0x138417785a8835b 0x4a40e9800a8387 0x1bec3b48679034a 0x165c14884a68253) (w 0x9ce1d0830483c3 0x2c2ce82910955 0x1882145c0ad0aa2 0xa2c18282cb0252)))) (q (q (q (w 0x2b425f4129834a 0x59c07581290362 0x10b414785d08253 0x3a418283010386) (w 0xa2e11681af045e 0xb2c31087bf0859 0x8bc0b381290516 0xb4c2dc4129845a)) (q (w 0x1e0c1ff416789b2 0xe1c255875c8517 0x8640f1828b034a 0x9cc0f0838f015a) (w 0xc1414482070402 0x206c0d7804883c3 0x11403582310b3a 0x17c074836300ce))) (q (q (w 0x19e0d685f8808b 0xcbc1e387090be5 0x183403383b1075e 0x70c1478147080a) (w 0xa240f0804501f6 0x7c431083050602 0x11609482070402 0x1dc033c3c109a1)) (q (w 0x201c33887e50fb6 0x165a035c219037a 0x30402c84c7012e 0x1ac052874f0186) (w 0x116022846b0816 0x189a035c09709a1 0x11ac1f7816d015a 0x1c941d08621060a)))))) (q (q (q (q (q (w 0x50c07583830d7e 0x6040d481ab0276 0x404102822f045a 0x68c24c4045808a) (w 0x205425d873b01c6 0x8bc1188201040a 0x1cd2022c045018e 0x3643c24077877e)) (q (w 0x126406a849481b3 0xd442d440d981b2 0x160c1e0857a81c7 0x1e32012c025008a) (w 0x7c3504045820a 0x4a602c872681f7 0x51e20088090bed 0x1e5410b847f0f5d))) (q (q (w 0x70e03b8534835b 0x7862d282910965 0x9ce02c828f0c39 0xa2e00480050f2d) (w 0x1e52146c54b0e89 0x8b40f581ed0276 0xcf413c429d8cae 0x1b42153c0ff0356)) (q (w 0x86410b81eb00fe 0x89401242fd8f42 0x6c60b181b0804b 0x1362112c18908cd) (w 0x50c193406780ce 0xf0c268411d823a 0x1dac2d8432789aa 0xd3619f82da8697)))) (q (q (q (w 0xd4621283c108bd 0x1121b1c1d70d35 0x20413e40458486 0x9f608387d08103) (w 0xd5a1c3c0d70a91 0x19e415f4357820e 0xd5e0d38356857f 0x1eba141c2910505)) (q (w 0x11d401c438f82be 0xefe0ad81508743 0x17021f9c77d0b91 0x14121ffc5c50786) (w 0xb5c26c44258f5a 0x11742dc442d8bf2 0x143c06484ec888f 0x8e611c858688bb))) (q (q (w 0x117e2d882d709a1 0x99207bc1bb01ed 0x8140e144658242 0x12a406584fe88cf) (w 0x32427240cb81be 0x177c0c484ac8193 0x1e2416886648313 0x1fc389447f8a3e)) (q (w 0x5cc10b4497813e 0x52c3d744ab83d2 0x12ae3ca84aa8973 0x12f640980e509ed) (w 0xf1e1e483c70c79 0xf260a780b10439 0x1fda25fc0af0431 0x17720a6c21b029a))))) (q (q (q (q (w 0x3d226bc5e10786 0x13ae10d82190376 0x1102277c7f30ba9 0x200427b4501815e) (w 0x38406d84da8a1f 0x6f43f644db8a1e 0x66c08a81788a1f 0x152636084ea8a7b)) (q (w 0x15ba2a5c1d307a5 0xf0c25743a7874e 0xf0c25945518966 0xd1c017826c8b3b) (w 0x160c17784de805f 0x5fc0a084b884db 0x2b405e42ef82fa 0xc4c18a836e817b))) (q (q (w 0x18ac0c3841a8627 0x177e1b187c68837 0x154a30ec3c10b71 0x34427f461f8c3e) (w 0x15ea313c0d90996 0x1802316c5c101b6 0x1b6a18fc31f012a 0x33427f4601868a)) (q (w 0x136e26d857309ca 0x12f42b9830709fd 0x12f632180c0860f 0x14221c8c1a10721) (w 0x189a272c4fb051e 0x8aa317c0c70f82 0x3342c1463d8d9e 0x44424f466989da)))) (q (q (q (w 0x52c23a4671895a 0x19ce10d82190372 0x1dca34ac1230dad 0x53c07a4699812a) (w 0x1afe0c0803c8d37 0x1dca0ecc1f903b1 0x63c30446438c86 0xfec21846d1809e)) (q (w 0x1afe35f822a8daf 0x1b6e29480410f3d 0x1d743ca873f03d5 0x45424581ec8ddb) (w 0x7c13446ed8dda 0x1bee0a0873484d3 0x177e12385df09e9 0xb22384c0590cd9))) (q (q (w 0x1cc427d46478c8e 0x1582388c5970aae 0x1c4e2d785050e62 0x4aa333c6670189) (w 0x82c307412b8042 0x1dd42d7420d841a 0x1442390c4fd0ab2 0xa12392c22d0416)) (q (w 0x17843cc804f0cce 0x12cc2da85ef0b4a 0x195c25c42858a16 0x8b43af87250416) (w 0x12e602780c48417 0x8aa0a6c0b10299 0x56c37d44338866 0x1ab635680c48ccf))))))))) (q (q (q (q (q (q (q (q (w 0x10ee15a80710875 0x1b5e31586d70141 0xdc00c813102a9 0x30c0b7816d00ea) (w 0x72c20583ef018a 0x1bcc0b186b48033 0xf2c1ea85f6806f 0x8a2098c2e7069e)) (q (w 0x6621b822b0032 0x24c05080710181 0x101430686bc80e3 0x73c14a84828127) (w 0xc0419a83c70566 0x18ec1d883af060a 0x1b5c21884350c1a 0x5560c381ff0c56))) (q (q (w 0x73e364876d0b69 0x7fe2ea8795042d 0x1ea401f81990509 0x9a408a848b0a7a) (w 0x175437681ff0122 0x1b5427480cf0216 0xf520ffc50b0b8a 0xf410d816305be)) (q (w 0xb7c3ea41ff83fe 0xa560f482190cce 0x474048872b0509 0x1b840cd8199032e) (w 0x5d40b982950f2a 0x7fc0a5810b0baa 0x784127854282e7 0x178426a80d90eda)))) (q (q (q (w 0x3d40be874700ba 0x17543ca81bb022a 0x142c2d2814b029e 0x2bc27540d98b8a) (w 0x5f40f7801f087e 0x47c25f843e82eb 0x16d40b980d902ea 0x51c0ff810b029e)) (q (w 0x36c118857e81b3 0x1b340d64173818e 0x93c1aa85e10216 0x25c139866d0bde) (w 0x9426a876d1026 0x16d428585c500b2 0x3642a685d50b4a 0x6b616b84c282eb))) (q (q (w 0x7863e281d505dd 0x1fc10e41ef8f42 0x6ec079407f8376 0x7fe0f681eb023e) (w 0x5041de826705b5 0xdd2133c34506e2 0x1432142c3450e5e 0x143c342958912)) (q (w 0x1cfc28840058012 0xace367861e8013 0x18ec30b82d3064d 0x55c4038227086a) (w 0x39c2b942db83e2 0x65439c40df81be 0xc7e069831e81cf 0xcd637282610649))))) (q (q (q (q (w 0x1d8a1e3c3c10b41 0x5f2132c265065a 0x34c354432d8e6e 0x10fe102879a8797) (w 0x1dbc21f84ab0459 0x13f2244c1090907 0x12ae26485ab01aa 0xc1225fc33d06e9)) (q (w 0x11841d8822b06c2 0x1014201860d085e 0x52c0c8803c86c3 0x13ae01182568763) (w 0x1f5c35f804b0bfd 0x9cc2cb453d8296 0x1d1430e45438956 0x16c41cb810506be))) (q (q (w 0x16861c98744872f 0xd7c2d883c10b72 0x192c2fe45a581fe 0x13242ac84fd0bbe) (w 0x2ec05281b309c6 0x8c410d821703e2 0x1f4c1468635045a 0x16c41e085b90726)) (q (w 0xe5c2d2851f06be 0x83c1c982bc89c7 0x16c41e085b90fa6 0xaf61cb85a509c6) (w 0xe5e0b18743088d 0x86401180af01e9 0x1fec0a283810656 0xcb432c8179045a)))) (q (q (q (w 0x1d1428f8119032e 0x138e2d683b1101e 0x177c2d586210a85 0x1dea2a1c4fd0a7e) (w 0x1040b681510302 0x85c10c84150292 0x151c06281b3080e 0x12ac26485df03fa)) (q (w 0x13f429f85b70ab2 0xaf4271854282db 0x129a271c35f088e 0x2bc0c786390d2a) (w 0xe0414782190866 0x53c08c82650b56 0x10ce2cb835f0956 0x100c21187050181))) (q (q (w 0x10cc28f45438956 0x1afc0c0880f0e8a 0x14f42a1842f0c7a 0x156425586d1094e) (w 0x11242b8835f088e 0x10ce2cb82bd09c6 0x18242a1c0590b2d 0x177c219853f030e)) (q (w 0x138c22485710956 0xe2a15ec4fd057a 0x6e410c843385c6 0xfac14b85aa89c7) (w 0x12ac2db84490662 0xae430e43eb8ae2 0x65c0a084a707d6 0x16bc1af81810dee)))))) (q (q (q (q (q (w 0x13f42ef86128573 0xe34198804b075a 0x4f43a285b7065a 0x12ac116875f03e2) (w 0x169607f835f0b5a 0x29425387010f91 0x102c11580c3031e 0x53c1d6848d086e)) (q (w 0x12ac3a2803d071a 0x1124198804b06be 0x111c2d285710b6e 0x138c07f85b10572) (w 0x16822d2c2bd0b5e 0x63c1f545d581fe 0xa9434443eb8ae2 0x16940bd8117029e))) (q (q (w 0xae422385d509fa 0xd7c15e84e30b62 0x1bdc3e681d8854b 0xcc435f84a70862) (w 0x12ac2db844907d6 0x52c15e85af0ab2 0xa9428f83b10ae2 0x4ac0bc41d989c6)) (q (w 0x52c0ec839702f6 0xaf427182a50a3e 0x13f2095c2bd0612 0x106a0bdc53f0a86) (w 0x44425585710d16 0x8b20ecc53f0ab2 0x7642ef87210302 0x5ec29f83190956)))) (q (q (q (w 0x16bc15e880682f7 0x9041a4417b82f6 0x16aa0ecc2f3048a 0x165a122c6210602) (w 0x16bc08885df0c86 0x14fc2ac84ab057a 0x5ee403817b03e2 0x56c0b187430011)) (q (w 0x58e0bd84fc8013 0x10dc11381c507c1 0x62c1bd83ad091a 0x4ac2da417b831a) (w 0x1eba095c80502c6 0x1d140e985410f3a 0xe7c3a241638296 0x4dc37f42a5820a))) (q (q (w 0x98613084ea826f 0x46425f817d0652 0xcbc30842b9867a 0xaf61b9836f0302) (w 0x5b2018c0310001 0x90c29f84fd0a86 0x13f20b6c12b0b66 0xc14235840b0c66)) (q (w 0x132425585ab0c42 0xdd414483298096 0x4f40a2824302fa 0x147c0b681ab045a) (w 0x5b609585b30ab2 0x16cc12186810e31 0xb841c443498256 0xdce10c83d306df))))) (q (q (q (q (w 0xe5e0dc837b8736 0x5b6403834902da 0x4040dc836f0ce5 0x16ac14883288693) (w 0x45c02e84a70b2e 0x1f2c01e814f0c72 0xf4c04383490a3e 0x188430a405d8b5a)) (q (w 0xd1c1ba85ab0512 0x16b425583530492 0x1f2c1cc838d0b6e 0x147c3e5874d0736) (w 0x1564224805d0736 0x16cc0b688070b5a 0x9dc142405d8256 0xb7c33940878d4a))) (q (q (w 0x1741c987d3010e 0x201c09585b30b5a 0x16ac31f868e80bb 0xb9c1448299094e) (w 0x16b425583d5057a 0x183431083ae84ef 0xe4c2db838d0862 0x60414c8374850b)) (q (w 0xa66347822b094e 0xd4c1248347050a 0xe642db844904ee 0x1564255838d0726) (w 0x201c09585b30b5a 0x17429f816d0ae2 0x16b42558298850b 0x10d431d82448533)))) (q (q (q (w 0x12ac12483470532 0xf4c13d82e70b5a 0xbcc1d4853f07a2 0x21c2db424587a6) (w 0x7e4122427b8b5a 0x4ac2d983d304f6 0xa140b685710ab2 0xe72122c05d0a3e)) (q (w 0x17440382450372 0x16dc224827680bb 0x1d0c1c683990a7e 0x1741aa82ff01ce) (w 0x201c09585b30ab2 0x176223816d0ae2 0x1ada095c77f0ac5 0x200a0b6c42f090e))) (q (q (w 0x916118822f0282 0x21413bc0b10881 0x1402042c11f0a92 0x47c2a48085029e) (w 0x21435087ec810b 0x5043a58496810b 0x125a13dc049010a 0x14b200fc085003e)) (q (w 0x2940f78285853e 0xf0c34284970bde 0x16cc28482d701a6 0x8042be801f0bce) (w 0x7942e885f104f6 0x12200fc4d3010a 0x7e00f82030412 0x78c00f814b042d))))))) (q (q (q (q (q (q (w 0x1260f4801f810a 0x874024811f04ed 0x126287808500fe 0xe0c09080830271) (w 0x7c247807f829e 0x7e02485e7010a 0x12627380cd0af5 0x20e28586cb0acd)) (q (w 0xb12042c6f109fd 0x183422a83af06fa 0x25407885fd080a 0x4d401640cd85ae) (w 0x47e1008488805b 0x1dbc0c8814b0f85 0x4541c185508243 0x1d2c350859c826b))) (q (q (w 0x125c2a74139895e 0x5040a78139001a 0x3608a81350916 0xb1c16482a90541) (w 0x5040ea8734826b 0x144209cc231045e 0xd9a0f7c3d30d76 0x114c161421d8ece)) (q (w 0x9ee04a864084ef 0x77214cc04d0ce9 0x1062150c09503ee 0x1722154c09d0c8e) (w 0x11d215ec0250e1a 0x3541394329832a 0xc9c0278726868f 0x1d6c26b88070fca)))) (q (q (q (w 0x341de82cb0c4e 0x200c08e87dd0286 0x6f43a982690216 0x19e407b87a3036e) (w 0x354384400d83c6 0x1db40a1c24f023b 0x171426a85b50a9a 0x8ca134c5e10a16)) (q (w 0x31c313830707ca 0xc9c3b581288467 0xf0c3ad84d7100e 0x8cc00682690026) (w 0x360de81e30cf2 0x1c7400681bd0fc9 0x3dc01381e7037a 0xc0dd809e801b))) (q (q (w 0x61c2c1400d801a 0xd1430c409f8be6 0x1e9c15f40f78412 0x11d410480f703da) (w 0x3de00681b7037a 0x484009802507fd 0x10c0754129837a 0xa741f2800d0087)) (q (w 0x10fc102822f045a 0x4a40db865708ea 0x13ca0f1c2bd0377 0xa5c2e5833108fe) (w 0x1e4c2de803b08ca 0x65c00f83110bae 0x78c0098483033a 0x6ec09481b7037a))))) (q (q (q (q (w 0x7e116822f018e 0x67c33280250935 0x6dc116801f0cee 0x6dc0de84670252) (w 0x3da00fc1bb0252 0x7c1d482070e2a 0x2a00fc1290376 0x144a005c11f022a)) (q (w 0x19840408519004a 0x2c00f86f903d6 0x2e00f81e90cba 0x424188847b00ed) (w 0xf442ed81030cba 0x7c0058317062a 0x11ec1e881c28017 0xc4418b8107062a))) (q (q (w 0xee00582050402 0x81410081210071 0x1de01283f28073 0x7c10282010f1d) (w 0xe400980770016 0x2e00f800b0076 0x1c6a00fc2dd0709 0x4141ab8395041e)) (q (w 0x1a143d7403981fe 0x264163403b827a 0x7b204cc2d300ef 0xf1c2d4400d801a) (w 0xa401386a081ef 0x8601080fa804f 0x3d2014c4450cbd 0x472040c79f0102)))) (q (q (q (w 0x93c3ad83270eda 0x3d600985c50fca 0xa840f8822d0afd 0x60420283e903ba) (w 0x203207dc675018a 0x68c1df81a90d76 0x1cd208ec1af051a 0x39c29c811f8336)) (q (w 0x47a073c64d079a 0xd0c391837506aa 0x13bc32683430a8a 0x1b4c193411f828e) (w 0xe7c1b54121849e 0x4a60a384ef0eae 0x19341a1839f076d 0x181a0ddc14709de))) (q (q (w 0x1ecc193846b03ee 0xdd40c081bb0596 0x17a426e85670252 0x13bc326834305ce) (w 0x171417d84e901c2 0x3860a3824302ae 0x51c07080e7023d 0xa2409040e189de)) (q (w 0x1d841a2837509ae 0x17142b387350336 0x1f9406c8693100e 0x90c0ab80e109e2) (w 0x19fa070c1470216 0x93c04180a50d82 0x66c15c817309ae 0x1d6c2e2873505a2)))))) (q (q (q (q (q (w 0x36434982bb100e 0x17d408583a30fca 0xf4c07081470a4e 0x24c36f4083828e) (w 0x55c073c2d103f2 0x201c2e284db0ace 0x7543ad80d90cc6 0x8641e980a5015a)) (q (w 0x17d40a380830a96 0xe4426b408381c2 0x12e416384b3049e 0x11ac230840b08a6) (w 0xb4404e80cf0602 0x364403875b0ace 0xb9c07085f50fca 0x13a42e284ef0c9a))) (q (q (w 0x20e0a3808305f6 0x51c0ba87e10581 0x1d5407a84d681c3 0x20c0a38175100e) (w 0x41428840e181c2 0x135c2bc866c823f 0x3d402c817301f6 0x17143b683270bbe)) (q (w 0x159c3f288070eb6 0x20c009810b01c2 0x19b42bc83a481c3 0x16406a809709ae) (w 0x17143b6832701ea 0x42c3f288070eb6 0x3840c080f58026 0x47c1ad40838106)))) (q (q (q (w 0x58c10c40e18ef2 0x2940e740fb8436 0x1d1409c80c701f6 0x171414784ef0762) (w 0x51c04185ef0fca 0x1d6c0058567013a 0x1db41a340fb900e 0x27407d8013064e)) (q (w 0x20c2f7800b0ace 0x17143ad88070fca 0x4c0c380f481f7 0x3ec0ab80830bde) (w 0xf6421087ba81eb 0x1ca4029816900f6 0x102c21584530832 0x1b24235846104a2))) (q (q (w 0x164429583050ca2 0x1db404e80db0ba6 0x3642b3818d0316 0xa3c07d815701ea) (w 0x1f943ad80830bde 0x1e0203dc5c5100e 0xa9439a81df0332 0x12cc2fa873d00f2)) (q (w 0x12c0298057014a 0x1b7c25c81f903e6 0x102c215822b0832 0x20c2c88147086e) (w 0x3ec0ab80db0fca 0x3642b3809d0b8a 0x1ec403875b01ea 0xef409882da81b3))))) (q (q (q (q (w 0xb2c168832f0bea 0xc0c182836906ce 0x1ec06c846b08fa 0xa3c07d815701b6) (w 0x1f94403875b0b8a 0x1ba203dc0830bde 0x179c2e0828f043a 0x11ac03d83c3028e)) (q (w 0xc9426b408388fa 0x25c163824b049e 0xf0c08583270696 0x116c04bc34500f6) (w 0x1ec1e184cd0106 0xb9c37485e68107 0x12ba06cc3d305fe 0xa441a18377034e))) (q (q (w 0x1ba418185e70512 0x3d6173864d079a 0xd3c1aa86dd0bcd 0x170406c80f507aa) (w 0x1ec1e184ef028e 0x134206cc47d08d6 0x13c417385c10d46 0xf0c0a380d90106)) (q (w 0xc02041c46b00f6 0x170417380f585a2 0x1ec1e1814707a6 0x47e0d0837481f7) (w 0x17ac24682d10c49 0x17041c6807b0786 0xf0c2f5846b01f6 0x20e041812180f6)))) (q (q (q (w 0x17aa00cc0590031 0x8ac03d83c30c46 0xc2094c083086e 0x19403a809b0172) (w 0xc637a804f0972 0x158c10d814f03fd 0x31420c80a50122 0x19603d83c30186)) (q (w 0x1bc22883d90441 0x133409687dd0382 0x29410d82190296 0xf0c2c685250b9a) (w 0x15c029804b00f6 0x7fc08a814c80eb 0x3042b1809103da 0x12bc03280750dbe))) (q (q (w 0x7c40e582a50062 0x6411582290026 0x20c21b840b07ea 0x163429285cd09de) (w 0x660a3807b0786 0x12bc0ce82f90415 0xf0c02c804f0026 0x1332018c14700f6)) (q (w 0x102c00980d90f3a 0x27420c81490d5a 0xc400585630a22 0xf0c00c857b054a) (w 0xc1200cc14700f6 0xc620184610696 0x1ec1e185c10832 0xf0c01885c080cb)))))))) (q (q (q (q (q (q (q (w 0x87c348403180f6 0x11441ec83df03e6 0x8640d981c100de 0x15c01886df014a) (w 0x6340c5806500a6 0x14942e6820b02ae 0x640c085e70b1a 0x158c04e8147054a)) (q (w 0x9ca018c07b0786 0x27401880130696 0xf0c2e085e70ac6 0x1a542a4403180f6) (w 0x1b2412780a509ae 0x1704193834b0dde 0x63c25781870026 0x60401882f902ae))) (q (q (w 0x1ec1e180190bce 0x6603d83c300d6 0xdd2006c00d03d1 0x2443b94031868a) (w 0x46c104800c80a7 0x63c18586f480cb 0x1d6147801880d7 0xea412180cf1016)) (q (w 0x1fa417d871709ce 0x1f94200814707aa 0xf0c2e0875b100e 0x854044408380f6) (w 0x17aa044c54b0382 0x33c00c86c905a2 0x86405280ad09ce 0xbdc13a81ef0112)))) (q (q (q (w 0x51c2f380e1051e 0x158c04e85c10fca 0x201c3ad807b0786 0x18bc06684e68137) (w 0x29405681f1064e 0x201c1ce82190cc6 0x202c0a380450eb6 0x1ec1e1840106be)) (q (w 0x224003826e808b 0x1e0f7854b0382 0x76c00981f10cc5 0x11ac205842b0ee6) (w 0xf3427380cf01f6 0x1140d9800705f6 0x26c1af83531016 0x1f9420081470106))) (q (q (w 0xf0c2b1809d0b82 0x116403875b00f6 0xea40fc84850241 0x55c4038563013a) (w 0x1ec1e180450c5a 0x7441dc40838eb6 0x17ac0438343099a 0x1c32683cd0106)) (q (w 0x1ec1e184ef0366 0x51c04d835506a6 0x13c404b84cc800f 0x39c20285eb08aa) (w 0x86405282df0dbe 0x51c04d8355000e 0x158c2e088070fca 0xf0c022862d02ae))))) (q (q (q (q (w 0x200a003c75b00f6 0x20e3a6872304ce 0x86c04180750bcd 0xbcc16f81d30e2e) (w 0xf541e887e90c9a 0x114316800700eb 0x201c3f284ef028e 0x1ec1e185c10eb6)) (q (w 0x13bc03a8146800f 0x18b42e088070fca 0x1ec1e180070016 0x1ce400940458eb6) (w 0x150409487a5030e 0x51c2f3828f0032 0x55c2e088070fca 0xf0c003800b0c5a))) (q (q (w 0x134200cc75b00f6 0x93c3ad85c10dde 0xd5426686cd09ae 0x1ec1e18147008a) (w 0x1f9400c810b000e 0x14c0094075900e 0x4fc0a2803f03da 0x60403a828906ea)) (q (w 0x1f9409081290816 0x2c3168157100e 0xd54266875b000e 0xf0c0a380450032) (w 0x4ec33d403f80f6 0x8243008249001a 0xd54266803f03b2 0x13bc0a3801906a6)))) (q (q (q (w 0x114003807b0786 0xb7c3ea87f8801b 0x340db8219015e 0x1f12003c147000e) (w 0x1c29481d505c6 0x6603f81ea801b 0x1c3cf839d001a 0xa140f0400d820a)) (q (w 0x117c283802101a6 0x17ac26880810b62 0x454104857b0d42 0x52c00c84cd040a) (w 0x1e7c36d800d0b9e 0x660038529014a 0x10bc05686b109cd 0x34c3a184030bda))) (q (q (w 0x1c2bd82130796 0xfe26881f1014a 0x16c401f80250b81 0x57c00385290a0e) (w 0x4c1ce80ff0f3e 0x36003800d0032 0x343d0808103d5 0x202006c0070db6)) (q (w 0xbf400340198db6 0xfe3cf8006804b 0xc0a881170a69 0x3b403440458042) (w 0x52c0098387096e 0x8ac0c0804502ba 0x1c01081f10b06 0x11626c845d0e9e)))))) (q (q (q (q (q (w 0x4140c0817d02a1 0x2c2c180450456 0x11743548403085e 0x1d3c2dc84d9015a) (w 0x2440f8800d0782 0xc01f802503ca 0x29400e80070042 0xdb43b2835a801b)) (q (w 0xd2434f866f07ae 0x1c2c10181510612 0x40408281090736 0x840138003004a) (w 0xa4177401d800e 0x7940a8817d0282 0x1c0108003004a 0xe01f800d003a))) (q (q (w 0x94001800b0d39 0x8618a838e8007 0x7400180650e86 0x14a401f8007001a) (w 0xe0038019000e 0x49418482e30d55 0x1a8405880af01e6 0xe00380030a52)) (q (w 0x136c3e0811d0461 0x31c10c80b10196 0x32a006c2ad0cae 0x56c056839d0f82) (w 0x31c1188219042e 0x160c06d85c88033 0x4da00ec62d0782 0x4143ac4025861a)))) (q (q (q (w 0xa6120802e804f 0x39a017c29300d5 0xb640aa403f81b6 0x14e06b86d0808b) (w 0xba014c29b0051 0xf04024402f81ae 0x1d3c10c80ad0cd2 0x172006c00d0032)) (q (w 0x6600680030dbe 0x158c111831f09a1 0xc2bd85ed09ce 0x10ca024c0ad014a) (w 0xb3a032c0070612 0x12dc0be818f0046 0xc640c081230d2a 0x12dc01c827880d3))) (q (q (w 0x61c0c2809f0926 0x19418c80690026 0x2bc1a880030302 0x1241e085830162) (w 0x13640fb822b000e 0x100c2178583001a 0x1241e0856b0032 0x44a01cc0a50006)) (q (w 0xb5418d8025030e 0xac403e87290592 0x107c2408417036a 0x3c4097840f081a) (w 0x87c02e809d0f76 0x7e4115822702b2 0x115421780390bf2 0x1014201860d07d2))))) (q (q (q (q (w 0x15ac29985d90032 0x1241e0858309da 0x3400383790006 0xd4400780ad014a) (w 0x136201cc0b1015e 0xe241c683af03fa 0x17e421682c5053e 0x101422a860d000e)) (q (w 0x12604e80a50032 0x4cc12d808b07cd 0x28c05082ed0556 0x54c04c82c30d46) (w 0x8e43a084d902ce 0x1962ec85330bb6 0x16a43fe82cb0dcd 0xc2422282a708da))) (q (q (w 0x1c006838b0d72 0x14d41a085e480d3 0xb2416587cf077a 0x1974034829f0e52) (w 0x27400687bb00ca 0x101422a83e907f6 0xd4400c840308c2 0x13b405280b1015e)) (q (w 0xe40248007015a 0x59c39440658b92 0x7c432e8069053e 0xe402485c900ca) (w 0x100c230840508aa 0x1cb201cc0a50032 0x118400685c10696 0x139c05280190806)))) (q (q (q (w 0x6605680390782 0x1bc41d780150391 0x86201cc0330f76 0x66001812b0032) (w 0x600080330831 0x66001801900b9 0x1262f583c10bf1 0xb1200cc0190e9d)) (q (w 0xcc41ed40658dfa 0xd72035c11100d3 0x1e441df407585a2 0x8c05780fc80f7) (w 0x4f40a2832d0656 0xf540af8021073a 0xc2403d822d0fce 0x85c10c80410cae))) (q (q (w 0x6400383730736 0x8600382190866 0xbc2020c2e10431 0x182c36f407b85ba) (w 0x116c040c40b00ff 0x1ec00340838592 0x182c353407b8032 0x4640a84087813a)) (q (w 0x1e3c330821701fe 0xe2c18480190656 0x226131826b000e 0xbc25a81990d29) (w 0x29405785f101f2 0xd3c1ac835302a2 0x1e3c33082170432 0x92432685a707aa))))))) (q (q (q (q (q (w 0x842c0850d0bae 0x18dc1c483990736 0x1ec1c583090032 0x14c43f4402f800e) (w 0xf8c172408b8f1e 0xe241cd808a8123 0x8fc00c800700f6 0x9543354097805e)) (q (w 0x2c405780f9073a 0x1f9c34987890122 0x18dc1c4839b012e 0x1ec1c583090032) (w 0xbe017823f000e 0x111419e819b06e1 0x1b2203dc3530d26 0x1ec2be828f0c16))) (q (q (w 0xc159409785a2 0x26601783a90042 0x4c246840b0ee5 0x2741688097075e) (w 0x9204bc5530ae6 0xebc113825f038a 0x61c306842f075a 0x101420180ef0306)) (q (w 0x1dcc32186090e62 0x5ea012c09d00b2 0x1cc4195806f065e 0x12c12b80f90c12) (w 0x4640cc817d0d2a 0x14c254853d088a 0xb4430285210b76 0x1232037c09d0752)))) (q (q (q (w 0x1bc1d780818102 0x9400983c900f6 0x1242037c31906f2 0xa3c2b2807b86a6) (w 0x193c2ad86150512 0x1be1d4809700de 0x1854144807b09c9 0x1bc27b84ff05a2)) (q (w 0x3400182490132 0xe2c184838d0042 0xe2418b839b0732 0x1be0038019005e) (w 0x1a4c24c83910739 0xb4430a84e50522 0xbc00c800d09fe 0x1e3c014849e80f7))) (q (q (w 0x1b7c37a80890116 0x29400680030126 0x2c405780f904aa 0x1bc11f807b0122) (w 0xe2c18480190736 0xbc0038389071a 0xc159802f0c52 0x1f9c01783a90042)) (q (w 0x10f2020c0410053 0x89c0ac830f039a 0x3bc02c8609004a 0x100c2178643021e) (w 0x1062012c09d0ee6 0x102c21584870072 0xb14353845b08a6 0x1c1bc856d035a))))) (q (q (q (q (w 0xc341584039813a 0x44c20b8413047a 0x19141248271004a 0x6c127812f038a) (w 0x1bc4164822b044e 0xfa422a842f0f76 0x1fc20284030c1a 0xb54166809d078a)) (q (w 0x21c16b84c5010e 0x6400683790072 0xa8c14f802f0042 0x6e02080070052) (w 0x9614784770c29 0x12441c682890c29 0x942b283cf06a6 0xea4362855b0aa6))) (q (q (w 0xc00d855f0492 0xbc0108019001a 0x10400380290546 0x6412380648037) (w 0x104014829f005e 0xea400186c50006 0x180c3024025805e 0x1eec1d6810d04ca)) (q (w 0x114c009842b090e 0xaa4164805908b6 0xa414f83a9001a 0xbc1688025013a) (w 0x181419286028073 0x92c19782d10752 0x1bc04083ac80df 0xf4c1c6837f0072)))) (q (q (q (w 0xbc00c800d000e 0xe601280410052 0xcec192837f07a5 0x20c125824f0b7e) (w 0xa7c00c800d0072 0x6c02080070052 0xbc1688025013a 0xa7c0068025010e)) (q (w 0xd8c032401b8052 0x6c27a878b053e 0xa401780190006 0x8400182b30082) (w 0x15ba00dc02f0752 0x131a010c01b0042 0x9600d802f05ae 0xe3403c81c50a45))) (q (q (w 0x1bc400b83890066 0x108c163829f0832 0x1b1c37e80650126 0x340038379007e) (w 0x166404e802f0032 0xc2ab85850ffe 0x8400d802f0752 0xc2ab4017804a)) (w 0x258036 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,389297484450782980684600217586529690861574),(1,1499314),(2,8412526041763293757582),(3,242),(4,9335173999321289203885),(5,1581239),(6,1458209),(9,1425454),(11,120958225145887),(12,2064562),(13,11946090575),(14,138551350272031),(15,134156727894237),(16,11946090560),(18,11946090550),(19,12416622766),(22,9740205157030922625030),(23,1458296),(24,1121528812326486185),(26,1950157048700657686),(27,1121528813870252205),(29,8412548558112096051354),(30,11812593834),(33,1139547056844841104),(34,164715609380834053906844411840907626881046),(36,16913465464),(41,34155069282441684479819793),(45,96768768483467),(46,1491030),(51,2064408),(52,36574175471421784959795225),(53,36574175471421784959868953),(54,1396209346664513558),(56,708186330525489717430808944659),(58,36574286124867380379582496),(59,12617969311017995788313),(60,34456821063449881121734662),(66,11437413719096663924786),(84,123615100178952994481725446),(85,4206235996806088712202),(94,120956816359564),(100,702614320642777113),(104,79167052046361),(110,10469777441),(111,105563586428961),(113,138554572120142),(114,6510092321),(120,26296202859679909463449626),(122,12987052816778924843040),(123,2064462),(143,1085495067505189009),(147,819750800968704134),(149,16912924726),(154,103375628089502813068115986),(161,255044967790932804961032200217),(181,11142297321521979711530),(182,1020135437826175646525613670425),(184,14206428078128464511811598),(196,8855473062466562695215),(216,8855504605810728960144),(262,75264044855604722401665196),(274,34155991763778151293124625),(284,22951780374),(289,139104932995265),(290,1026926829993549984),(294,3579060206902842753046),(297,12027736546106405347334),(304,14027382927),(310,9298023790046486437952),(313,279803768576604364068803043350),(315,15237447501882203758617),(317,279794095952431733781381242905),(318,139104395567249),(321,12322861933837510909966),(325,1026919682631073959),(330,1139543208419590174),(332,14508844000472858901004305),(345,136352328237113),(353,12618009843415447429145),(378,125359158263965),(387,1572897),(388,1884387),(393,16175112400),(404,72846193157825370428661928),(410,127558852821201),(411,13282160193960348811304),(422,1121524415823814868),(424,138548264124550),(432,710614156725252678529719926816),(445,139104529850546),(459,16980533429),(462,11946803372),(464,125356406571176),(467,126456722677824),(472,12953444525),(493,4464580488031405129753),(494,14499438098204019736582),(500,3449143),(502,3514655),(503,3547439),(505,2064480),(509,3449113),(510,3514649),(513,3383583),(516,1116998272918749241),(517,3547423),(518,14499591230488700059682),(520,3187015),(522,3481903),(524,10551929453568162258958),(526,2810191),(529,3383607),(530,126449676247070),(533,3547447),(539,3547457),(540,8560329705972183711912),(541,16617236399593237087901235419493253126),(545,123314123386407213708361757),(546,124806650757288),(549,3481935),(550,3514703),(551,3187027),(553,3383639),(554,3449175),(556,3514711),(564,3579064710499651502097),(567,3481959),(570,1026919683100868776),(572,864790096045736000),(590,127558852821209),(604,10551893412126692392977),(606,16926990787607296603275286),(607,1085494517749383337),(621,12886179873),(632,139104932823221),(641,139104597344456),(648,133053122248874),(650,819754099772031030),(654,1139544312495120556),(666,1135006073687965820),(668,132506990485680),(672,9335169527061635563692),(675,16926990841650492131713038),(720,1139547611231813804),(751,1490967),(754,1135033558256771143),(765,12322934001327489499206),(774,3449209),(775,8412526042313250930856),(778,36574286124865180886564896),(781,1292586425275514912),(784,2031705),(787,1179681),(792,133602676392070),(794,139104596893867),(797,3514721),(804,26599578080260235488083990),(806,139103523545288),(808,29319698144468883111936022),(809,14315123807345938333762),(810,139103053291664),(811,2072805),(813,1139547611231617208),(821,1085494517078286505),(822,26599578080260235488075790),(824,8486322008206566809616),(825,1094500065522024602),(826,14508844000472858901004302),(830,3481969),(833,417835),(835,1116998822675251360),(838,13872496542762075086873),(841,139104395952301),(843,1085497268072161446),(844,86441110935733452277014553),(845,96218744242310),(849,12986944727638752886809),(850,136905573990569),(852,10551929440923711389721),(854,14508844018487257410486286),(855,16926990841650492131688462),(857,36573216146123571549315086),(865,16926990841650492131721238),(866,1116992769119412278),(867,15201256648396795215928),(869,26599578080272879938953242),(876,1035894441594265655),(879,10551929453568162258970),(881,1121523315976634537),(883,12987016787981637378080),(885,9335174031210750705864),(888,11437373169657520209951),(896,16308715667),(897,710650428004830577800832614425),(899,132504104468625),(903,1103514961828012178),(904,6714966154390892969998),(905,69519949702081959495467022),(908,132504104665261),(911,1035927976296177703),(916,12617969311018801094687),(920,26296202859679909463449614),(921,105557411618831),(924,11812593837),(926,11745468570),(929,139104933011692),(930,139104597442732),(932,792729753027223687),(935,2064414),(943,136902151110825),(951,106115221545133),(953,10551893420373096783894),(957,1116998822675218605),(981,95669055742099),(984,1035927975088218151),(986,26296534923593984359268377),(987,9150620988537844391975),(988,12322780866295170981919),(989,11437373169657520111647),(1001,139104933011676),(1003,96218878451854),(1004,55009334778163521982234638),(1005,86441406191725022686732313),(1007,8892357563211104788625),(1009,139104597418157),(1013,9150404794861318774800),(1022,16913399920),(1025,1026919682966642856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2036929,get4 s2036929 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2036929 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x87c019801500f1 0x106436f87bb0de2 0x10dc205842b044e 0x166427080f508d6) (w 0xbec01281f90b0a 0xde4010801705ce 0xbc00c800d000e 0x3600d84fb0036)) (q (w 0xe82001c00300ba 0x32426540158cae 0x6643a4401781ba 0x6e0d9839c8033) (w 0x8606884b90951 0x1b1a012c19b0651 0xa3c07140298846 0xc2017c36906ca))) (q (q (w 0x6cc00140318336 0xfe0d584be8073 0xa020c2510269 0x10441fb4065842a) (w 0x71c015808d04a6 0xfec05080a3055e 0x314359840500fa 0xfec051402b85ae)) (q (w 0x31401584050022 0x7f416b80950a8e 0x86c0dc82448057 0x6e4001406f8432) (w 0x196c2c04079800e 0x118418080f50596 0x1064398840303e2 0xa2c3a4863080f7)))) (q (q (q (w 0x5f4001800700f2 0x160202dc05b0fae 0x134284407d8fa6 0x6040b2407f8962) (w 0x6f400140818456 0xf6c2e34083800e 0xb1a043c55b0996 0x1da044c24f05a2)) (q (w 0xce419a407785ae 0x18c1824037806e 0xb4c13940638146 0x13dc2618573060e) (w 0x600080c08117 0xf2046c0e50995 0x18542ad406580ca 0x1d142b2838d0526))) (q (q (w 0x31c11681f10016 0x93c38940918462 0x127c048866b0cda 0x8342a386c50ad2) (w 0x1740d987d90cae 0x8b40f88231018e 0xcac21240918016 0x76c2148459058e)) (q (w 0x24428684f505ae 0x1d2401187110fb2 0x19cc0d98631028a 0x12c0bb80650432) (w 0x53c11880c703e2 0xec4106805d007a 0x2c2ef822d0cae 0x8541bd80148047))))) (q (q (q (q (w 0xee32b803b027a 0xf401d802302f9 0x155a011c22d0762 0x5201dc49f009e) (w 0x67c0cb81910a3a 0x1dea011c0070046 0x2c31a815b0726 0x8c40048686807b)) (q (w 0x26082800b045e 0xf543e981b10ef5 0x3aa032c0ff0016 0x1c640d180650176) (w 0x86c0048023045a 0x1f4a004c007007a 0x3fc082821105be 0x1c01e80090436))) (q (q (w 0x90c2d080098016 0x1d7c0d48654807b 0x14441228009002a 0xe7c32b803d0016) (w 0x19612180090e8a 0xe72048c7ab0e1d 0x144404880090046 0xf403283d309e2)) (q (w 0x19600480230016 0x24635686830d5d 0x12d433880690959 0x1fe03f804d092a) (w 0x2443db81110db1 0x1412048c07f0cea 0x13d4284850d00d6 0x7c43dd406b8976)))) (q (q (q (w 0x1014116811107d2 0x24406281810312 0x1fe005806b00fe 0x10140a483e900d9) (w 0x1b608880c502e2 0x8bc048c0270d0d 0x194011800b0127 0x131c3d88068812f)) (q (w 0x168c2ab859f0b4e 0x2660e9874480d3 0x26e0118009073a 0x16fc2e18331010d) (w 0x1a2043c5c70e3e 0x8b40f886af00b2 0x2c035807f0352 0x1594139806880ff))) (q (q (w 0x31c31081b300fe 0x2404d8015012e 0x4c03585df010e 0x2c02e80650046) (w 0x1a60118009073a 0x5aa035c00b0bbd 0xf740a483f1005a 0x294019804d0436)) (q (w 0x4427f84bd00da 0xb1c162807304b6 0xff422c80a10146 0x7742138429082a) (w 0x16242ad84cb03fa 0x171c38f85bf0a42 0x188404b8013018e 0x8c005805d00ca)))))) (q (q (q (q (q (w 0x110c180402d80d6 0x12f421480a90c76 0x154270833303ba 0x1b407483db03fa) (w 0x169c2c2851b0b36 0x13ec3d884a50b3e 0x188404b8013018e 0x8c005805d00ca)) (q (w 0x5ba02ac02d00d6 0x10541fe863b00c6 0x7f40ee84270852 0x18e088806d052a) (w 0x18ec05180610609 0x7f40ee842907fa 0x444031804d052a 0x134015866c80c3))) (q (q (w 0x2cc03085050bc6 0x2402a805f01d6 0x25c0348013018e 0x2c02e80650c42) (w 0xae016806b0046 0x1640fe801b0d5d 0x6e00985050bc6 0x1a640ee81fd0529)) (q (w 0xb1c22d840b0856 0xac00d8111049e 0x1a400980c70012 0x1740328621012e) (w 0x6e03580230016 0x12ec0368059098d 0x4c063801b099e 0x6e0358023012e)))) (q (q (q (w 0x4c27a81430aad 0xb4011805d0c42 0x6c2b084c100ca 0x2642a0401b8016) (w 0x2c2ab402b873a 0x9fc182855a805b 0x154141855a80ab 0x101c201844b08c2)) (q (w 0x177c27a84b90cda 0x19402e86c5018e 0x2c29b80510982 0x127c049802d0046) (w 0x14603280230016 0x1a1c38383970055 0x8c00580650012 0xfc00a402b80a2))) (q (q (w 0xc141168289004e 0x100c2b28461035e 0x177c27a877304e6 0x14401580c70ab6) (w 0x1743628537005a 0x19400480230016 0x92c19540278036 0x76c2148459058e)) (q (w 0x4f40a2839d0366 0xae0d4822d03e2 0xac00a8397000d 0x6c01386210bbe) (w 0x2c02e802300ca 0x8c02140098012 0x242004c0650012 0x2411780650016))))) (q (q (q (q (w 0x108c1fc40098046 0x16c0cc84788017 0x13c00984a10fae 0x154c03d804b0e66) (w 0xc2c181b3037a 0x15dc27b83c100f2 0x110a00ac56f0af6 0x15c05f80a9049a)) (q (w 0x29c02080a88037 0x9e168807c8047 0x9f43ef84bf08e9 0x15f42508289074e) (w 0x1b9c23483050c92 0x100c22a84610046 0x15dc2b68517080a 0x1062011c56f0ae2))) (q (q (w 0x9c01186df0036 0x9342218653089e 0xc0de8553013a 0x9b417482ed00f2) (w 0xde42b7801505ce 0x145c26f84f709b6 0x15cc2b885750ada 0x1d3c3f186ea802b)) (q (w 0xe4c00f87d28037 0x8e1a6849c803f 0x10a422c82c300cd 0x8c1dd81f10de2) (w 0x6cc1c2829f0546 0x4ac02e874f07e6 0x8e00181bd003e 0x8b2013c08b0add)))) (q (q (q (w 0x89401384a50346 0x354169827b04e6 0x10e419783b500ce 0x2741f981b30026) (w 0xc23a812b0e9e 0x2f2013c31700f2 0x5412482f5008e 0x561de876f067e)) (q (w 0x1cf2015c3b1041d 0x540fb80f1014a 0x23c03380d50056 0x4ac1f9874f0366) (w 0xdc3fe8027072a 0x8c371831708ea 0x6f402e8079003e 0xd4200ac003037e))) (q (q (w 0x5fc39e81230162 0xecc24e40278296 0x106200ac023002a 0x9c1d8804b003a) (w 0xbac21d401d8e9e 0x9742cd851b0b52 0x1a6435183050066 0x151c05080a30d52)) (q (w 0x49c033800f01aa 0x4f4222801d0026 0x8e4163824b0656 0xff41f684590c76) (w 0x4ac04e86f10852 0x6cc03c874f07e6 0x3e0f8805d0006 0x4f419582630a05))))))) (q (q (q (q (q (q (w 0x3c01e83b9041e 0x6f40df80790772 0xc00a83810622 0xc44281400f8596) (w 0x60433e802e8047 0x52c00e8179080e 0x3da00ec7fd07e6 0x4c03380d504e6)) (q (w 0x4ac3fe809d003a 0x111400d802307e6 0xc8c1a08339067e 0x1e4165800f065e) (w 0xc440de805d037e 0x3e00180150702 0xad400ec0b70155 0x30439483010066))) (q (q (w 0x35416985470142 0xff41f684590c76 0x274378842900ce 0x6c01183f30256) (w 0x1a940f8833f088a 0xde400783bb076e 0x6f402e81b300f2 0xc00a83810622)) (q (w 0x17941e085dc801f 0x4a00ac0f7049e 0xa3c3fe87730062 0x116c20586510512) (w 0x354033401b858e 0x19a013c3f30047 0x9c00d802b85a6 0x1d3c095809d07e6)))) (q (q (q (w 0xc2400f801501ee 0xc0de805d001e 0x17401583f28037 0xc24001801f037a) (w 0x1cf423a4027801e 0x1ff43b983130026 0xa2414780a50816 0xb1c32886cb08b6)) (q (w 0x4ac04e83f3004e 0x7c00a80f70e9e 0x174007830900f2 0x8c00d8003037a) (w 0xc2400f874f07e6 0x64c002400f801e 0xe2400340058332 0x6e0de8006802b))) (q (q (w 0x1a00fc701000d 0x19cc00340238e86 0xae1bc8006804f 0x1a016c06f000d) (w 0x1fac2504007801e 0x7c34d821a801f 0x2e00580a0803f 0x186a017c0090ad5)) (q (w 0xb2018c7db05a6 0x6cc042402d81d2 0x204217800d0846 0x360eb85730812) (w 0x4440b7804d09ed 0x10341d58473066e 0xfbc30685750a2e 0x7e40fd800f03ea))))) (q (q (q (q (w 0x3d403a846b08c6 0x4c0a9800d05a2 0x1a5c3db400d83ae 0x143404e8299021a) (w 0xf441c6800d096a 0x200c0b080df0026 0x6040d381a5032a 0x3fc08281d706be)) (q (w 0xbec1738355020e 0x75c02e853904b2 0x1a4c083864d06aa 0x13fa006c3550046) (w 0x173a007c01701ba 0x40c32b85350782 0x76a00bc1070212 0x5c30740238072))) (q (q (w 0x9e00b8026806f 0x16a012c0170049 0x5c0024039802e 0x5e00b802c800b) (w 0xb600483c10b29 0x19ac25f826102f9 0x9400680370232 0xf0400180790b2a)) (q (w 0xc1c02c86ae801b 0x1c27c82b30bbe 0x3400980030366 0x163401681d70b0a) (w 0xcbc08f84a2801b 0xa0418e804f0512 0x115c225846f050e 0x8dc11a809d0472)))) (q (q (q (w 0x342c585870476 0x8dc3dc84f8805b 0x4441908471089a 0x162c11a823b0a76) (w 0xb427c400d801a 0x342c2402d8b0a 0x1dc262400d805a 0x17ea016c587046a)) (q (w 0x8d42c4802d083a 0x1614006858f046e 0x1552006c0070b26 0x8a006c00d0106) (w 0x34022402387d2 0x60068000805b 0xe3423580350029 0x5606a8030801b))) (q (q (w 0x1c416380110001 0xff41f684590146 0x604a86f10852 0x460fe80950d85) (w 0x5a018c2890e05 0x1d200bc627015a 0x1882006c301001a 0xc400a4035800e)) (q (w 0xa7c13b40158fb6 0x36180800d08c2 0x1944229828902d9 0x154a018c24f0112) (w 0x1ce428a402f805e 0xea01bc0250cd6 0x92c336804b0072 0x540098025006e)))))) (q (q (q (q (w 0xf14017855700ba 0x160028038802b 0x31424f80130096 0x15741b08053005a) (w 0xc400a8560804b 0xbc15980250aca 0x1e400183c50012 0x15a427a85570256)) (q (w 0x177c02e802b006a 0x2d400540158106 0x1ed407881db0002 0x240d982b30b02) (w 0x17429780490006 0x1a3415b801c8003 0x116424380a10586 0xcc214842307fa))) (q (q (w 0x6cc00886af03b6 0x40fe800d0006 0x177c02e802b006a 0x76a000c0150106) (w 0x1d3c17381b30052 0x14340fe800d0006 0x17401a80150002 0x8a000c0830bbe)) (q (w 0x1e4002400b83fa 0x10643b9804b0026 0x166400584050042 0x42ad85c709fe) (w 0x6041805d0bbe 0x41838017001d 0x9c00c801e8003 0x1640278013092a)))) (q (w 0x177c07886af014a 0x6cc00d84c10566 0x23426484bb0006 0x426380010986) (w 0xc00480668007 0x70002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h61 h76 h93 h94 h95 h97 h109 h111 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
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
  have good : Claims4 f s2036929 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1421,Z3449,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z446 65),(R (R Z1979 u47 47) u55 55),Z3847,(R u65 Z446 65)⟩,⟨(R u82 Z907 82),(R (R Z2458 u47 47) u64 64),(R Z3973 u79 79),(R u82 Z907 82)⟩,⟨Z1182,Z2947,Z4077,Z1182⟩⟩,⟨⟨(R u65 Z126 65),Z1514,Z3560,(R u65 Z126 65)⟩,⟨Z588,(R Z2089 u45 45),Z3903,Z588⟩,⟨Z961,(R (R Z2620 u55 55) u59 59),(R Z3999 u112 112),Z961⟩,⟨Z1218,Z3013,(R (R Z4109 u103 103) u117 117),Z1218⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z3639,(R u65 Z237 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2160 98),(R Z3923 u76 76),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),Z2682,(R Z4025 u112 112),(R u82 Z1007 82)⟩,⟨Z1285,(R u63 (R u61 Z3126 61) 63),(R (R Z4136 u112 112) u117 117),Z1285⟩⟩,⟨⟨Z360,(R u98 Z1826 98),Z3758,Z360⟩,⟨Z793,(R u109 Z2309 109),(R Z3949 u103 103),Z793⟩,⟨(R u82 Z1114 82),Z2878,Z4044,(R u82 Z1114 82)⟩,⟨Z1369,Z3324,Z4155,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1429,Z3465,(R u65 Z29 65)⟩,⟨(R u65 Z452 65),Z2011,Z3860,(R u65 Z452 65)⟩,⟨(R u82 Z914 82),(R (R Z2537 u97 97) u117 117),(R Z3977 u79 79),(R u82 Z914 82)⟩,⟨Z1192,(R (R Z2961 u123 123) u125 125),(R Z4085 u112 112),Z1192⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1630 u31 31) u64 64),Z3578,(R u65 Z130 65)⟩,⟨Z620,(R u34 Z2119 34),(R Z3909 u112 112),Z620⟩,⟨Z966,(R Z2643 u119 119),Z4010,Z966⟩,⟨Z1225,Z3071,(R Z4113 u103 103),Z1225⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3683,(R Z298 u66 66)⟩,⟨Z778,(R (R Z2196 u47 47) u59 59),(R (R Z3929 u76 76) u107 107),Z778⟩,⟨Z1023,Z2696,(R Z4029 u117 117),Z1023⟩,⟨(R u18 Z1297 18),(R u61 Z3184 61),(R Z4140 u112 112),(R u18 Z1297 18)⟩⟩,⟨⟨Z400,(R u98 Z1837 98),Z3763,Z400⟩,⟨Z817,Z2342,Z3958,Z817⟩,⟨Z1135,(R (R Z2884 u55 55) u64 64),Z4048,Z1135⟩,⟨(R (R Z1389 u95 95) u123 123),Z3333,(R Z4159 u117 117),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1444 u76 76),Z3493,(R u1 Z92 1)⟩,⟨Z512,Z2020,Z3868,Z512⟩,⟨Z935,(R u98 (R u82 Z2577 82) 98),Z3981,Z935⟩,⟨Z1210,Z2990,Z4097,Z1210⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3616,(R u1 Z199 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u34 Z2131 34),Z3914,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u18 Z972 18),Z2652,Z4014,(R u18 Z972 18)⟩,⟨Z1231,(R (R Z3096 u59 59) u64 64),(R (R Z4119 u107 107) u117 117),Z1231⟩⟩,⟨⟨Z310,Z1764,Z3706,Z310⟩,⟨Z782,Z2229,(R (R Z3935 u76 76) u117 117),Z782⟩,⟨(R Z1072 u117 117),Z2755,Z4033,(R Z1072 u117 117)⟩,⟨(R u82 Z1316 82),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4146,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1905,Z3791,(R u1 Z411 1)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2354 u45 45),(R Z3962 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2907 u119 119) u128 128),(R Z4068 u107 107),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1394,Z3352,Z4163,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z3505,(R u1 Z102 1)⟩,⟨Z522,Z2053,(R Z3897 u79 79),Z522⟩,⟨Z950,Z2594,Z3988,Z950⟩,⟨Z1214,Z2997,(R (R Z4105 u103 103) u112 112),Z1214⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R u1 Z1668 1) 34),Z3620,(R u1 Z213 1)⟩,⟨Z679,(R u98 Z2145 98),(R Z3918 u76 76),Z679⟩,⟨(R u18 Z985 18),Z2678,Z4019,(R u18 Z985 18)⟩,⟨(R u93 Z1268 93),(R (R Z3119 u123 123) u128 128),(R Z4123 u107 107),(R u93 Z1268 93)⟩⟩,⟨⟨Z320,Z1799,Z3722,Z320⟩,⟨Z786,Z2242,(R Z3939 u76 76),Z786⟩,⟨(R u18 Z1087 18),Z2799,(R Z4039 u107 107),(R u18 Z1087 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3317,Z4151,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1943 98),Z3830,(R u1 Z423 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2364 109),(R Z3967 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2912,Z4073,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1401,Z3432,Z4167,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1424,Z3460,(R u65 Z24 65)⟩,⟨(R u65 Z447 65),(R (R Z1982 u47 47) u55 55),Z3848,(R u65 Z447 65)⟩,⟨(R u82 Z909 82),(R (R Z2459 u47 47) u64 64),(R Z3974 u79 79),(R u82 Z909 82)⟩,⟨Z1184,Z2948,Z4078,Z1184⟩⟩,⟨⟨(R u65 Z127 65),Z1516,Z3572,(R u65 Z127 65)⟩,⟨Z590,(R u109 Z2096 109),Z3904,Z590⟩,⟨Z962,Z2624,(R Z4000 u112 112),Z962⟩,⟨Z1222,Z3015,(R Z4110 u103 103),Z1222⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1737 98),Z3641,(R u65 Z239 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2191 u47 47) u59 59),(R Z3925 u76 76),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2690,Z4026,(R u82 Z1009 82)⟩,⟨Z1288,(R u63 (R u61 Z3135 61) 63),(R Z4137 u112 112),Z1288⟩⟩,⟨⟨Z372,(R u98 Z1827 98),Z3760,Z372⟩,⟨Z795,(R u111 (R u109 Z2315 109) 111),(R Z3950 u107 107),Z795⟩,⟨(R u82 Z1115 82),(R (R Z2880 u55 55) u64 64),(R Z4045 u117 117),(R u82 Z1115 82)⟩,⟨Z1370,Z3325,Z4156,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1433,Z3467,(R u65 Z31 65)⟩,⟨Z471,Z2013,Z3861,Z471⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2539 u97 97) u117 117),(R Z3978 u79 79),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1197,(R (R Z2964 u123 123) u125 125),Z4091,Z1197⟩⟩,⟨⟨Z159,(R (R Z1631 u31 31) u64 64),Z3579,Z159⟩,⟨(R (R Z643 u29 29) u45 45),(R u34 Z2122 34),Z3911,(R (R Z643 u29 29) u45 45)⟩,⟨Z967,(R (R Z2645 u119 119) u123 123),Z4011,Z967⟩,⟨Z1226,(R (R Z3092 u59 59) u64 64),(R (R Z4115 u107 107) u112 112),Z1226⟩⟩,⟨⟨Z300,Z1746,Z3684,Z300⟩,⟨Z779,Z2223,(R (R Z3931 u76 76) u112 112),Z779⟩,⟨(R u93 Z1051 93),Z2699,Z4030,(R u93 Z1051 93)⟩,⟨(R u18 Z1299 18),Z3197,Z4142,(R u18 Z1299 18)⟩⟩,⟨⟨Z404,(R u98 Z1839 98),Z3764,Z404⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z2343,Z3959,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2897,Z4049,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3335,(R Z4160 u117 117),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1446 u76 76),Z3495,(R u1 Z99 1)⟩,⟨Z513,Z2021,Z3881,Z513⟩,⟨Z940,(R u98 (R u82 Z2583 82) 98),Z3982,Z940⟩,⟨Z1211,Z2992,Z4099,Z1211⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1657 u95 95) u128 128),Z3617,(R u1 Z205 1)⟩,⟨Z671,(R u34 Z2134 34),Z3915,Z671⟩,⟨(R u18 Z973 18),Z2655,Z4015,(R u18 Z973 18)⟩,⟨Z1235,Z3111,(R Z4120 u107 107),Z1235⟩⟩,⟨⟨Z315,Z1769,Z3716,Z315⟩,⟨Z783,Z2230,(R Z3936 u76 76),Z783⟩,⟨Z1076,Z2793,Z4035,Z1076⟩,⟨(R u82 Z1323 82),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4147,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z415 1),(R u34 Z1912 34),Z3794,(R u1 Z415 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2361 109),(R Z3963 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1156,(R (R Z2909 u119 119) u128 128),(R Z4070 u112 112),Z1156⟩,⟨Z1395,Z3378,Z4164,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z3540,(R u1 Z104 1)⟩,⟨Z530,Z2056,Z3899,Z530⟩,⟨Z951,Z2604,(R Z3993 u103 103),Z951⟩,⟨Z1215,Z2998,(R Z4106 u103 103),Z1215⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1669 1) 34),Z3632,(R u65 Z221 65)⟩,⟨Z701,(R u98 Z2151 98),(R (R Z3919 u76 76) u79 79),Z701⟩,⟨(R u82 Z997 82),Z2679,Z4020,(R u82 Z997 82)⟩,⟨(R u93 Z1273 93),(R (R Z3120 u123 123) u128 128),(R Z4133 u112 112),(R u93 Z1273 93)⟩⟩,⟨⟨Z329,(R u34 Z1803 34),Z3724,Z329⟩,⟨Z787,(R (R (R Z2271 u76 76) u107 107) u112 112),(R Z3940 u79 79),Z787⟩,⟨(R u82 Z1103 82),(R Z2802 u117 117),(R Z4041 u112 112),(R u82 Z1103 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3318,Z4152,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1948 98),Z3831,(R u1 Z424 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2365 109),(R (R Z3969 u79 79) u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u61 Z2919 61),(R Z4074 u117 117),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1403,Z3434,Z1403,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1425,Z3463,(R u65 Z26 65)⟩,⟨(R u65 Z449 65),(R (R Z1983 u47 47) u55 55),Z3854,(R u65 Z449 65)⟩,⟨(R u82 Z910 82),(R (R Z2460 u47 47) u64 64),(R Z3975 u79 79),(R u82 Z910 82)⟩,⟨Z1190,(R (R Z2959 u123 123) u125 125),(R Z4079 u103 103),Z1190⟩⟩,⟨⟨(R u65 Z128 65),Z1606,Z3575,(R u65 Z128 65)⟩,⟨Z618,(R u109 Z2109 109),(R Z3906 u103 103),Z618⟩,⟨Z963,(R (R Z2641 u119 119) u123 123),(R Z4007 u117 117),Z963⟩,⟨Z1223,Z3016,(R Z4111 u103 103),Z1223⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z1739 98),Z3642,(R Z272 u2 2)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2193 u47 47) u59 59),(R Z3926 u76 76),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2691,Z4027,(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),Z3177,(R Z4138 u112 112),(R u18 Z1293 18)⟩⟩,⟨⟨Z377,(R u98 Z1828 98),Z3761,Z377⟩,⟨Z796,(R (R u109 Z2327 109) u125 125),(R Z3952 u112 112),Z796⟩,⟨(R Z1126 u94 94),(R (R Z2881 u55 55) u64 64),Z4046,(R Z1126 u94 94)⟩,⟨Z1375,Z3327,Z4157,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1438,Z3488,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z484 u2 2),Z2016,Z3864,(R Z484 u2 2)⟩,⟨Z917,(R u34 (R u18 Z2557 18) 34),(R Z3979 u79 79),Z917⟩,⟨Z1200,Z2965,(R Z4093 u117 117),Z1200⟩⟩,⟨⟨(R Z164 u2 2),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3613,(R Z164 u2 2)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u34 Z2125 34),Z3912,(R u109 (R u93 Z654 93) 109)⟩,⟨Z970,(R (R Z2646 u119 119) u123 123),Z4012,Z970⟩,⟨Z1227,(R (R Z3093 u59 59) u64 64),(R Z4117 u107 107),Z1227⟩⟩,⟨⟨Z308,Z1751,Z3686,Z308⟩,⟨Z780,Z2226,(R Z3933 u76 76),Z780⟩,⟨(R u93 Z1057 93),(R u61 Z2717 61),Z4031,(R u93 Z1057 93)⟩,⟨(R u18 Z1306 18),Z3220,(R Z4143 u117 117),(R u18 Z1306 18)⟩⟩,⟨⟨Z405,Z1850,Z3787,Z405⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z2344,Z3960,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2898,Z4065,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3337,(R Z4161 u117 117),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u93 Z1490 93),Z3496,(R u1 Z100 1)⟩,⟨Z518,Z2025,(R Z3895 u76 76),Z518⟩,⟨Z948,(R u98 (R u82 Z2586 82) 98),Z3984,Z948⟩,⟨Z1212,Z2994,Z4101,Z1212⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1663 1) 34),Z3618,(R u1 Z207 1)⟩,⟨Z677,(R u34 Z2135 34),Z3916,Z677⟩,⟨(R u18 Z982 18),Z2664,Z4016,(R u18 Z982 18)⟩,⟨(R Z1260 u29 29),Z3112,(R Z4121 u107 107),(R Z1260 u29 29)⟩⟩,⟨⟨Z317,Z1782,Z3719,Z317⟩,⟨Z784,Z2231,(R Z3937 u76 76),Z784⟩,⟨(R u18 Z1081 18),Z2794,Z4036,(R u18 Z1081 18)⟩,⟨(R u82 Z1329 82),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4148,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1937 98),Z3823,(R u1 Z417 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2362 109),(R Z3964 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1158,(R (R Z2910 u119 119) u128 128),Z4071,Z1158⟩,⟨Z1398,Z3399,Z4165,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u93 Z1499 93) u95 95) u125 125),Z3543,(R u65 Z116 65)⟩,⟨Z531,(R (R Z2059 u103 103) u112 112),Z3900,Z531⟩,⟨Z952,(R (R Z2615 u55 55) u59 59),(R Z3994 u103 103),Z952⟩,⟨Z1216,Z3003,(R Z4107 u103 103),Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R Z1729 u2 2) 34),Z3633,(R u65 Z231 65)⟩,⟨(R Z722 u94 94),(R u98 Z2154 98),(R Z3921 u76 76),(R Z722 u94 94)⟩,⟨(R u82 Z998 82),Z2680,(R Z4022 u103 103),(R u82 Z998 82)⟩,⟨(R u93 Z1274 93),(R (R Z3122 u123 123) u128 128),(R Z4134 u112 112),(R u93 Z1274 93)⟩⟩,⟨⟨Z332,(R u34 Z1812 34),Z3745,Z332⟩,⟨Z790,(R u111 (R u109 Z2303 109) 111),Z3943,Z790⟩,⟨(R u82 Z1108 82),(R Z2804 u117 117),Z4042,(R u82 Z1108 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3319,(R Z4153 u117 117),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1950 98),Z3832,(R u1 Z426 1)⟩,⟨(R u82 Z901 82),Z2375,(R (R Z3970 u79 79) u107 107),(R u82 Z901 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2922,Z4075,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1404,Z3437,Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1427,Z3464,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R (R Z1984 u47 47) u55 55),Z3858,(R u65 Z450 65)⟩,⟨(R u82 Z912 82),Z2488,(R (R Z3976 u79 79) u117 117),(R u82 Z912 82)⟩,⟨Z1191,(R (R Z2960 u123 123) u125 125),(R Z4081 u107 107),Z1191⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1629 u31 31) u64 64),Z3577,(R u65 Z129 65)⟩,⟨Z619,Z2117,(R Z3907 u107 107),Z619⟩,⟨Z964,(R (R Z2642 u119 119) u123 123),(R Z4008 u117 117),Z964⟩,⟨Z1224,Z3017,(R Z4112 u103 103),Z1224⟩⟩,⟨⟨Z293,(R u98 Z1742 98),Z3680,Z293⟩,⟨Z777,(R (R Z2195 u47 47) u59 59),(R (R Z3928 u76 76) u103 103),Z777⟩,⟨(R u82 Z1012 82),Z2692,Z4028,(R u82 Z1012 82)⟩,⟨(R u18 Z1296 18),(R u61 Z3183 61),(R Z4139 u112 112),(R u18 Z1296 18)⟩⟩,⟨⟨Z378,(R u98 Z1836 98),Z3762,Z378⟩,⟨Z797,Z2329,(R Z3956 u117 117),Z797⟩,⟨Z1129,(R (R Z2883 u55 55) u64 64),Z4047,Z1129⟩,⟨Z1381,Z3328,(R Z4158 u117 117),Z1381⟩⟩⟩,⟨⟨⟨Z88,(R Z1441 u76 76),Z3489,Z88⟩,⟨(R (R Z509 u66 66) u76 76),Z2019,Z3866,(R (R Z509 u66 66) u76 76)⟩,⟨Z922,(R u34 (R u18 Z2561 18) 34),(R Z3980 u79 79),Z922⟩,⟨Z1202,Z2966,Z4095,Z1202⟩⟩,⟨⟨Z186,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3614,Z186⟩,⟨(R u109 (R u93 Z663 93) 109),(R u34 Z2126 34),(R Z3913 u117 117),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u18 Z971 18),Z2647,Z4013,(R u18 Z971 18)⟩,⟨Z1228,(R (R Z3094 u59 59) u64 64),(R Z4118 u107 107),Z1228⟩⟩,⟨⟨Z309,Z1763,Z3697,Z309⟩,⟨Z781,Z2228,(R Z3934 u76 76),Z781⟩,⟨(R u93 Z1063 93),Z2753,Z4032,(R u93 Z1063 93)⟩,⟨(R u18 Z1308 18),(R (R Z3224 u125 125) u128 128),(R Z4144 u117 117),(R u18 Z1308 18)⟩⟩,⟨⟨Z406,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3789,Z406⟩,⟨(R u18 (R u1 Z833 1) 18),Z2345,(R Z3961 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2906 u119 119) u128 128),(R Z4067 u103 103),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3339,Z4162,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z3500,(R u1 Z101 1)⟩,⟨Z519,Z2031,Z3896,Z519⟩,⟨Z949,(R u98 (R u82 Z2587 82) 98),Z3987,Z949⟩,⟨Z1213,Z2995,(R (R Z4103 u103 103) u107 107),Z1213⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R u1 Z1666 1) 34),Z3619,(R u1 Z211 1)⟩,⟨Z678,(R u34 Z2137 34),Z3917,Z678⟩,⟨(R u18 Z983 18),Z2670,Z4017,(R u18 Z983 18)⟩,⟨(R u93 Z1262 93),(R (R Z3118 u123 123) u128 128),(R Z4122 u107 107),(R u93 Z1262 93)⟩⟩,⟨⟨Z318,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3721,Z318⟩,⟨Z785,Z2233,(R Z3938 u76 76),Z785⟩,⟨(R u18 Z1082 18),Z2795,(R Z4038 u103 103),(R u18 Z1082 18)⟩,⟨Z1341,(R (R Z3228 u94 94) u125 125),Z4150,Z1341⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1942 98),Z3829,(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2363 109),(R Z3966 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1167,(R Z2911 u128 128),Z4072,Z1167⟩,⟨Z1400,Z3412,Z4166,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1512,Z3559,(R u65 Z125 65)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z2064,Z3901,(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z960,(R (R Z2616 u55 55) u59 59),(R Z3996 u107 107),Z960⟩,⟨Z1217,Z3004,(R Z4108 u103 103),Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),Z3635,(R u65 Z232 65)⟩,⟨Z735,(R u98 Z2157 98),(R Z3922 u76 76),Z735⟩,⟨(R u82 Z1000 82),Z2681,(R Z4023 u107 107),(R u82 Z1000 82)⟩,⟨(R u93 Z1280 93),(R u63 (R u61 Z3125 61) 63),(R Z4135 u112 112),(R u93 Z1280 93)⟩⟩,⟨⟨Z353,(R u34 Z1813 34),Z3756,Z353⟩,⟨Z792,(R u111 (R u109 Z2306 109) 111),Z3946,Z792⟩,⟨(R u82 Z1109 82),Z2859,Z4043,(R u82 Z1109 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3321,Z4154,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1959,Z3843,(R u65 Z443 65)⟩,⟨(R u82 Z906 82),(R (R Z2456 u47 47) u64 64),(R (R Z3972 u79 79) u112 112),(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2946,Z4076,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1413,Z3445,Z1413,Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
