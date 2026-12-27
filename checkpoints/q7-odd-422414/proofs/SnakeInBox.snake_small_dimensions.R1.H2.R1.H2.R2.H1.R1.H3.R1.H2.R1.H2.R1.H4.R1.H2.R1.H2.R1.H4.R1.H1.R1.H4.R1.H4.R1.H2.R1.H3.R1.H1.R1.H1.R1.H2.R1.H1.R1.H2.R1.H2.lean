import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2574500 : Store4 := (node (node (node (node (node (lf 90119) (lf 8265006124671624741008) (lf 8560262142083443769480) (lf 16443416757)) (node (lf 25840603750407) (lf 11879686285) (lf 8855446076609906933904) (lf 3506479)) (node (lf 30238650343447) (lf 133602945163411) (lf 15101321423) (lf 3187075)) (node (lf 990878240020267148) (lf 9150449853405433495704) (lf 16040960171) (lf 126456051843126))) (node (node (lf 11208417415) (lf 100617059360903) (lf 13758980237) (lf 16443613405)) (node (lf 113810124955783) (lf 1071953480082866318) (lf 14564352151) (lf 3522881)) (node (lf 10671546503) (lf 1098979476296319124) (lf 123709890896033) (lf 136349106503696)) (node (lf 720663361889681550) (lf 35738222026781) (lf 1941709) (lf 1687630))) (node (node (lf 1138699) (lf 12416524455) (lf 8781650092016033906830) (lf 3449251)) (node (lf 97317584773263) (lf 132503030849709) (lf 66526963769369) (lf 3539279)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 131407277777123) (lf 105563585773596)) (node (lf 53330676293663) (lf 1679561) (lf 1657386792527921232) (lf 133057014022256))) (node (node (lf 15944059559947) (lf 102815948431499) (lf 132505178595529) (lf 3440927)) (node (lf 12013707411) (lf 8855234388183685070992) (lf 136904298930329) (lf 3342697)) (node (lf 837756402579759250) (lf 106115288719513) (lf 136905372803303) (lf 133051511095326)) (node (lf 123705863954585) (lf 1646665) (lf 134706483716275) (lf 123705863954585)))) (node (node (node (lf 1204363) (lf 1482925) (lf 13893197963) (lf 1693419988130267224)) (node (lf 87420906365067) (lf 1433647) (lf 6241853525) (lf 3424567)) (node (lf 100615582834835) (lf 1089973376486105234) (lf 14966972575) (lf 83572547584016)) (node (lf 10551681742394114621454) (lf 4094124075) (lf 16040878251) (lf 113262180548666))) (node (node (lf 1122313) (lf 819750800968704134) (lf 14832738445) (lf 1933532)) (node (lf 7600842263877932630150) (lf 35737416622125) (lf 14967005335) (lf 3227973)) (node (lf 1253401) (lf 1396146674501828646) (lf 1013431976446263456) (lf 100065759117336)) (node (lf 999887088878010510) (lf 1581121) (lf 132507057627309) (lf 136353267253326))) (node (node (lf 5033385995) (lf 11879653513) (lf 53331750412361) (lf 3383707)) (node (lf 114910844690577) (lf 106114751783057) (lf 14564368537) (lf 3375457)) (node (lf 17044376608779) (lf 35737953558553) (lf 131407143526567) (lf 126454307012636)) (node (lf 35736342732817) (lf 1630279) (lf 132507191877809) (lf 35736342732817))) (node (node (lf 112710479126669) (lf 12550791339) (lf 132505178595473) (lf 3178789)) (node (lf 12013756563) (lf 1466419) (lf 53332555767837) (lf 3375473)) (node (lf 1286173) (lf 136901614297241) (lf 136904835915945) (lf 113261375242286)) (node (lf 88521223381137) (lf 5973286921) (lf 134156727894194) (lf 88521223381137)))) (node (node (node (lf 2617434119) (lf 56628540203047) (lf 7315497035) (lf 136905641238713)) (node (lf 96216999387271) (lf 1360113478899417102) (lf 14295916693) (lf 3391803)) (node (lf 10671562903) (lf 4094107701) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 1288047087694561294) (lf 3959775259) (lf 130857723052202) (lf 131953878499386))) (node (node (lf 92919001325703) (lf 3288670247) (lf 1504246261309063182) (lf 3162371)) (node (lf 1187857) (lf 62125695688721) (lf 999917878626533526) (lf 3162439)) (node (lf 88520954929301) (lf 101717107957927) (lf 16309346531) (lf 1245208)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 16175194319) (lf 1982578))) (node (node (lf 13624254603) (lf 15637749897) (lf 62128917192781) (lf 3490065)) (node (lf 7674638256168252850316) (lf 132504104607917) (lf 16711885001) (lf 3514795)) (node (lf 10404224881745549475850) (lf 66524279119897) (lf 1071984270166999206) (lf 100066161770526)) (node (lf 53328528744465) (lf 113812943986823) (lf 1085498367919587504) (lf 53328528744465))) (node (node (lf 1171471) (lf 4094009387) (lf 132506252353737) (lf 3326245)) (node (lf 99516339658901) (lf 11289920815357093109778) (lf 123709890928797) (lf 3506545)) (node (lf 121506840682651) (lf 106115288604825) (lf 132506789159081) (lf 131953073193006)) (node (lf 123705863938193) (lf 15638012103) (lf 66528306159669) (lf 123705863938193)))) (node (node (node (lf 13355786375) (lf 96218610196615) (lf 7315496973) (lf 136905573990584)) (node (lf 96217938911371) (lf 97318524477583) (lf 14832803989) (lf 3408193)) (node (lf 100615985488019) (lf 16443154611) (lf 123710025212113) (lf 1179664)) (node (lf 122606352326811) (lf 12550815898) (lf 200118431744044) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 7046832169) (lf 131405666967751) (lf 3285391)) (node (lf 97316511015053) (lf 62126769446953) (lf 122059885166742) (lf 3359055)) (node (lf 6789122479188201341064) (lf 101167352135846) (lf 1612345848116297798) (lf 136349643374616)) (node (lf 35736342749209) (lf 12953518240) (lf 1958063) (lf 136354475212896))) (node (node (lf 11476885643) (lf 32438747488267) (lf 123709085573325) (lf 3391773)) (node (lf 1812127763) (lf 132503030800529) (lf 123709622493337) (lf 3359079)) (node (lf 102814874558603) (lf 106115288719541) (lf 66528037642343) (lf 1294366)) (node (lf 106113677910173) (lf 13893165191) (lf 1990771) (lf 106113677910173))) (node (node (lf 43433863553039) (lf 7315365933) (lf 8855446076609906966728) (lf 3309867)) (node (lf 954862087519248530) (lf 102816485367955) (lf 14832803997) (lf 3424633)) (node (lf 121506572181645) (lf 7084382990303170461848) (lf 1117020816129196200) (lf 105565330604086)) (node (lf 123708011454617) (lf 14027399305) (lf 16443662549) (lf 123708011454617))))) (node (node (node (node (lf 141838208024582) (lf 160532187676712) (lf 1663051) (lf 1117027414004367540)) (node (lf 43432789794823) (lf 15906250925) (lf 16309199059) (lf 3522863)) (node (lf 30238650327059) (lf 133603213598867) (lf 15101321375) (lf 3219847)) (node (lf 990879889489035404) (lf 9150449853405299277976) (lf 15906660555) (lf 131953610063926))) (node (node (lf 13355901063) (lf 127005875364007) (lf 14832771277) (lf 16376496348)) (node (lf 113811198697607) (lf 1071953480082833550) (lf 14967054535) (lf 3547567)) (node (lf 12282224791) (lf 1499191) (lf 1013431976714764496) (lf 85772107743256)) (node (lf 8191075032088930599054) (lf 35738221977629) (lf 1941677) (lf 123159127523406))) (node (node (lf 2885804043) (lf 11342766217) (lf 1712209) (lf 3482023)) (node (lf 114909770817679) (lf 106114751783081) (lf 12691900403601361141784) (lf 3277145)) (node (lf 7969822190145161560200) (lf 1515577) (lf 131407277777063) (lf 113260167282716)) (node (lf 18143888220177) (lf 1745097) (lf 1657386792527921200) (lf 136355548954736))) (node (node (lf 24740957921293) (lf 12550774955) (lf 114912858284177) (lf 3473695)) (node (lf 10403111059) (lf 8855301943827497320592) (lf 136903761928345) (lf 3244397)) (node (lf 837756402579759242) (lf 136902151184567) (lf 132506789404873) (lf 136350046027806)) (node (lf 106113677910161) (lf 5973286983) (lf 134706483585203) (lf 106113677910161)))) (node (node (node (lf 9799024774) (lf 12081004712) (lf 113263389532298) (lf 1693419988130267192)) (node (lf 96216999387275) (lf 26941189316623) (lf 14564368595) (lf 3473719)) (node (lf 10268893331) (lf 1482805) (lf 1843297) (lf 85771570872336)) (node (lf 10551681742394114621454) (lf 4094124059) (lf 15235375275) (lf 1523770))) (node (node (lf 9740205152083657170950) (lf 1035923583082487942) (lf 15906480269) (lf 16376496348)) (node (lf 7600842271574581174410) (lf 35737416622121) (lf 14161600663) (lf 3260741)) (node (lf 48929945346069) (lf 1396146674501828630) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 999886538786652302) (lf 35738222010417) (lf 15906480301) (lf 1835104))) (node (node (lf 5033517067) (lf 15637815465) (lf 62128917192783) (lf 3326217)) (node (lf 6493974569610265067656) (lf 132504104607919) (lf 15101272265) (lf 3440993)) (node (lf 32437673631771) (lf 66524816023607) (lf 127008828350631) (lf 131951865233436)) (node (lf 53328528777233) (lf 56630151012359) (lf 132507057856689) (lf 53328528777233))) (node (node (lf 918828891648401546) (lf 11745452171) (lf 132506252353741) (lf 3227941)) (node (lf 14161240211) (lf 32439284441139) (lf 53332555702301) (lf 3441009)) (node (lf 51131384569883) (lf 106115288703129) (lf 128108608430249) (lf 1425454)) (node (lf 106113677893785) (lf 7047028745) (lf 134156727763122) (lf 106113677893785)))) (node (node (node (lf 9597689991) (lf 56628003266567) (lf 7315529805) (lf 136905641107641)) (node (lf 113809185431687) (lf 1360113478899384334) (lf 14832836821) (lf 3277117)) (node (lf 100615582834823) (lf 7852204085) (lf 1585320401054597152) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 11584825526706189451290) (lf 129757540335786) (lf 136351925076026))) (node (node (lf 110511187370119) (lf 3825541159) (lf 1504246261309030414) (lf 3187075)) (node (lf 82209907429036952849072140) (lf 62126769446957) (lf 122060287918230) (lf 3211591)) (node (lf 101715094462613) (lf 101717107957911) (lf 16242229475) (lf 123155503644696)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 16175194287) (lf 2031736))) (node (node (lf 10403045515) (lf 8560118009301034123400) (lf 62128917192777) (lf 3522833)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 14564270233) (lf 3539297)) (node (lf 87421711769739) (lf 66524816023593) (lf 1071984270166769830) (lf 102265185058846)) (node (lf 53330676293657) (lf 15503794375) (lf 1085498367919390896) (lf 53330676293657))) (node (node (lf 43431850270727) (lf 7315234859) (lf 123709085524113) (lf 3211559)) (node (lf 117108525703317) (lf 102816619602099) (lf 15101305037) (lf 3539313)) (node (lf 121506572230805) (lf 136902151184553) (lf 136904835670185) (lf 133052584837166)) (node (lf 123708011454621) (lf 13490512009) (lf 16712114419) (lf 123708011454621)))) (node (node (node (lf 10134610055) (lf 127005338443943) (lf 14027432139) (lf 136904768684216)) (node (lf 113810124955787) (lf 131403519221927) (lf 16443416725) (lf 3440961)) (node (lf 10671546515) (lf 12416622741) (lf 123710025212065) (lf 123154966773776)) (node (lf 122606352326807) (lf 12550750362) (lf 1974509) (lf 126456722931776))) (node (node (lf 110512261177481) (lf 7046897705) (lf 131405532684431) (lf 3293443)) (node (lf 114908697059469) (lf 62126769446929) (lf 1777753) (lf 3440975)) (node (lf 7969714099905612644488) (lf 101167352135830) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 53328528793625) (lf 12953452704) (lf 16040911055) (lf 131956831289446))) (node (node (lf 13624369291) (lf 1342104577746755594) (lf 132505178595533) (lf 3522845)) (node (lf 3422740499) (lf 132504104607889) (lf 136903762026649) (lf 3424615)) (node (lf 102815008776339) (lf 101717107974297) (lf 66527500755017) (lf 123155906297886)) (node (lf 123705863954589) (lf 127007486173319) (lf 7852679219) (lf 123705863954589))) (node (node (lf 25840603750411) (lf 7315234829) (lf 8265082710607389065360) (lf 3359023)) (node (lf 1237015) (lf 133603213615283) (lf 14832738461) (lf 3449251)) (node (lf 720662262378037388) (lf 9150449853405433594024) (lf 1117024664621220008) (lf 113261912113206)) (node (lf 123708011454609) (lf 15638143177) (lf 16443662517) (lf 123708011454609))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 181424519471114) (lf 2039929)) (node (lf 43433863536647) (lf 15906218125) (lf 16309182611) (lf 3277107)) (node (lf 30238650327047) (lf 837769598330101906) (lf 1827023) (lf 3416479)) (node (lf 1302559) (lf 1531963) (lf 15906660523) (lf 136351656640566))) (node (node (lf 13356032135) (lf 127005338427527) (lf 15906513101) (lf 1999084)) (node (lf 6420178585566483398790) (lf 1071952929991475342) (lf 14967054487) (lf 3178821)) (node (lf 12282159239) (lf 31339772698647) (lf 1013431976714764448) (lf 86871619387416)) (node (lf 999887088878043286) (lf 35738221912093) (lf 16175177933) (lf 126457662455886))) (node (node (lf 5033287691) (lf 15637749927) (lf 53331750412365) (lf 3514795)) (node (lf 114910844559501) (lf 97318524493969) (lf 15101272277) (lf 3244381)) (node (lf 1269787) (lf 35737953558581) (lf 128108608413863) (lf 1277980)) (node (lf 35736342732825) (lf 1745101) (lf 1657386792527724592) (lf 136355683172466))) (node (node (lf 9887797121270329483274) (lf 11611234443) (lf 132506252353743) (lf 3490079)) (node (lf 12013723795) (lf 8855301943827497287824) (lf 9150593986187708924056) (lf 3342701)) (node (lf 837755303000948874) (lf 101717107875993) (lf 132506789404841) (lf 100067235512366)) (node (lf 123705863954577) (lf 4899528713) (lf 133605898215603) (lf 123705863954577)))) (node (node (node (lf 2617319431) (lf 1368103) (lf 1679437) (lf 1693419988130136120)) (node (lf 113809185431691) (lf 11142049619144025096206) (lf 14832804051) (lf 3506487)) (node (lf 87421443301511) (lf 4094074931) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 3959840811) (lf 130857723248842) (lf 123157785346106))) (node (node (lf 84122371432583) (lf 1035927981128999046) (lf 1695823) (lf 1958111)) (node (lf 7600842271574581174406) (lf 35737416622097) (lf 14966907031) (lf 3293509)) (node (lf 48932092846089) (lf 1396146674501730326) (lf 1859683) (lf 105563317338136)) (node (lf 1318945) (lf 35737953509409) (lf 1974511) (lf 1884262))) (node (node (lf 9597722763) (lf 12416524425) (lf 53331750412305) (lf 3293453)) (node (lf 7674566190327676371080) (lf 132503030849681) (lf 16711950553) (lf 3473761)) (node (lf 32437673615379) (lf 66524279136281) (lf 131407143297191) (lf 136349911810076)) (node (lf 53330676293661) (lf 1468229558448218118) (lf 132506789224625) (lf 53330676293661))) (node (node (lf 918828892453707914) (lf 12550758539) (lf 123709085556881) (lf 3260709)) (node (lf 14161436819) (lf 63225610018867) (lf 1567303803253391388) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 136902151184565) (lf 136905372803273) (lf 123156980039726)) (node (lf 123705863938201) (lf 14027399367) (lf 133605831098546) (lf 123705863938201)))) (node (node (node (lf 10134560903) (lf 10847144912192706764806) (lf 7315628109) (lf 136905574121688)) (node (lf 96217938927759) (lf 1360112928808026126) (lf 16443449557) (lf 3350935)) (node (lf 10268893319) (lf 12416622771) (lf 12986944727638820388896) (lf 105562780467216)) (node (lf 88521357615255) (lf 102816351084699) (lf 130857051963562) (lf 113262583201856))) (node (node (lf 110512261111943) (lf 2751782921) (lf 1504245711217672206) (lf 3195139)) (node (lf 82209907429036952849072136) (lf 62125695672337) (lf 118761350283414) (lf 3162443)) (node (lf 101715631349911) (lf 100617327796375) (lf 1892455) (lf 126454038577176)) (node (lf 53328528793629) (lf 106115288670369) (lf 1958119) (lf 126458870415456))) (node (node (lf 11476787339) (lf 1400875) (lf 53331750363153) (lf 3424537)) (node (lf 1204243) (lf 106114751733905) (lf 16711884953) (lf 3309923)) (node (lf 102815008792731) (lf 66524816023577) (lf 1071983720075411622) (lf 105563719991326)) (node (lf 53330676293649) (lf 13490512007) (lf 1085498367650955440) (lf 53330676293649))) (node (node (lf 25840603766799) (lf 4094042157) (lf 132505178546321) (lf 3309863)) (node (lf 117110136316053) (lf 100617462112403) (lf 123709890863261) (lf 3252619)) (node (lf 121506572230797) (lf 136902151184537) (lf 1117024664621465768) (lf 136351119769646)) (node (lf 106113677861009) (lf 14564335817) (lf 136905641320661) (lf 106113677861009)))) (node (node (node (lf 11208351879) (lf 100616656707719) (lf 14832738507) (lf 1121530463204868280)) (node (lf 113811198697611) (lf 131403519221903) (lf 9003002018649834406036) (lf 3473729)) (node (lf 12282159251) (lf 16443187381) (lf 123710025179297) (lf 126453501706256)) (node (lf 87421577519247) (lf 102816283967642) (lf 16175177933) (lf 131954281152576))) (node (node (lf 900812294115631238) (lf 7046766601) (lf 8781650092566125297806) (lf 3326211)) (node (lf 88520417992841) (lf 106114751783085) (lf 66526963769429) (lf 3457359)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 35736342749201) (lf 106115221553312) (lf 16040911023) (lf 133056342933606))) (node (node (lf 13624500363) (lf 102816082665643) (lf 114912858316945) (lf 3359007)) (node (lf 10134659219) (lf 7084346957107568115856) (lf 136904298930377) (lf 3457383)) (node (lf 102815008776331) (lf 136901614297269) (lf 66528037642281) (lf 126454441230366)) (node (lf 88521357598865) (lf 15503777927) (lf 7718330419) (lf 88521357598865))) (node (node (lf 43432789794827) (lf 11879686315) (lf 8855378520966094717072) (lf 3440943)) (node (lf 17044108140563) (lf 102816619585683) (lf 1008927826794610844) (lf 3473785)) (node (lf 990879889489084564) (lf 9150449853405433594008) (lf 16040960227) (lf 1490998)) (node (lf 8264866511433774596240) (lf 14564270217) (lf 16712114389) (lf 8264866511433774596240))))) (node (node (node (node (lf 1204359) (lf 1482921) (lf 13893214411) (lf 66527500640313)) (node (lf 43433863667727) (lf 1062946280693907596) (lf 133055135768722) (lf 3359031)) (node (lf 87421443301523) (lf 1089971177462849682) (lf 1826975) (lf 3383707)) (node (lf 17044242358287) (lf 33539064422427) (lf 15906463915) (lf 105565599039546))) (node (node (lf 7305658333200028598407) (lf 127005875298439) (lf 15906611405) (lf 1999068)) (node (lf 7600770206283894702214) (lf 1450033) (lf 14967005383) (lf 3195205)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 1013431976714698912) (lf 95667712540696)) (node (lf 999887088878043278) (lf 11658617006051033448476) (lf 16175177901) (lf 131955220676686))) (node (node (lf 2885902347) (lf 12416589993) (lf 62127843434573) (lf 3547567)) (node (lf 97317584773257) (lf 132503030849705) (lf 16711885013) (lf 3318163)) (node (lf 17044376608787) (lf 35737953558569) (lf 131407143526599) (lf 123155772080156)) (node (lf 53328528777241) (lf 14228750536) (lf 1657386792259289136) (lf 53328528777241))) (node (node (lf 95118293082253) (lf 102816082649227) (lf 123709085573265) (lf 3522847)) (node (lf 14161207443) (lf 8855301943827363070096) (lf 1810525) (lf 3285391)) (node (lf 837756402512576650) (lf 136901614297257) (lf 136904835915977) (lf 105564793733166)) (node (lf 123708011454623) (lf 7047159881) (lf 134156727894226) (lf 123708011454623)))) (node (node (node (lf 4764852231) (lf 30239724199943) (lf 6241755211) (lf 1693419987324829752)) (node (lf 87420906365063) (lf 1360113478899417126) (lf 16443416787) (lf 3522871)) (node (lf 100615985504407) (lf 7852171315) (lf 1585320401323098144) (lf 95667175669776)) (node (lf 1288047087694594062) (lf 3959840795) (lf 130857723248810) (lf 126456320278586))) (node (node (lf 110510650499207) (lf 1384489) (lf 1504246261309063238) (lf 1949918)) (node (lf 7600842271574514024582) (lf 62126769446959) (lf 122060287918278) (lf 3342661)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 23757471843) (lf 113259898847256)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 16175194343) (lf 1966192))) (node (node (lf 10403029131) (lf 15637881001) (lf 62127843434513) (lf 3457297)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 15101272217) (lf 3490145)) (node (lf 32437673615371) (lf 66524816023605) (lf 1071984270166999238) (lf 95668115193886)) (node (lf 35736342700049) (lf 13893181639) (lf 1085498367919587536) (lf 35736342700049))) (node (node (lf 918828892453732493) (lf 837765199746654346) (lf 132505178579089) (lf 3309861)) (node (lf 86321931657363) (lf 32439284424723) (lf 15101305045) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 136901614280857) (lf 136905372803241) (lf 126455514972206)) (node (lf 106113677893777) (lf 14564270279) (lf 2007157) (lf 106113677893777)))) (node (node (node (lf 11208302727) (lf 100617059377319) (lf 6241755149) (lf 136905574121656)) (node (lf 113810124972175) (lf 97318524510375) (lf 16443482325) (lf 3375425)) (node (lf 12282175639) (lf 12148170901) (lf 123710025212121) (lf 113259361976336)) (node (lf 88521357615247) (lf 12550815914) (lf 1941613) (lf 1572928))) (node (node (lf 92919001391241) (lf 3825606697) (lf 114912858300559) (lf 3227907)) (node (lf 79724190736521) (lf 35737416572945) (lf 122060287819926) (lf 3342667)) (node (lf 119309428072601) (lf 828762948696850582) (lf 57731273252903) (lf 131951596797976)) (node (lf 18144022437905) (lf 12953518256) (lf 1958095) (lf 131956428636256))) (node (node (lf 13624270987) (lf 32438747504683) (lf 62128917192721) (lf 3244315)) (node (lf 1543675923) (lf 132504104607913) (lf 136904298930389) (lf 3342691)) (node (lf 102814874558611) (lf 66524279021593) (lf 1908841) (lf 113260301500446)) (node (lf 88521357631633) (lf 15503843527) (lf 1085497268139327664) (lf 88521357631633))) (node (node (lf 43432789811215) (lf 7315267629) (lf 132506252353681) (lf 3162411)) (node (lf 954862087250813074) (lf 133602945179827) (lf 15101304989) (lf 3375481)) (node (lf 121506840682645) (lf 136901614182553) (lf 1080992019110232232) (lf 102266795671606)) (node (lf 123705863905425) (lf 15638077641) (lf 136905641320629) (lf 123705863905425)))) (node (node (node (lf 13355835527) (lf 127005875314855) (lf 15906480331) (lf 942139)) (node (lf 96217938911367) (lf 1071953480082866342) (lf 14967054547) (lf 3506497)) (node (lf 100615985488007) (lf 16443154581) (lf 123709890961569) (lf 131951059927056)) (node (lf 122606218076303) (lf 102816283967642) (lf 16175177901) (lf 136352327729216))) (node (node (lf 900812294652502150) (lf 11879653543) (lf 8781650092566125265038) (lf 3350935)) (node (lf 97316511015049) (lf 97318524526737) (lf 66526963769417) (lf 3490127)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 53328528793617) (lf 178126521466952) (lf 1974385) (lf 136354877866086))) (node (node (lf 7453250302387237781643) (lf 11745468587) (lf 123709085573321) (lf 3408159)) (node (lf 10403094675) (lf 8855301943827497320616) (lf 123709622395033) (lf 3539303)) (node (lf 711654513434574986) (lf 106115288719529) (lf 13282196222757367775272) (lf 131951999451166)) (node (lf 106113677910169) (lf 1035941177416278150) (lf 134706483716307) (lf 106113677910169))) (node (node (lf 43433863536651) (lf 15906218155) (lf 8855446076609906966672) (lf 3457327)) (node (lf 17044108140551) (lf 133603213631667) (lf 1843423) (lf 3539321)) (node (lf 990879889489084556) (lf 9150418326558640242840) (lf 16040960203) (lf 123157516910646)) (node (lf 8265006124671624773776) (lf 15638012041) (lf 16712114357) (lf 8265006124671624773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1db638d82b10ed9 0x1d9e15882bb0ecd 0x1d9c38782af0e29 0x1f1e1fa83c68ecf) (w 0xa423e4c7670b8d 0x1c1c36c47cb80ea 0x1f36383865c8db3 0x1f460c687cf8d2e)) (q (w 0x1b6c3e9c6fb0cf9 0x1ed42ac87b88fab 0x1f6626087348faf 0x1c1c34b47db8ab2) (w 0x1edc26087368fbb 0x15405247df8f86 0x1f8e22e843c8fc3 0xecc350c6470d41))) (q (q (w 0x1efc3ec87b48fcb 0xecc322869e8fb3 0x5141cc47e78cca 0x1fae37d86f88fd3) (w 0xecc30587ed8d36 0x1fc6298854e8fdf 0x19ea3f9c4d3078d 0x1bec36547f58e0e)) (q (w 0x1fde28986f98df2 0x70428947f98c1a 0x1ff62ac86088ff7 0x6443ffc7cd0d91) (w 0x1bde38386f69003 0x80c35686c70cdd 0x190c36e46ad877e 0x2016120833a9007)))) (q (q (q (w 0x15ea3eec7dd0cf5 0x1c1c3744807848a 0x117423183c69013 0x118e07485ec88bb) (w 0x63c333c6470ccd 0x1b8e37a86e29017 0x1aa2335c5990cd6 0x1b8e1df85990dc6)) (q (w 0xa92328c6d10ca1 0x844147480d84d2 0x204612a839a901f 0x19ec0c78291028a) (w 0x1632324c6490cba 0x1fd4374467b8bbe 0x205615783b29027 0x205e33f86ef0cc5))) (q (q (w 0x1f2240cc115096d 0x6f438d47c98ab2 0x181c2e3481b8382 0x1b2437483b30a26) (w 0xc0c00546078d2e 0x207e1eb87ac903b 0x6aa410c467087d 0xd2c19448238246)) (q (w 0xfb41fa84b6904b 0x941e9822a904f 0x20ae40b818e9053 0x20b61c4838b052a) (w 0x190c33187e9031d 0xc5418247e98cfe 0x20c613f8624905f 0x20ce28181e70351))))) (q (q (q (q (w 0x173a41ac67d0525 0x135430d48378b36 0x20ee2f985ea9073 0x20f61d887cf0321) (w 0x14a241fc36b0415 0x4440d2484189be 0x211608881a89087 0x1a7c423c6d10d9d)) (q (w 0x1af2425c5111093 0x1b4435f46bd8dde 0x190434446bf8d02 0x21363ff85108c83) (w 0x1a42427c4f70305 0x56400546918e0a 0x214e3c5815710a3 0x213a42ac84b0761))) (q (q (w 0x117c1e3484f83e6 0x149429484f309de 0x13cc22c852690af 0x215c26f84d9078e) (w 0x13bc1e348598a02 0xa0c1dd485b89e6 0xdc441f485d8c52 0x1fce26487f290bf)) (q (w 0x1e82430c8590f41 0x19fa431c00b0136 0x1a74149867f8c86 0x210e0ef884290cb) (w 0x5860b1800902c1 0x1a1a0b1c459078d 0x219e34b86878e0e 0x19143464869865a)))) (q (q (q (w 0x21b6332832d10d7 0x19762e388090cb9 0x1bca404c6410cc1 0xcba437c5c70c8e) (w 0x1a0a435c66510d6 0xaf41dd46478c8e 0x21ce2de862e90e3 0x1862322c6450cc9)) (q (w 0xd2c3dc466589aa 0x69a43ac77f0f32 0x1a1243bc15d0136 0xbc633682f10c72) (w 0x18ba31cc6a5077d 0x18fc33846858a06 0x14c152463f8406 0x56c08381a48ce3))) (q (q (w 0x21ee2f9861890f3 0xe5a43ec4ff0c5d 0xe5a43fc3b704fa 0x1b22440c39900b2) (w 0x221614988838fea 0x2a443c8490761 0x222e0ae888982b6 0xeda446c2690b21)) (q (w 0x19ac101488f8596 0x2246298858e8cd7 0x1ae2449c8650761 0x10cc36487078e0e) (w 0x6264048188912b 0x198a44bc3cf087d 0x1a2244cc4330d7a 0xb441dd46898fa6)))))) (q (q (q (q (q (w 0x1aee37d86ba8fa7 0x64244dc5590a79 0x19c41cd489d8fce 0x3e2338c62d04ce) (w 0x227e06f849902e6 0x642450c31701f1 0x15e2451c293102e 0x22962e985d107ee)) (q (w 0xcea453c2f3072d 0x1752454c10905fa 0x1bb2455c3f507f6 0x16c2c848ad8c86) (w 0xf6e1ed843e915f 0xdf61c0820706f9 0xdea1c0c2ad0765 0xb72458c2050412))) (q (q (w 0x8443d642dd848e 0xe5a45ac77d1167 0x145245bc25505d2 0x93c20048b98df2) (w 0x22f618a83989177 0x18c2344c6890529 0xc33488bf8e02 0x155c30548c18406)) (q (w 0x222c04787189187 0x231e260860c918b 0x232614887dd0761 0x18c631986310005) (w 0x18ce1a4834b0e71 0xf1a465c2d7076d 0xd3446348cd88c2 0x22e626088b9118f)))) (q (q (q (w 0x1a2a467c0a10351 0x16c2ca48d18c86 0xfdc23d48d380b2 0x165246ac5d10ba6) (w 0xeca46bc05500ae 0x1be430748d98696 0xac42e345158a2a 0x156430748db88ae)) (q (w 0x237e2cd858e91bb 0x13f2321c6430d39 0x190c37648e1892e 0x189a376c3b30c87) (w 0x166c31148e38bde 0x239e1a5875491cb 0xcaa474c4950c05 0x23ae1d7886790ce))) (q (q (w 0xd3408081890655 0x23b618c86268313 0x1b72477c23f0541 0x17bc31246dd91a2) (w 0xd7c1db48d18b2e 0x1186230843e91e3 0x173a479c5970c51 0x204c14848f58ac6)) (q (w 0x23e624b862891ef 0x145622b85590a29 0x148a35ac7010d69 0xa9c2e2446588ca) (w 0x1dc4156871e91f7 0x23fe14482af11fb 0x1e7a47ec76711f9 0x1bec36d4901869a))))) (q (q (q (q (w 0x2416402822a9207 0x241e01080250971 0x12da484c493078d 0xfbc259490b804a) (w 0x1ae637b86b8921b 0x15e237bc4c5096d 0x15e62e785d30496 0x131626284cb078d)) (q (w 0xf1a487c3d90971 0x814171491189ba 0x1b7419642e385ca 0x93c2bb42e58a7a) (w 0xa92489c6150c32 0x117c0b1491584d6 0x117e47b85c482c7 0x8aa341c86f0d05))) (q (q (w 0x24141a0486f8482 0x14a421c84ae91ef 0x82417083ba8873 0xfc0664917840e) (w 0xfe04480d105aa 0xefc00188bf0d49 0x1a9641783b881a3 0xdfa14ec29d0775)) (q (w 0xdfe1dd83b9048e 0x69a238c471078d 0x14b42f448bf8112 0x246e17f83409233) (w 0x81c1ac822b0671 0x247e24a8622923b 0x248604481e5034d 0x143a01dc03b078d)))) (q (q (q (w 0x115c2894887910e 0x1b4636886f09247 0x2062378c2ff0731 0x9b41cd48198fe6) (w 0x140c0f08878924b 0x15cc2688614924f 0x185412786189253 0x243648684b89257)) (q (w 0xc3c2ed82f10405 0x108c21480ce85e3 0x22462da8890861f 0x474496c1250015) (w 0x24c613d86ac925f 0x24ce0c687ff0a1d 0xcea49ac2ff0bd9 0x11b4293493785ea))) (q (q (w 0x14c42f3493983f6 0xcac40481909277 0xc642f186029013 0x14940f8847c927b) (w 0x24fe1e283c30a46 0xf1a4a0c1eb0771 0x24424a1c4df09b2 0x11ac238491189ae)) (q (w 0x11c618c839688d7 0x63c4a2c7ff0a25 0x25260a5818c928f 0x156426087f70c1d) (w 0x1c240d887228fef 0x14141eb84b89297 0x23be47782a4929b 0x253e02d80530879))))))) (q (q (q (q (q (q (w 0x1b3a4a8c1dd0351 0x25140c646cf8da2 0x251622585c08da3 0x8aa4a9c4490a25) (w 0xf7c25a4955847e 0x25662c2839692af 0x256e10e8365067d 0x18ba357c6af077d)) (q (w 0x9b440e495d8b6e 0x1a3e351868e92bf 0x258625780230965 0x258e2e086cf0a19) (w 0x12ba4b2c1f90771 0x63a4b3c96107be 0xd9c30d47ff8ffe 0x25ae22585c492d3))) (q (q (w 0x12ca4b6c5a1078d 0x84115496f8976 0x148a4b8c3390676 0x14e24b9c427084a) (w 0x16d431749758ab2 0x1aa635483be92ef 0x201e2a788070aa9 0x188a4bcc5f30c49)) (q (w 0xb4066497b8be6 0x25fe122857692fb 0x260631285e1072d 0x1b8a4c1c85b0c51) (w 0x1be4304498584ee 0x261e2d6862e8df3 0x12724c4c5ad0af1 0x174205449d81e6)))) (q (q (q (w 0x1b6a4c5c58f0b1a 0x110c2e346bb8d76 0x119628084648db7 0x173a4c6c41d0c51) (w 0x14c0d4498f8ac2 0x264e3168991834a 0x10ca4cac077031d 0xd241d949978792)) (q (w 0xcec01083389333 0x1dc44c818e9337 0x26761b186189133 0x23f2450c0e11141) (w 0x141448748fd8752 0x24862818920921f 0x215a089c11312b5 0x141c0d548578a02))) (q (q (w 0x267e0ae892492b7 0xa49fc4f1127d 0x18f4001463b8c76 0x18d631a80028c7b) (w 0x80a001c6370005 0x19b410146378cd2 0x80e33782028cd3 0xefa336c6a7077d)) (q (w 0x1c1432c43bf8d56 0x195637d86548cb3 0x194a327c6ef0c9d 0x1a8c32d46538d46) (w 0x19be38086b08cb7 0x18d233bc7010ced 0x1c0c33646358e06 0xe37a80028cdb))))) (q (q (q (q (w 0x19a2351c6f50d51 0x1b9c1df46698dce 0x1936363864c877f 0x192a31dc6c70c75) (w 0x1a5431e464b8d2a 0x1a56247893c8c7b 0x20ba353c059115d 0x39425946a98666)) (q (w 0xeae1d5860a8d57 0x23da358c01f07bd 0xcea363c00701ce 0x1a3c19546e78942) (w 0x15e62d285788ddf 0x1bd62f4848f0bd9 0x2a37dc5af0c5d 0x1712380c11f0232))) (q (q (w 0x7c42934703915a 0x18ba382c4f508da 0x1fb430748af8b76 0xba448c47ed8766) (w 0xc0408c833a9233 0x268611f8338927b 0x1ce03983cb0865 0x82a4d1c5b10c5d)) (q (w 0xeba4d2c36d06e6 0x217c1dc49a78f9e 0x23ee2cb88fa9353 0xeda4d5c4ff0a49) (w 0x2a4d6c2a70686 0x238c30649af803a 0x26ce04781a89363 0x26d609f821f0079)))) (q (q (q (w 0x171a4dbc50112b9 0x186a4dcc3b30c86 0xd7c17049bb86c6 0x1b1e07686c6937b) (w 0x25024dfc4ff0a45 0x7c25c49c186c2 0x271627f85269387 0x18a24e3c1cd110d)) (q (w 0x3c1e649c989ce 0x272e283862e801f 0x273627c84fb078d 0x120c24e49cf8c52) (w 0x8dc335449d8bf2 0x183c2e382770626 0x8de3fe855912c6 0x121a189c493123d))) (q (q (w 0x247e25b84af01ce 0xf4c2d785630a9d 0x274e16d83ba93a3 0x173a4eac53113a1) (w 0x17424ebc3f107da 0x12da4ecc5d307ee 0x3c21749db8222 0x16d43f8400f8862)) (q (w 0x2776298858c8fe3 0x120c2f349df8b6a 0x45c25b49e18bf2 0x27961e9855293c7) (w 0x13b24f3c5fb0bd1 0x1012276c6a30d8a 0x116219842f008a 0x2612217c5ad106d)))))) (q (q (q (q (q (w 0x15642e085c7082a 0x1b161e484b68d47 0x143a370c63f0dc1 0x154241bc3af1092) (w 0x271a4c2c55507e2 0x19ec47249c78742 0x262a33dc5ad0b36 0x277629889dd083a)) (q (w 0x12da4f4c0fb0971 0xf5425b49eb87ba 0x27be4eb84ae93db 0x10ba4f8c84d0319) (w 0x27bc1fac3f507f6 0x17a24f7c5ad0b36 0x18a24f9c5fb05f6 0x177c31249f58b36))) (q (q (w 0x5641cd49f79316 0xcea4fdc26d13f3 0x98c1cd49fd81d2 0x28061f6891e93ff) (w 0x247e1e183d3123d 0x27aa501c2ff0671 0x1ad431c49eb8242 0xd8c1db4045808a)) (q (w 0x153c0128228940b 0xc541844a078aa2 0x89c504c341067e 0x15b41e34a0b823e) (w 0x134426383c6941b 0x138c26d83c6941f 0x124c21187c69423 0x284e2ce85ce8f8f)))) (q (q (q (w 0x185a50ac5a30c51 0x189a50bc5ff06ba 0x3a41834a198bfe 0x28761cb8a1b8736) (w 0xd0250fc5b50a65 0x155c29e4a2185fa 0x123c2a284b48a7b 0x45c30d8619067e)) (q (w 0x17f430a448f86d2 0x28962b489689447 0x15bc2e882470c35 0x10ba513c59b0b5a) (w 0x11ac5094a2988d6 0x17dc17d85ea9427 0x283c2d086248bef 0x169c3124a2b8be6))) (q (q (w 0x28be2cd8624945b 0xbfc4b84a318be6 0x28d612585769467 0x244a51bc407078d) (w 0x28ee1e38a398bfa 0x189251cc3c31471 0x1b3c2e24a3d8b46 0x29062d08628947f)) (q (w 0xf0c27e4a43878e 0x291e0a2818e948b 0xee2524c1ef0771 0x4742594a4b86c6) (w 0x241448d4a4d890a 0x101c3f14a4f85fe 0x116e22d88cc8fc7 0xf1a466c4850965))))) (q (q (q (q (w 0xfd62cd83f50626 0x29462e086cf0a25 0x18ba529c48b090d 0x38c4a64a558a0a) (w 0xfec4034a5781d6 0x1be428948078a9e 0x29662d286288df3 0x296e2b483770c35)) (q (w 0x248c52ec6cf0b8d 0x1fcc4ed4a5f88ae 0x298640e839893b7 0x692531c10b0275) (w 0x13142944a658232 0x12c624384b094cf 0x216a534c5ff0c31 0x1376294852709ba))) (q (q (w 0x1852535c1011011 0x17ec3134a6d8c42 0x29c6265885a94df 0x29ce22b8a3f1245) (w 0x6a253aca5d0a25 0x16dc52a4a77821e 0x29ee43a860a94f3 0x39e01080e70015)) (q (w 0x96a53ec1210355 0x12da53fc6370cee 0xd543c24a81899e 0x2a1636985109507) (w 0x265e3838997096d 0x1652543c0590015 0x9b41cf4a898a62 0x13041aa8836873f)))) (q (q (q (w 0x2a2e3ee8290906f 0x2a360a6814f0c79 0x13d627a84f1078d 0x2a3e15482ab0405) (w 0xa8a548c4ef0c51 0x9a41cd4a938122 0x135c5098910952b 0x163c20f840a89af)) (q (w 0xdc41de4a138b2a 0xee254cc2d5152f 0xb3c1dd4a9b86d6 0x2a7e1818398953b) (w 0x1fb615785590fd9 0xe5a116c2450459 0x82a550c39b01d2 0x72c39d4aa386e2))) (q (q (w 0xf64049843e8397 0x2a9e18c8306954b 0x12da554c5970b89 0x2a073c4af01ce) (w 0x14fa555c0e50036 0xb0445246dd8dba 0x191c1484aad840a 0x1a0e3418292955f)) (q (w 0xeca558c41b08f5 0x294c25b486990d2 0x2ad6072800a9567 0x17b42f383190609) (w 0x118e2428462956f 0x12e425983ef07bd 0x2aee13888c09573 0x145215ac2b50405)))))))) (q (q (q (q (q (q (q (w 0x88c19f45158982 0x21a61a48868957b 0x2afe090811b0015 0x153c2aa82450451) (w 0x2b0e0e987309583 0x12da562c7d70f6d 0x2b1e1ec890f0916 0x2b021edc5bb07b5)) (q (w 0x91c1dc45bb87a6 0x46c0d24ac985c2 0x14fe1e4853e9597 0x81c12083090675) (w 0x13f2566ca090456 0x189c3128acf884e 0x14561a6851495a3 0x266233bc6770c6d))) (q (q (w 0x1f741474999855e 0x2b5616883b695a7 0x2b5e1fd83f1096d 0x2b6634b86870651) (w 0x2826566801d1411 0x1892362c4bb0d89 0xe6c1cc85810d2a 0xce408f8ab495b7)) (q (w 0x8443da411f867e 0x16c41e8846095bb 0x41c086800a87a3 0x2b7e2d5862888c3) (w 0x852570c5450455 0x2302339c6350ce6 0x82a030c06100c6 0x24ac18a8063947a)))) (q (q (q (w 0x17cc2f48a2b0c32 0x163c20f85949457 0x2b8e2278898883f 0x2b9603c80870e19) (w 0x2b943ab80750e2d 0x2b9e22785c695cb 0x1dfa528c44b14a1 0x6fc38a4add95ba)) (q (w 0x1d0a574c7990eaa 0x2bae3c487570296 0x102a576c1011139 0x18bc1cd850500b6) (w 0x2bbe131841f0b2a 0x1e52578c44b0861 0x17042e1844b055e 0x1e54043875495e7))) (q (q (w 0x24562dc891495eb 0x82a4e4c5971391 0x26ba57bc2c3057a 0x26be150829f00a6) (w 0x233a4cbc9970d91 0x2a844d748cf8a12 0x2be612e89af8736 0x180a57dc48d090d)) (q (w 0x2ab257ec625092e 0x27c0054aad8b66 0x2c062d9829e95ff 0x41e083815b0355) (w 0x6a204cc09915fd 0xcc41bd4aff826e 0xa7a1bdc241062a 0x2852581c2470482))))) (q (q (q (q (w 0x26ca57ec5a315fa 0x23e43014b0583ba 0xce019813a91f3 0x2ab2583c0e90681) (w 0x168c2c74aad8b4e 0x2c262dc825f84be 0xe5a585c5b90c5d 0x115c3d34b0d862a)) (q (w 0x222c3c64b0f889a 0x140c0f081a89623 0x7457f80e69627 0xe540058341004a) (w 0x43c283805902b6 0x2c56260873095ff 0x11ac2ea4b178f66 0x74422b87f69633))) (q (q (w 0x2c762cd85d09637 0x2b2a58fc4851571 0x2aca565c50702b6 0x284a483c907004a) (w 0x23c0054b218b72 0x16d42a94b238112 0x2ad405481aa964b 0x69c02a839a964f)) (q (w 0x2aac1cc4b2982ba 0x2c32555cb29034e 0x92409c4b2984d2 0x2c861348b209657) (w 0xee2406c5b91019 0x7445394b299652 0x25840934b2d8982 0x8645494b2f8966)))) (q (q (q (w 0x11b423983c68433 0x6c01082a29527 0x2ad4599c62d1663 0x13f259ac33f0672) (w 0x125c4e6842310b6 0x9fc3148831166f 0x18641fd897e9063 0x34015497f8c2e)) (q (w 0xf04240400d87d2 0x1641cc402b88fe 0x14421f4c31908e2 0x15642e1447f8896) (w 0x2a0259cc2af0903 0x16bc47a4a8189fe 0x189459b862891eb 0x15842d785d0966f))) (q (q (w 0x2cf62d689d89677 0x18923b0c61f0ec1 0x11ac2914b3f8bfe 0x2d043168b189683) (w 0x2d0e42d86269633 0x1fc25a2c475078d 0x28aa5a3c3fb07de 0xbdc4f34b498a62)) (q (w 0x2d3624285ec9697 0x29925a7c35f0779 0xc22583c119160e 0x2d4618c85e301da) (w 0xd8c4ce833b0966 0x2d5618c833896a7 0x2d5e25783f112cd 0xeda401c8030a75)))))) (q (q (q (q (q (w 0x15414f4b59857a 0xce4072830880ab 0x141c4ed4b5b867e 0x8fc08b833e93b7) (w 0x15602a82a296bb 0x82a5afc42b00d5 0xa8a5b0c2d705a2 0x208a5b1c24b048a)) (q (w 0x7543ad4b659116 0x171240dc81b0e1a 0x2da62738b6791e6 0x2dae3c1844b0ef5) (w 0x2db616782d50415 0x21525b7c0f10285 0x2bea42ac3a1039a 0x16e44464afb81d6))) (q (q (w 0x16be2d7898e911b 0x2ba2411c5071045 0x8d4006481b9036 0x8d62828aa4801b) (w 0x2c124c7c505158d 0x16b458e4aa5821a 0x10e62828438958f 0x2bf224ec4c90939)) (q (w 0x1c5054ae98412 0x135e2d684d69417 0xfa28ac1d10a29 0x131c247403f800a) (w 0x2ac00280ac891f 0x2b627c849c8157 0xfa24ec50716c9 0x16d44ee403f83c6)))) (q (q (q (w 0x20de0e9883693bb 0x1e0a4e1c01b1385 0xd641db4b058b36 0xd7c1ac820a963b) (w 0x2dc608c893696cb 0x8aa5b9c41b0815 0x12da5bac309000e 0x85c4524b7787be)) (q (w 0xcfa5bcc5b30446 0x88c4bf4b7b8036 0x2dfe25085e696fb 0x10ca5becb7d067d) (w 0x26142bd4b818d76 0x7ec386457b8aa2 0x2e0e225844f0eb6 0x46608c89fd14c9))) (q (q (w 0x9ba4fec10f0349 0x1762c7858d00ba 0x272a5c2c1d90771 0x1b842af4b878b6a) (w 0xf4605083d08abf 0x1b8638d844f0f45 0x1f125c4c2f50671 0x2c6a3dec7bd0ab2)) (q (w 0x38c0af4b8b86a2 0x2e3e2d9862e971b 0x1b25c8c0e3024d 0x38c1cc406d8856) (w 0x38c11583368857 0xb5c4784b93800e 0x2e5608b833a91e3 0x268a5cbc5a70c51))))) (q (q (q (q (w 0x23e451649a38a0a 0x9fc1cb4b998b4e 0x2e762ac8ae69737 0x28ce519823f1405) (w 0x1a4a5cfc2f30415 0xb0c1db46698cd2 0xe6c02d815e8d27 0x15643054ba19542)) (q (w 0x9a42dc89ae9747 0x2e9e22b8a3e974b 0x2ea60a481470c79 0x2e7a5d5c0910549) (w 0x287c2c94bad858a 0xb545cf4a1f8b22 0x49419f4baf859e 0x2ece17f83969763))) (q (q (w 0xbfc50180210675 0x2ede5cf833a976b 0x18925dcc021043a 0x143c3ad4bbb91f2) (w 0x1a5457d8626977b 0x12e41f78908977f 0x2ecc5744bc18966 0x124c30c4bc384c6)) (q (w 0x745bd4bc58bfa 0x2f1e2dc859496f7 0xce25e4c2b10e19 0x87c5cf4bcb8446) (w 0x82a5e6c33b067e 0xcfa5e7c35d06ce 0x1e825e8c365042e 0x169423d4bd38a0a)))) (q (q (q (w 0x1dea5eac5d10baa 0x185a5ebc7a50422 0x14ea2e5c6250b96 0x52c3a247d58faa) (w 0xeda5edc18f17b3 0x17fc10545cb8b96 0xedc16888cb0b96 0x232e2f986168b97)) (q (w 0x18ba5eec6110c49 0x14a228cc5cf0a32 0x172631683b50b92 0x17241dd85210bad) (w 0x189430986290a32 0x14aa28cc5cb17ba 0x18842358b19076a 0x169448886150bfa))) (q (q (w 0x2d0a235c5cb0a32 0x172c23586110ada 0x14662d688de88d7 0x11ea2e4c9a50b95) (w 0x11ee21189791402 0xeec23d81ef09f9 0x175c31685b10846 0x184430985fd0ba2)) (q (w 0xb4423585cb0c4a 0xb92235c59b0b92 0x11ac31442e58422 0x13c035446b8b36) (w 0x1c6a035c18302fa 0x6a223dc1b70376 0x220c14845c98246 0x1d410888a28b97))))))) (q (q (q (q (q (q (w 0x1c4c3c787530202 0x1afc21845d78e56 0x8443df46bf8522 0x21c40048df8f0a) (w 0x10c55d491188fe 0xeea4d2c293051e 0x1bb459c4a0183c6 0x17bc48c46ed855e)) (q (w 0x240c30588250a76 0x2eca48cc7eb0c82 0xabc1d84b1984c6 0xd240dc83ae9687) (w 0x2ee65dc833e97bb 0x841f4842b0015 0xc6418e83390676 0x2f8604388a297bf))) (q (q (w 0x2f8e15680751139 0x23fe47f87670f39 0xeea5f2c24705bd 0xcc414f4be78592) (w 0xbfc2f54be9872e 0xd24433899897d7 0x21060f0884090cf 0x26ba5f6c7cd0319)) (q (w 0x2aac0d24bef84d2 0xa4c021825a9557 0x12fc4a94043851e 0x5540ed8aaa92a7) (w 0x2fc64c283c683b7 0x1b8a04ac095034d 0x9ac15046e3882a 0x14440a287fe97e7)))) (q (q (q (w 0x2fd60a988be8fff 0x2a4a5fbc14f0c61 0x250c294852509e2 0xaec57344f18e0a) (w 0x2fee1b5894097f3 0x250a5fec1050c61 0xc54447445988b2 0x30062b28ac697ff)) (q (w 0x169c31489d91399 0x17144e485109807 0x1a7434f88ad108e 0x230e2f788c29393) (w 0x8b2602c4bd0d5d 0xe3c0c6422d803a 0x2a4c2954c078f9a 0x1712604c4e10bfa))) (q (q (w 0x13645494c0b88ae 0x189a26cc5250a4e 0x29b44ec4c0d8be6 0x2592536c56d1156) (w 0x77c54b4c0f86d6 0x304622587f6952f 0x262a609c5a312f1 0xc940c84c1588de)) (q (w 0xa540c3832e982f 0x14bc11c853a9833 0x18f431886d70c6e 0xa3c14a807b0102) (w 0x5345fb42398422 0x2fde0818bfc8c63 0xa3a5fec4bf0a19 0xbbc1c682390552))))) (q (q (q (q (w 0x1a1c36c882505d6 0xebc30f86970fea 0xf1a11cc2110382 0x17f422d42eb8b4a) (w 0x307615382929837 0x307e040807b0c75 0x174a610c0ed0609 0x30962cd8c238b5a)) (q (w 0x16d429885f917e1 0x309e42d852497e3 0x1642614c8170521 0x2832615c27d0506) (w 0x16a62e985d50b52 0x2ad2506c46f1689 0x2af419c80551662 0xc743124ab58446))) (q (q (w 0x2cc602a8b34957b 0x28d259ac9d9166d 0x28d643d88cb07f6 0x232c60683fb1399) (w 0xfec30c4b4590f6 0xfee50b85ff0aee 0x2fc247ac47511e9 0x11d42ea4a178b42)) (q (w 0x23d44e745638ac6 0x159c271861a91eb 0x93c2e844e386d2 0x15641d584808acf) (w 0x83407d833e8757 0x7dc26c49cf8322 0x1584165897089b3 0x1e41484bf186c6)))) (q (q (q (w 0x5c09f4c2d855a 0x2d7e5af8180985f 0x144a46cc2ad11b1 0x83414648019002) (w 0x3ec1cd833f04aa 0x199c0c78191028a 0x99c4fc428d8c8e 0xc32b815084cf)) (q (w 0x54640b82948007 0x9fc1cd46578322 0x1f3e3e7818e902f 0x83414582a30ed5) (w 0xeca145c2a700e2 0xe9a15bc347056e 0xdc09f43a78cd2 0x27e61348baa8cd3))) (q (q (w 0xa522f2c5e51455 0x112c38f4bab808e 0xe6a587cb0f0e2e 0xe62618c3b704fa) (w 0x2a0c3944c3382e2 0x240439647298c66 0x21c0c846338c66 0xb1410b82a29203)) (q (w 0x286460683069507 0x186261ac15702e2 0x2d7a61bc5ff06de 0xc1c13f800901de) (w 0x4fa61ccc0d0c52 0x17f418388a101ca 0xdc1bb892b10f6 0x30ee61b820b186e)))))) (q (q (q (q (q (w 0x30f66068acf12f1 0x30fe01b8377027d 0x31062f9892b0415 0xf1a51bca370b19) (w 0x15b44e68c4394b2 0x311630c861b0bfa 0x2fde03d8bf70c71 0x82a623c59b0e3d)) (q (w 0x1892624c36506b6 0x312419d4bdf97be 0x30e661c83989893 0x286e104827f1435) (w 0x9542e5c5cb0a21 0x312e314839b09ce 0x9f42fe8b350b51 0x18b440b839b145a))) (q (q (w 0x1c0e38186628b53 0xabc22589c91029 0x25ae157896a902f 0xabc4b5828d0de5) (w 0x1b3c23f4b35810e 0x37c24d80f88d9f 0x112c52e847e989b 0xc1c2f0859494bb)) (q (w 0x18b41cb8aa11742 0x31461578a5c989f 0x172a629c49b1141 0x172e3b58b0f11fe) (w 0x57a425c44d1095 0x212440a4c5580a6 0x305c1494c5788fe 0x1a8432386670702)))) (q (q (q (w 0x199c5234c17855a 0x144412a86d30736 0x2a122e5cb0f0b96 0x1c64523c44d182e) (w 0x9c411983a6950b 0xa441498c598622 0x1a8432383810762 0x113415685110da6)) (q (w 0x2a143b54c5b8e22 0x317613883a6950b 0xadc1d88291068a 0x1b4c35086470702) (w 0x1c3422682ad0a22 0x2b941c28c5b150a 0x289c1054a858ed6 0x199c0c781450b52))) (q (q (w 0x172c22685110da6 0x2b9454287550e2a 0xefc36145a98ed6 0x103c24483e30986) (w 0x1b4c21884330a26 0xefe2268c170d82 0xf1a261cc390735 0x16841bb88390ae6)) (q (w 0x130c61a8b9b0416 0x139c31386290bfa 0x7fc0b48bd30b52 0x6b426a8507186e) (w 0x230c31244c38a0a 0x14442218c47085e 0x16a62df86d30dfe 0x82c2b289e517a9))))) (q (q (q (q (w 0x834108871d1806 0xe9c185830d104a 0xebc15382a90556 0x16a4350868f0766) (w 0x316c52387210696 0x1e5c0b483850c5a 0x2362185c76b0b96 0x1d443b1870d1096)) (q (w 0x2f4c572830b0eaa 0xf8c276430b8ed6 0x10cc289840f0912 0x305c36086d30862) (w 0x205c62343e3889a 0x18a41f187210696 0x25ac58243e389ce 0x31722d4c5970de6))) (q (q (w 0xec41488353069e 0x16a435086470702 0xf8c3888785055a 0x1d643cb84e70c52) (w 0x2b940b48bd30616 0x1dac1c281ad03fe 0x1eac28284c30a0e 0xf8e32486968617)) (q (w 0x41419286471349 0x144448886d30206 0x165c38144c38896 0x139c0b58629031e) (w 0xd141a383b10986 0x112c04388171392 0x313c31244c3855e 0x30fa2d4c5a304c6)))) (q (q (q (w 0x57c105810b01be 0x30dc61d88810732 0x135461b85a909aa 0x1b0e0ee81e90c93) (w 0x30121f1c3e30765 0x143c5d48703888a 0x211c0c789530a22 0x212e34b869f0f9a)) (q (w 0x2bc423f84150809 0x13a435748c392d6 0x1c0c28746af89d6 0x130c3a647038a22) (w 0x130e3be88170696 0x18a4312846f11c1 0xa9c4d2c59b184a 0x21c3d9834b07c6))) (q (q (w 0x130c3d7877d0ed6 0x130e3cb87590ed6 0x25ac20185970b21 0x95438388ad15e2) (w 0xec446486970d3a 0x25ae043862d055e 0x52431e86af1095 0x254c06c81050e8a)) (q (w 0x1f34423818f0322 0xd2c1d786970d3e 0x2f4c26187aa93cb 0xc2c0f481dd0d86) (w 0x30bc115430b835a 0x91426a848f01e6 0xda441c8117067e 0x2a1627385108d87))))))))) (q (q (q (q (q (q (q (q (w 0x20a42a28c450aed 0x9143618487096a 0x20e40ff82ff067e 0x141c5ca84d5022e) (w 0x1b0e18583691152 0x15162a284870969 0x4fc016822b091e 0x186419f824518a6)) (q (w 0x135408b883905fe 0x22a436181e9172a 0x1c0a247c30b06d2 0xa3431f86d312a6) (w 0xe941f1834306a6 0xa4a361c0870746 0x1a5c42587f50022 0x21c36183b1107a))) (q (q (w 0x1b244a986ae8d87 0x63c1a987cd0c7e 0xe8c1d2816b07c6 0x18f43574703810e) (w 0x254c06c81490022 0x1fd4423818f0526 0x20f434b869f0f9a 0x1c0e04387030762)) (q (w 0x1fa412a820d0529 0x1fa617f8bb31236 0x14445dd844d188d 0x2e5436982ff05e6) (w 0xa361f18343051a 0x1c623f4c1170fd1 0x172c2df828d055a 0x1dac2838ae517a6)))) (q (q (q (w 0x944da83de851b 0x180c25a83c301e6 0xcfc179869511d2 0x23f22dfc117172a) (w 0xd6c1f1820b0b4e 0x189c2df834306ca 0x1fa414684e70c52 0x1d643b5850715ca)) (q (w 0xc2c0d687ab0a0e 0x141428381ff091e 0x26943d7428d8f2e 0x1d1436182a7055e) (w 0xf7c24884b48b7f 0x1fcc23a813f078e 0xcfc5e682450baa 0x2e7c01b83650226))) (q (q (w 0x1ebc5cb8a591892 0x1d1438182a7055e 0x45c2df84e70c5a 0x16fe3b587b30f56) (w 0x172e17f8b191891 0x1d62361cb9f1891 0x14140d68bd30b7e 0x7a41858507091e)) (q (w 0xa42146c797051a 0x87c5ad430b8712 0x198c33f830a891f 0xc2c1c5818e8617) (w 0x30944ec8ab08617 0x16fe316859b0b22 0x1df430283bf148d 0x2b945e987190252))))) (q (q (q (q (w 0x2b821dfc5070a0a 0x2d4412284b5004a 0x2e5441c8619067e 0x13541df811706d2) (w 0x12f427643bf8ed6 0x254c3fd840f09db 0x305c36086d30862 0x11343d9877d148e)) (q (w 0x14145728bd30e32 0xd0c19f440f8a0e 0x13b2414c20d0e07 0x254c28887fb082e) (w 0x193c36484178166 0x13b622686630f9a 0x11343288847082d 0xec41c38290882f))) (q (q (w 0x63c20b869f0d02 0xe1e15687b309da 0x105e14988290765 0xefc5e983870e31) (w 0x141457281ad0f16 0x7fc0b4828d0ed6 0x2f4a1c3c7ab0a0e 0x21ec3d843bf810e)) (q (w 0xe841d783430c3e 0x1f3426a86970e8a 0x13b63b583bf17b6 0x5bc12c844500c9) (w 0x193435783930a22 0x2e54547863f05d2 0xaa41558343069e 0x27941d883af0efa)))) (q (q (q (w 0x1d144a983a10296 0x1a4432c87b317a6 0x1f3436486970cbe 0x13b4032c3bf17b6) (w 0xa343b581ad0f16 0x1eac1c381e90162 0x19fc34b841682df 0x1d62146c6630f9a)) (q (w 0x5be3cb850702de 0x82a1c3cb9b0415 0x28721c3c3871436 0x2d241c9c20b04c6) (w 0x30341c38628877f 0x296c61b83be870f 0x13b62348c24877f 0x25c2326c2610735))) (q (q (w 0x110c066465f973e 0x14003815e8d23 0x212e5cf83989053 0x82a1c3ca19070d) (w 0x13ec56f48fd8632 0x26d6121833e934b 0x82a185c1c10615 0x63c0a28a1b93fe)) (q (w 0x1a040a0864504a2 0x8445f0829301f6 0xd0c41c83bf0f5a 0x30dc3be808707c6) (w 0xefe3b581c109aa 0x3052523c00507bd 0x15842998c250b36 0x1414316883910f6)))))) (q (q (q (q (q (w 0x29b44e64a5989aa 0xddc3168649070e 0x6143d7871914b2 0xefc15682af054e) (w 0xe1e3b5816f17a6 0x24ac1dfcc130415 0xa52324cc370be6 0x190433f8329116e)) (q (w 0x8aa45bc6610cc6 0x5c17f849b0a8a 0x18640a0813d048a 0xcfc19d88a91072) (w 0x13541c3811706d2 0x2b41e3416f82de 0x5be0b787b2870f 0xd2c04381c107c5))) (q (q (w 0x158c17588f487c7 0x2eac00142eb8c5a 0x22dc345818f0cfe 0x4140818385104a) (w 0x23d22a2c34b1012 0x151410887ad0b36 0x130c0b483a7061a 0x21c1c281c1030a)) (q (w 0x1ebc15687190552 0x1df41f182ab055e 0x5bc302876b17a6 0x19b425e860e87c7) (w 0x1eb42a986b30aae 0x8441e483cd088a 0xa5421a8431041a 0x41400180470092)))) (q (q (q (w 0x63c0c8895301b2 0x1fd438387eb108e 0x1a5c34d869f0f9a 0xf8c4f283af02d2) (w 0x704316877d0696 0x5bc5e98087070a 0x166c5dd43e38ed6 0x1ebc2cb8b34888b)) (q (w 0xbcc1b284451776 0x7045748c490d86 0x21c0e087e90c0a 0x2f4c1f181170ed6) (w 0x19243d8416f82de 0x1ecc26a878b0c3e 0xd6c17b8b9487c7 0xf8e0b783e286b7))) (q (q (w 0x1ebc3d680ad05d5 0x8442078745054e 0x20b41d0830b102e 0x2f4c043877d0382) (w 0x103a056c61f0f62 0x1eb40b4859b11ea 0x25ac11c89e50f5e 0x1df4043834b015a)) (q (w 0x18140e0878b17a6 0x300c10540ad8ed6 0xcfc3d783650473 0x8343a282a7055e) (w 0x18b441683a10616 0xe440c742eb8382 0xa3614688c90617 0x1c64032846f070d))))) (q (q (q (q (w 0xa9c1568c2513b2 0x25ac3d7859b051a 0x1ec4043835b05d6 0x45c3c5861f17a6) (w 0x5bc1f18605015a 0x1963b5862d0382 0xcba056c1570015 0x102c2c8416f8d12)) (q (w 0x18b44d282630b46 0x9042a8428d8a0a 0x1eaa175c62d049e 0x14243ac406580ca) (w 0x284a1f1c7a1070f 0x754385440f8c5a 0x11245fe4445839a 0x130e28387588893))) (q (q (w 0xfdc59b406580ca 0x15165638c250b36 0x1ea22a9c34b0f65 0x1d0a2b1c77b0696) (w 0x30842f44605839a 0x26342c646498bce 0x26d40a0466d8c5a 0x18b4336898a8d13)) (q (w 0x1b0e3168aee8cdb 0x1d0e1e385a1146d 0x160e2c585831301 0xcba032c0650f2d) (w 0x107a3f4c39705d2 0x178430b482d92be 0x23d60da8740916f 0x82a4b5c4fd0c51)))) (q (q (q (w 0x26d6125898d84fa 0x1d1404381b517b5 0x27963c587a10eb2 0x1e3c3c88ba30f25) (w 0xdac3e9820a9427 0x1c2a3e9c3b906e2 0x1d7a52cc1b5037e 0xa4c0c78a6d9792)) (q (w 0xeea547c6470cce 0x8241704ab183ea 0x2a143144ae1840e 0x29640e5870c950b) (w 0x1e2404387528397 0x2c160ef83b894b3 0x1d1c3ad814b1329 0x52e0d681eb03be))) (q (q (w 0x19259ac3b700c9 0x19144f24b498772 0x9541488ba98d02 0x180427e841d0b22) (w 0xb4431486250416 0x166c1db82a705ae 0x77c3b58ae50c5a 0x1945a481eb03ea)) (q (w 0x139c5b387ae9757 0x1f3445686c90a22 0x6b44f28b678cc6 0x2c3c3b581df03d6) (w 0x2cd403282a703ea 0x2cd63d58b491756 0x16fc61289d91061 0x1f4c0fa83b50416))))))) (q (q (q (q (q (q (w 0xdac1b8862d0b36 0x1922dfc065166a 0x199c4f247d39562 0x20c658785110da6) (w 0x1b843eb865d0295 0x1e343db871b0eda 0x23e429888310f46 0x19b4314862509ce)) (q (w 0x6b40f5820b0b46 0x1dac1b583710776 0x19459a83750b7e 0x23820a5c7d30a0e) (w 0x217432ec625083a 0x1f4e167820a8cdb 0x1afc0df83911131 0x10c235fc7a10e32))) (q (q (w 0x1afc3c48a130d72 0x4cc25a83c90eb2 0x14c402d87f302f6 0x17bc47c840b13ee) (w 0xa9c1a18625134a 0xa042838ae5076a 0x100c141827d0b1e 0x2c3c31682e11856)) (q (w 0xdc41b5814b0fa6 0x1943b58b3506ea 0x30ac33687ab0b7e 0xed43e982e10506) (w 0xdc41b585bf0296 0x4ce032862d166a 0xeea0a5c1f513a5 0x7ac1dd428183be)))) (q (q (q (w 0x2e8454488a48b7f 0x82c131859f143a 0xdd41b8836b0c5a 0xa0614085bf076e) (w 0xdd60ef8a9b0415 0x12ec55786d30a1d 0xf04215803d027e 0xe6441484fd02be)) (q (w 0xc7c18c81ad04aa 0x1eac23883e90c02 0x18941dc820b09ce 0x2b94153859b0c52) (w 0xa0416b82d106ea 0x1dac09989410296 0xb5c168883f00ca 0xf609980650502))) (q (q (w 0xb841318ba11855 0x2c141dc83b703ea 0x4cc032862d1282 0x160c207414b807a) (w 0x20fc1318c2b143a 0xdac31689fb0b7e 0xa0603281330296 0xa0441f836b0b51)) (q (w 0x4cc032814b0a0e 0xa060fa8a988297 0x312c12a859708bd 0x63c0a287af0736) (w 0x2b94587875916ce 0xa9c1dc81ad0f56 0xdc42838281076e 0x1dac099803d0296))))) (q (q (q (q (w 0x6c43a3403d80ca 0x166c47e86248267 0x1974314414b85a2 0x52c17082831856) (w 0x7d44a0862d172a 0xf41b083b70772 0x2ea4149414b80ca 0x2b9438c87af0562)) (q (w 0xd845ae83b686eb 0xf6032803d0296 0x57a032c23f076d 0xf20a5c3991102) (w 0x6ec396403d8a0a 0x187c3d843e98382 0x74c392445f8f16 0x1f4c38445838382))) (q (q (w 0xcea2cfc1bf0376 0x2ebc1cc8881171a 0x16a61db83b903fa 0x16fe0dd81b50e45) (w 0x16fc39281c70e75 0xedc16d81fc8b7f 0x13043d442db8772 0x2f0c105465d8e5e)) (q (w 0x1ae61af866d86b2 0x144c35fc44b0f5d 0x2f4c4f287cd0d92 0x139c5cb820a9063) (w 0x27943e686c90a1e 0xf435c8b171062 0xd7c1ac850b0512 0x279435f8b668d73)))) (q (q (q (w 0xedc2d482a717a6 0x142c144803d05b6 0x131c56745a98d72 0x17fc4ce86270c4a) (w 0x7f416782d50416 0x16a41b183b9076e 0x16fc2858289007a 0x16a62858289007a)) (q (w 0x1ae642e81ef161d 0x19b61af83630cd9 0x143c28984e70d71 0x20c60f78a9c8d73) (w 0x171c149855d0ce5 0x1ebc3d987f70562 0x3f407f80490e32 0x1cc40c8818f0862))) (q (q (w 0x191c3338707115a 0x2c3c36986c90d9a 0xa2401e88310d72 0x2f4c10580870a16) (w 0x169c16888d48093 0x157631689a51062 0x12628580490416 0x122339c4c10f25)) (q (w 0xd641b1835f162e 0xa2401e83230686 0x18a2024c5a90a16 0x273c14946b982e2) (w 0x2a1241fc6470cce 0x142c2ae8283161e 0x1c8426087088abb 0x143c288865d089a)))))) (q (q (q (q (q (w 0x229427389f4914b 0xa2401e82e108d6 0x7bc369855d0a16 0x1f7a2aec3b70772) (w 0x139c30d86291552 0x2c3c28985110976 0x1bcc2ae82d70496 0xa9c572883f0da6)) (q (w 0x1241dc83b703de 0x16a42858289007a 0xd641af859e8093 0x1240d683b90776) (w 0x1d642858289007a 0x15762ac8a5e8093 0x12628280490f2d 0x28022cfc35d14d1))) (q (q (w 0x141c02442cf859e 0x16a6339872a8093 0x144432e844b0fbd 0x1c92339c50b0a1e) (w 0x1c2241fc1bf03a2 0x20fe41f870d0376 0x23563d080790e31 0x1c6446a82b10525)) (q (w 0x2c3c40048fd8f5e 0x8245cc480195ca 0x273e00d891a934b 0xb6a4e9cbaf12e1) (w 0xd644fa83b902e2 0x26945cf83990416 0x9455c42db88d6 0x12e24d2c33f0972)))) (q (q (q (w 0x2baa2a6c33f0a9a 0x284e0c8818d010e 0x267430b84d10aed 0xac43d7499d86c6) (w 0x1b4c32382930e32 0x2a165728b0f0a26 0x26941228b510c2d 0x267230bc33b067e)) (q (w 0x18ba4cec977130e 0x1244c34a898a86 0x81c2474a998752 0x2aa65d783b6891f) (w 0x2aa443fc87f0415 0x191c60e83b69553 0x2b9458785130da6 0xb6e47882da955f))) (q (q (w 0x150c2a08b7f067d 0x15062f988cb10f6 0x2ac63d7844b0f41 0x284c3e686c90a26) (w 0x284e07d88011492 0x2b3e1d4804912ed 0x2bae0c880870f41 0xfbc2a389e109c9)) (q (w 0x284a2a3c4b30972 0x2c161d4804912ba 0x290a59ac57d0c51 0x1bd425084ab0802) (w 0x139c2218b350bda 0x4bc28785130052 0x19843e686550d92 0x15d407d81bb15d6))))) (q (q (q (q (w 0xd8c1af833312ba 0x2a640dd8b050686 0x2b3c1d480490c5e 0x28f4032820a825f) (w 0xea402489a516a2 0xcec17b833f159e 0xfbc2724065825e 0x25fa250c4b30972)) (q (w 0x257403244ab8be6 0x25aa032c3a90092 0xf0410585a31062 0x9454280e709ca) (w 0xd0447b820d000a 0xa241d480490a16 0x82c5a88a3c81cf 0x4bc094848301ce))) (q (q (w 0x1941b1835f06b2 0x39e0dd8a99159e 0xfbc2d1831309c9 0x39c25984b90416) (w 0xea402481290a16 0xd7c1b18359025e 0x2c6c389406580ca 0x39e3c9878f0f22)) (q (w 0xea4024895d00c9 0x12ec43d8b1680cb 0x4bc1b18b16825f 0xc22032c12900ca) (w 0x1b1c4b8899d0632 0xa245098617134a 0xc22097c3a90092 0x187c3de431391da)))) (q (q (q (w 0x22b414985c314b2 0x1b4c36687af0c8e 0x1894153850f0b2e 0xc241898b1d09ce) (w 0x269410686c716a2 0x124509833b067e 0x4be09782890752 0xd7c189cafd0415)) (q (w 0xfbe097835906c6 0x8ac4b880070611 0x18642ff8b5b048a 0x187c3e245759376) (w 0xd8c2ba45c38b52 0xfbc25d84c10b86 0x2a640dd81290512 0x2572032cacf00ca))) (q (q (w 0x1941f7c3a90092 0xd7c5da800a80cb 0x2d2c49a820b0d8e 0xe6402c8b190b12) (w 0x2b3c2bacbb305fe 0xea4024862f0512 0x1ae41cd45c380ca 0x2ebc1068aae8c2f)) (q (w 0x2aa232ac33b067e 0x49416a8baf123a 0x195632a80fb1002 0x1ae61448363140a) (w 0xeda37ac2d513a5 0x82a32ac2890caa 0x2d9432a47bd86be 0x1ae656786b915d2)))))))) (q (q (q (q (q (q (q (w 0x7f450a817113fd 0x92c4b88baf173e 0xd8c5028a4b1376 0xcfc11f8b9e8f8b) (w 0x2c5a400c3b70676 0x2b3c35c84bb0f8a 0x6ec094850b0512 0xfbc2e180651532)) (q (w 0x38c54340658eb2 0x2ed41cc83970676 0xa0c17043ef85fe 0x1ae608489368b87) (w 0x236a3e2c5611375 0x3b456648db8ab2 0x12dc259833f004a 0x8aa48ec117172a))) (q (q (w 0x269425c833f07b2 0x9411543d9822e 0x25ae0fa83b8926f 0x26764b88b7516b5) (w 0x292415387cb0e11 0x270439847cb876e 0x19439849d380ca 0x120c5a88ad09427)) (q (w 0x142c08b8b950a9a 0x284c4e9862f06c2 0x8aa2a6c3a90092 0xef409c82d5005a) (w 0x120c450837503ea 0x2e5419f89a5041a 0x25741b08289022e 0x284c4e983a90092)))) (q (q (q (w 0x297a1bac54d1532 0x6b41dc43bd8562 0x274e4a487448a9b 0x257448e84bb025d) (w 0xd841d480490512 0x2b3c50983751532 0x4be50983610a9a 0x4bc3a983750ec1)) (q (w 0xdd64158290825f 0x28cc2a489e710fd 0xedc31782ff1406 0x170c13e86168a93) (w 0xedc2a482db05c2 0x195216dc3b903fa 0x1244dd84bb12ba 0x4bc1dc81ad0752))) (q (q (w 0x11c06c80028c2f 0x1f2c0c781910426 0x1bcc32386670526 0x1cd430b873911b6) (w 0x92c16b8737159e 0x1c240b4807505b6 0x124285828903fa 0xa9c1c280650752)) (q (w 0x4bc1dc81ad076e 0xe6c27387fe8427 0x2c3c572827d0c52 0x1bec45782e10b86) (w 0xedc1d480490512 0xb6e09783b9035a 0xf6230bcad50cbd 0x9f4314839b15f6))))) (q (q (q (q (w 0xb6c30b82e10b86 0xea402482890a92 0xb6e0978213076e 0xf6610281171001) (w 0x84e09782db0426 0x9b44bb8b9302bd 0xb545d783970732 0xa241db82131492)) (q (w 0x19b409783a90092 0xd844b54213825e 0x1bec16b861685b7 0x2e8450f4549876e) (w 0x2b8410585c304fa 0xedc4a0854907b2 0x1c941b083ef05b6 0xa24032812f0426))) (q (q (w 0x208a032c3a90092 0x8ac0028b7b02ca 0x4be49e8123067e 0x2a109cb230b91) (w 0x39c39542db96f6 0x2a452b800a81cf 0x8ac58343d980a6 0x28240d443ef800e)) (q (w 0x1ea22a4c12307de 0x1b22e4c72100f2 0xc7c626406d850a 0xf4628483d0850b) (w 0x193230bc28911fd 0x140c420464d82b2 0x197e2db87e28cab 0x10aa336c1d717e9)))) (q (q (q (w 0xdc44b2442b81ca 0x1c862de8ab48df7 0x2cc22b7c56f17e1 0x193414647618c5a) (w 0x84e2838212851b 0x2f8a278c1e909e1 0x141c2a4464d837a 0x1f2e28388448a93)) (q (w 0x82a3f1c5b913f1 0x241c24e47ff914e 0x2aca24ec123032e 0x1eba415c9c3003e) (w 0x9fc10548418902 0x1c4c0e8872a908b 0x21fe5708b1c83a3 0xee2453c2d5169d))) (q (q (w 0x1ef440048af86b2 0x1ecc46d87ae91ff 0x22b4483c7ad0e32 0x2c5c58785130d9a) (w 0xea4024895d12ee 0x1940ef81e3035a 0x24761d48049130e 0x200417e849d1861)) (q (w 0x24f6091833f0676 0x2c9c25c843b0c5d 0x2407480ed1046 0xcec49e8309000e) (w 0x11ac43f812306c6 0x1504255430983c6 0x11ac19f83090c5e 0x124144891d06c6)))))) (q (q (q (q (q (w 0xc2603281230752 0xeec1418b231379 0x22bc5dd8acb0772 0x28241af81188507) (w 0x12ae09181a90a92 0xf6416788a70415 0x22bc14184ab1416 0xa0e09181a50352)) (q (w 0x6a4029811905b5 0xeea1ecc123034a 0xd042f186250b86 0x2c8c00589c3003a) (w 0x48c0d281a900a6 0xfba255c3d906be 0x18bc25584850a8e 0xd841af81230506))) (q (q (w 0xf641b1898707b2 0x142c02480650612 0x1f12141c3a90512 0x16dc205430989ae) (w 0x21421ecca1f0b1e 0x1cc226bc39b1542 0x15063ac8719036e 0x1c922a3c1b70e15)) (q (w 0x6bc2a345499296 0x21143ff45478a92 0x15ea3e2cbbb0b46 0x1d6a422c2230b7a) (w 0x4ce0e5871b0266 0x1eda428c5b90b1d 0x1db60f181e70eda 0x1822453c1af0e8d)))) (q (q (q (w 0x1fac05a860b025a 0x2b9c37986eb0ca6 0x182e2ac812d889e 0x2cc039814700c1) (w 0x199c32987070316 0x4b437986e90be2 0x18603b844f0b8e 0x1ce0d2899302c9)) (q (w 0x1c820a3c35f091d 0x2a0c5c35f0586 0x17c60fe848f93f6 0x22b43d688410f65) (w 0x2b943ac81910cc6 0x15640304653835a 0x1da43a7873d0e1e 0x1dd43b787730e4e))) (q (q (w 0x7cc11786530ee2 0x2eec2cb85f105c2 0x49408e86f510fe 0x24f440080fb022e) (w 0x2ba40d682a7076a 0x1ef2030c62f0b6e 0x2ba403083b7163a 0xee41af87c480c3)) (q (w 0x18ba030c061115e 0x1864c380610aea 0x1822f8c55914a1 0x194e22f80619616) (w 0x4ba37ac9a112e1 0x48c0ec833f047e 0x1c3e14187aa825f 0x1bc19f805f1259))))) (q (q (q (q (w 0x13cc2c0857f047e 0x189c31282e102c2 0x1d5a02fc3b7147a 0x1d74392870d0c16) (w 0x1e82037c75f0ec6 0x5863d987af0c16 0x2b9439887190f5a 0x7ec055805f0bde)) (q (w 0x4bc38781f303f2 0xedc15386f50602 0x1dac4ae81ad0c5e 0x4b202fc65300c2) (w 0x1f5c51e80790bde 0x1e8c399820b0e36 0x78c3b687b70f72 0x1ba030c1ad03ce))) (q (q (w 0x582037cae514da 0x1cc438c87af0562 0x17bc096cae50f5a 0x1843d581fb00c6) (w 0x17c1ac836106be 0x6b43b5828312ba 0x1e841588b9c80bf 0x22b438c87b30f5e)) (q (w 0x12aa030cbdb0cc6 0x216c293412f87de 0x70c38641618996 0x70e2a385490e76) (w 0x4b21f7c05f0771 0x170a096c76b0fa6 0x13dc31485271526 0x4b43e981c28957)))) (q (q (q (w 0x17bc2fc87ab0956 0x22bc14183bb00c6 0xd7c097836112ba 0x1dac329805f07de) (w 0x1e442ae878e80bf 0x1574386412d8f26 0x17a097c7630eb6 0x2d64105405f9616)) (q (w 0x25dc4c3805e87df 0x6fe0df892280bf 0x4b2255c25d0415 0x4b638985a903a2) (w 0x1282045c08b17e5 0xc0408e85eb092a 0x1fb20e8c485149a 0x160c3aa449586aa))) (q (q (w 0x90c11543e987d2 0x4644378b068943 0xbf408e88f68233 0x22a44378a208997) (w 0x77443c45478212 0xbf44828a208a93 0x15fe1b286688abb 0x9861cd82611095)) (q (w 0x1cc2329c05f0f2d 0x1dac3d687ed06aa 0x132c00546698ca6 0x10cc38386068997) (w 0x1c8622580870e27 0x2aaa334cb150cd1 0xfa4391872782aa 0x19a40d681cd03a6))))))) (q (q (q (q (q (q (w 0x2a39ec65300be 0x24943a7c39905fa 0x16dc5df89a48ed3 0x1dac3f683430b2a) (w 0x1641cb853300b6 0x194c08b8a4f0f5a 0x57a2cac7690e7a 0x22241c288530a8e)) (q (w 0x151e39e87690b2a 0x7fa2cac7031029 0x7fe1b286890afe 0x165c11587030dd9) (w 0x1a54248862b03fe 0x23dc259848715f6 0x56408b8a4f0f5a 0x142c02f800902ba))) (q (q (w 0x12ec3b484cb0ed6 0x7fe39e86530a8e 0x8ae0ae81590e75 0x8ac44480ad0e75) (w 0x7fc0e681c10ed2 0xec20ffc7af0ca6 0x45c33444cb95a6 0x1bcc35085948a8f)) (q (w 0x8343d6876b0f92 0x1e5c30387f50526 0x2c3c3b380710ed6 0x17c0d580890136) (w 0x10242db843c8137 0x112c3d0808d811a 0xef438c8a750886 0x1c622bfc559055e)))) (q (q (q (w 0x2362218457011a 0x25d4296896d0b19 0xf3c04686070db2 0x2361e484090b6e) (w 0x120c04687210f41 0x12dc1e4845f0eb2 0xabc2bf84bb0966 0x17c3cb87ad0b2b)) (q (w 0x7fc2a3809b0ed6 0x27f445f87088137 0x7540e081d30eb2 0x17c04d81ad0f2e) (w 0x151e526800a8137 0x18ae07781e90271 0x132c27482570d59 0x1e2c3a283a1138e))) (q (q (w 0xcf410684a10c56 0x1cc400583010212 0x114c3b5845f0e32 0xd541a9834f08a2) (w 0x1fb41de8a750686 0x1dac2ac82af0213 0x12ec2a3845e84af 0x26c0ff87ad04ae)) (q (w 0x299400542578ca6 0x95c0d681c10eb2 0x1d5204dc09b0ca6 0x1e4389425791ea) (w 0x7743d08719161e 0x6a424183c9011a 0x45c2ca84b3096e 0x15fc25d84c10e62))))) (q (q (q (q (w 0x14c157845f0f5a 0x7fc04d87970ed6 0x25bc084408d80be 0x1eb407180eb0ab2) (w 0x2343b582af0016 0x17c0ff809b0f2e 0x54c0878722811b 0x4263ac80530352)) (q (w 0x4243ac81190015 0x6b40e681c103a6 0x17c04d8797011a 0x17aa046cb0b0f5e) (w 0x70439d409b8906 0x1d5a084c257039a 0x1d720ffc7950382 0x1e5a12bc79b0382))) (q (q (w 0xfb41ef433d8382 0x22e2dc808a86a7 0x2dda046c08d0f65 0x2ae424383c30916) (w 0x122e2bc83c688a7 0x16cc1638217053d 0x15c401d84008943 0x1ae100806a8077)) (q (w 0x1d62100c0591765 0x2b5c217433d867a 0x1c92274c5ad0916 0x12aa2a3c75f092a) (w 0x12ae15182a5048e 0x1c4c78487121d 0x15c6003882a890f 0x26a2bcc57312d1)))) (q (q (q (w 0xc045a6409b8bf2 0x1246248813a8aff 0x165640a82af10c9 0x1bb22f5c2bb1371) (w 0x4d443d46538b2e 0x19a61088824826b 0x26ca344c1c90e11 0x73c38546958242)) (q (w 0x19a43dd4703838a 0x46c46646698f06 0x1a2634487228237 0x1492086c10d119d) (w 0x131442b471383c2 0x1cf61f684ae8e43 0x3e23b3c15d1241 0x1da609d81410636))) (q (q (w 0x1a223b7c59b1315 0x18cc3bc46898e06 0x7c00d84b68ee3 0x6f40d9870a8ee7) (w 0x12dc3b983de8e17 0x1d6a3bac1231046 0x11ee41f873308f6 0x1cca0ffc1ff0f45)) (q (w 0x1f163cc87bd8372 0x1f2638c81d50f2d 0x1f4e3ac81b30e89 0x1d0439681af0ea9) (w 0x20fe0dc87229057 0x1f42420cac30f2d 0x2a3e8cbdd0202 0x2652180c0910602)))))) (q (q (q (q (q (w 0x82a425c44d109a 0x262242bc2d905a6 0x14a2437c423084e 0x19b448b487988e6) (w 0x21fe585876a8cdb 0x27aa354c0e50d51 0x40448848898a0e 0x1dcc4be48a98376)) (q (w 0x20fe0d9883e917f 0x48c41181710351 0x19541f689da9047 0x11cc0fb852887db) (w 0x20661ea88188cab 0x48c0b28a47096d 0x6cc3ad41658eea 0x42608487990e8e))) (q (q (w 0x12cc55b80e50bd9 0x2336436818c8eeb 0x23d631682cd13b1 0x2cf2077c0ef14c5) (w 0x278427e48f78b36 0x24164ee8531084e 0x113c29481e50e31 0xabc1aa89b90886)) (q (w 0x1ebc3b587310ab2 0x261c58583ed0f5a 0x13fc42d87a112ee 0x265438c490f89e6) (w 0x1cc434b86550f9a 0x24761a587d1075e 0xa9c07d80871079 0x2e3c47b8ad70ed6)))) (q (q (q (w 0x1cc2492c4ff1452 0x183c38c812b0caa 0x1fac4ca89d302da 0x1a6434d87cd0cb2) (w 0x2f641d083af0d2e 0x113c1e488988257 0x195408b8719096e 0x156409583550e62)) (q (w 0x24743be89250f5e 0x1d645ec89770f5a 0x13dc3a283a1121e 0x1eac42d84ff09de) (w 0x139c3d087b30f2e 0x122e2d6848a8257 0x1eba32cc3c11489 0x44442384e908fe))) (q (q (w 0x20dc1d787310d3e 0x1d143be83a10696 0x5943d087b30f2e 0x108c1c284e70236) (w 0x19644b3848d09fa 0x596095850b120a 0xf7c038802d061d 0x3ec33384b717b6)) (q (w 0x29744f886d3054e 0x1ebc225847f0ab2 0x20dc38c87310916 0x1d641d08bd91096) (w 0x1ecc3cb87450f5a 0x13f421181650f42 0x241432c8967091a 0x596095850b09ce))))) (q (q (q (q (w 0x5e44588be501a5 0x1dcc046448b8282 0x48c411882709d2 0x27dc4f744e989f2) (w 0x208e2cd85ad0d33 0x20de3d78c5710fd 0x1df43d9834b1046 0x273427487970f42)) (q (w 0x13ec09584e712ee 0x112c3af489982ca 0xd3c31b48b18eae 0x27c41c58631075e) (w 0xf241e584b701f6 0x16e44c5852d12ea 0xacc2e0876b0b2e 0x1b6445682af0572))) (q (q (w 0x1b243668a5d0d42 0x112c23f85590da6 0x1eb43ac88230f5e 0x27343d087b30f2e) (w 0x22644bb84fb09ce 0x27b20b2c12b02ca 0x2cdc4c44631824a 0x35c46046378b36)) (q (w 0x5b41a7808300fa 0x199c32d83af17b6 0x1b4c15c82b30d42 0x112c23f885513e2) (w 0xe845ec86370f5e 0x1ecc3cb87450eb2 0x241428384e70f42 0x1eba041c50b0cb2)))) (q (q (q (w 0x1b3445687a1128a 0x82c18b813f0ce6 0xdec2ab83ff0952 0x1fc449d85e9048a) (w 0x165c2d18621130a 0x277429889d507a6 0x18b427c83c709ce 0x4ac0b2808309f6)) (q (w 0x5b62fd820a81af 0x1b2401e8b170a1d 0x63438c87cd059a 0x1c6215cc50b1096) (w 0x2c5c03b803d11ea 0xae41c58887107a 0x12d215cc2a70a16 0x275c15c80fb13ee))) (q (q (w 0x1e84316859b11ee 0x166215cc5070eb2 0x63c2088a8d0dca 0x14ec1e5828b15e2) (w 0x165c4c5852d0a72 0x1b6445682b3128a 0x1b3452e86670e0e 0x11fc2ac86d30d92)) (q (w 0x1eb43ac82b90f5e 0x35c3d087b30f2e 0x20c27d84f9078e 0x4ac0b2862d0a0e) (w 0x72438c408389ce 0x13dc29487451526 0x6b43cb87ab09de 0x7343a240d78106)))))))))) (q (q (q (w 0x4ae06b80830f2e 0x166c2d68699078d 0xa2e27c84fb02cb 0x13a4413848b0275) (w 0xcf408880391616 0x27344bb88410f92 0x6b406b812b0516 0x13fc3d540d78106)) (q (w 0x35c283833d01ae 0x15f455e40838106 0x48c51583790c5e 0xe844d3894881af) (w 0x35c3cb87450eb2 0x137407d8135035a 0x185442d83f715ae 0x21ec1a185f31256))) (q (q (w 0x4ae24685f315a2 0x1e5a145c9db01ad 0xd0c3d587a1106e 0xfa41b783be8567) (w 0x2b5c14582b30f56 0x13ec4e6856d07e2 0x25dc5ab812b09ee 0x1854495887b09ce)) (q (w 0x20ea095c0830be6 0x2bca145c4a90d52 0x244a159c8150c86 0x17cc32c89051462) (w 0x165c4fb42b989fe 0x11fc36688ad128a 0x155c3d587a10f5e 0x166c5f30c2a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2139948428184489377798),(6,1188999232510689289),(7,100957333674368742474727496),(21,1080987069898670224),(25,65289410570967669760229511),(29,4888595568657767060404891605606545),(30,123160269013145),(31,515043509754858294182025461899),(33,91284893901607603404111910),(34,100948405351157325292437574),(36,1004403328727646255),(42,1071953480082833547),(46,8781713152855103619244),(47,136354341593271),(48,337599989004007162401485671907077910683662),(49,16376037544),(50,869295344000442415),(53,37222846517228018622968136861435986064),(54,130302598029450),(55,337599989490908791126102832523629985792030),(57,591802441024309842102954672274),(65,74962366929141110404546619),(69,96768768483467),(70,74962256289212361784475745),(74,8191142586633432547473),(76,96217938935951),(77,16309199026),(85,927837191354318991),(86,842259452384067718),(104,3099395317538511470598),(107,5050921697270826001970990920433815),(115,5030631862444568748933782104916024),(119,7969714102104837218440),(131,8191196629278802469006),(132,1008911880251736097),(134,932333094467477639),(137,100616656593031),(140,569519520206555583657253429382),(141,1094496769738530963),(143,828762947891486858),(149,73450434891371728134996027),(150,5030631862444568748933782104916016),(151,41210611520316187947307356373102362654),(153,1008893188419747873),(154,9187573042174869315735),(163,8929264569304701395113),(165,842270997457633426),(168,1292558934397468686),(176,1013431976513372320),(177,123709286916303),(178,8966203109393057824972),(182,134706483265704),(183,16624574905800796888285198),(196,299598114081900267279946555406),(197,1040437629077020841),(223,12987016787981636984849),(225,711654513233231905),(229,711654512695975969),(232,74962366942655206277709971),(237,1013431974499704989),(255,8265069192108837552161),(256,1094477526070419595),(257,222104838832168),(265,824246703410528401),(268,8781442908838773792903),(277,842258351797813276),(278,1049465169229701263),(282,1071971074416189575),(283,62481180028240835303127263152886644812),(284,8892402599207177093277),(299,8486367051903113371681),(303,130857051742381),(304,842273746907775115),(307,102816082534539),(320,106114214731921),(321,106115153797167),(322,134700644655253),(325,9187573046024837996695),(326,122608097271965),(334,1076466425558990991),(345,34231515393912578560979619022712987680),(346,14905478146905801555985),(347,11806208971389213605905),(348,75264598393054716403237020),(358,338961617621994308472077147131550519492640),(359,106114483216529),(365,828762946549178506),(366,7084382987553988771984),(369,1080969475564880016),(370,31435871654542306642878486),(373,1040455773703315625),(376,4316799350066922192914),(384,73448995856160250357997706),(388,75264524646616316373377207),(389,10551803346181526118414),(391,8154384215269987958920),(393,136355683664040),(414,105563720261665),(425,1035942827086372998),(429,133602945179801),(442,14508844018487257410519054),(446,1116998273120780440),(447,9150454355355659141272),(448,11806208971939372072977),(451,14966972446),(457,1089973926376145064),(463,102816283836555),(467,2250764014361208225820),(469,7627097171416228316220263823319101),(478,34155991763778151293124625),(488,1085481323139948679),(492,8929287105445987958922),(493,8523395675534191083655),(497,14965915678),(500,864778000075071521),(502,1013422079834579097),(503,869295895233290408),(506,16175014092),(509,75264487744095128357609640),(519,1017936125158047882),(523,6491118844266153468700924303376398),(527,130857051988138),(533,12550594707),(535,16175136976),(540,8818557095910674391200),(546,702640713217089569),(548,12987052816778924777545),(553,73148498588871348504903814),(556,1013429227197423769),(557,132505379938511),(558,116562259992721),(559,1982650),(560,87421443301514),(561,133605830647955),(562,1085491220020134095),(565,16712081601),(568,134702725243050),(573,1008893188151312417),(575,12987016787981905813536),(576,13577348635934797389872),(579,133054799724679),(583,102814874484870),(584,65289853522512868277403784),(586,299615645461891771488432029721),(590,4908892825985181278941840764264594),(592,1085468127255675049),(597,71937986182618902122774670),(600,73148203413947873143996562),(609,1826846),(610,15101272268),(613,19647258394225192691089440),(619,102815746990214),(620,1013431976714248337),(622,1121520017173250208),(625,1121523314298642585),(630,132505044123793),(632,1013431972486389905),(634,123709890822301),(650,299615645461932318729022152721),(652,16175087786),(670,1612416766616059942),(671,1612398074918617126),(672,86871620321313),(674,1974448),(675,39880044870635198900265773264640671774),(676,8191196629278802469009),(678,12953518113),(681,136343804387383),(686,69520134534379144305860742),(687,36271648864101102147436584),(689,9150512902143969075257),(691,8892402629994106716329),(695,75264524651099022461124785),(696,1089993165681844359),(698,73451062121189985247223982),(700,1121515067961434281),(701,74962256325246109491724454),(703,133605830877331),(705,711652310518341665),(714,34154552733070276633559054),(719,136903694672053),(724,9150422813660022513722),(727,1121528814205984976),(733,71939609680756518627426438),(735,711654513232846881),(737,8855504605810728960144),(740,9150512881256066572303),(741,1094477526070403222),(747,38219077798237607464932362195090923552),(754,136905506840755),(757,34155991687204313848086545),(760,299615645646426783814875996192),(763,1121529911972421813),(770,7600761173241754034209),(771,1020099166546597742856454406176),(773,20106926475566457804592032518426992654),(779,1080969473349263407),(789,55616380669045303061651592),(792,999917878022430855),(793,1116998270905163831),(794,216055242899462),(795,136355616964808),(796,213310893555784),(797,222652312666118),(798,224851335921670),(799,224853617901608),(800,3449143),(802,3514655),(803,3547439),(804,9003105606937009897652),(805,3350793),(806,2398328957001978265617),(807,3481873),(808,3514641),(809,586820152796741659992583954464),(810,8302034751047320412305),(811,14206428078128464511811598),(812,123160135016604),(814,9150512885652569923662),(815,999912930488230030),(818,136905573728409),(819,3547423),(820,6288141257870824601636739226157103),(821,490934144315260968),(822,4868328008591192912064242821341323),(823,3187015),(824,1004405532986228875),(825,871584749913088801011032358944),(827,164380478373928),(829,1094507215367856330),(831,3481903),(833,34155991687194967395319822),(834,15973752991),(835,3383607),(836,702645114417717281),(839,3547447),(840,5903611203607747166289),(841,106115221545129),(842,999887088877969543),(848,3547457),(849,911160443089511307411196608584),(850,7121280982050149761170),(851,130857722667147),(853,999917878626377875),(854,3099395317540793450536),(855,1837521980522823709),(856,1035941177416278159),(858,3187019),(860,828762948898070675),(861,2941263),(862,3481935),(863,131947905556559),(865,124259780747437),(866,122055857741895),(867,1035943925054292115),(871,13614206086488030568480),(872,29319698112917294823981078),(876,3383655),(877,1657439569421598768),(878,1400676115538296870),(880,8265069165717538734161),(881,490943492311810092),(883,977397129965658290),(886,299615645646426766220542205984),(887,1950089428668399638),(888,133603213631642),(890,8486331036855090684078),(891,1013431976244854934),(892,36574286156395326617550880),(893,123708011520153),(896,100615985488010),(897,702640711069343769),(898,1013431975707648145),(899,3383631),(901,702640711069343775),(903,123158255820847),(905,8302034753247350349977),(912,123708951330976),(915,999901932352168093),(916,1116992773347090489),(926,999917878626623689),(929,1071980970356891848),(935,842273745968119942),(944,8228076619823022727334),(947,1013412731167056011),(948,534854175943384603354314457224),(950,72542670403805058888892465),(951,1085498367248285900),(952,9150449851754151936057),(953,122060287369351),(954,73450582469827917707165878),(990,8264825944946159919135),(994,8265006119719660691487),(995,14832836817),(997,87971601784974),(998,3383583),(999,1445673074652561422),(1000,19647258425742143007178777),(1001,86871888109601),(1002,1364647868610920486),(1003,9150621011627119288416),(1004,9150621011629736509529),(1005,69518842983037269615321177),(1006,2629935),(1007,9150666047626010296409),(1008,6420237140058287759494),(1009,842269348726972551),(1010,1950094376537817120),(1011,1292568830941724704),(1012,11437823592292419944470),(1013,3449209),(1014,299615645461891771489036132384),(1015,36574286156377732283760672),(1016,133606233923782),(1017,14564294809),(1018,3383599),(1019,299615645461932312132019552281),(1020,36574286124865180886564896),(1021,12986944725439260139551),(1022,13872496542763753201752),(1023,842273747176341672),(1024,7121285486749557293206),(1025,1914087023150120998),(1026,824256599686439062),(1027,74962256325246109492125894),(1028,16926990841650492131688462),(1029,1950076232918056974),(1030,102816082608270),(1031,11142297321521979711530),(1032,12550619179),(1033,3023151),(1034,11806425149669892284448),(1035,34155733428283682287116320),(1036,999911280952418439),(1037,1008911880251637793),(1038,1094477525801844870),(1039,13893165158),(1040,71939388301816535211712654),(1042,11437526296992653131814),(1043,122059818082454),(1044,86871888846983),(1045,7084261378817700397089),(1046,73451025209694036388372614),(1047,837771247731761298),(1048,106114483200145),(1049,1013416029701980302),(1050,1891538234929102862),(1052,136904768422041),(1054,19647258394216945615552526),(1055,702645109115854879),(1056,105563317608481),(1057,999905230819901593),(1058,74962256293718160435437736),(1059,3514721),(1060,2892097),(1061,29319845682366284873023505),(1062,1292586425543950368),(1063,1013416029567746188),(1064,129757540114602),(1065,86322065752122),(1067,132503232192657),(1068,123708950970521),(1069,15101305032),(1070,120959232483488),(1071,106115288629401),(1072,123705796796494),(1073,716152614698401870),(1074,1445681871819423758),(1075,279794095952431733781381193750),(1076,19647073926779507122053142),(1077,1292563332980850710),(1078,1292563883072208918),(1079,9150670554528803823816),(1080,106114617548960),(1081,15503966383),(1082,9150593972441799458873),(1083,8191286716664982528139),(1084,8302034751047320469649),(1085,136905506881720),(1086,1949921),(1087,1818670),(1088,12550815883),(1089,2892079),(1090,1589797059895279630),(1092,127008089825415),(1093,102815008776326),(1094,129755929600175),(1095,132504104665263),(1096,133606502359210),(1097,19647258394225192422604814),(1098,1589814654229069838),(1099,8781650092566125289614),(1101,13208413754460270542886),(1102,19647110820264355939139598),(1103,121508115734677),(1104,116560246309013),(1105,14508844000472858901004302),(1106,871584748658467005220858331168),(1107,8264843959342521901081),(1108,279803768724178321057532600345),(1109,1085498366644265136),(1110,3481969),(1111,106115154485408),(1112,8855364983771751915550),(1113,126447528566823),(1114,126456051392551),(1115,9187573050975391776947),(1116,299616551934913576221182001177),(1117,65289669010057027776749704),(1118,102816753819802),(1119,549710667111534226756569497735),(1120,1918659564040838266886),(1121,4103816289604221638392339583088330153618685962),(1122,842260551895736336),(1123,13872496542762679066649),(1124,19647258394225192691040270),(1125,136905507012792),(1126,16926990787607296603275286),(1127,932333094467453063),(1128,958573),(1129,130857051578507),(1130,113259361722383),(1131,130857051480203),(1132,96718529974000387191210001),(1133,111225640025575111036100625),(1134,13872496541113814548536),(1135,9150620988537844391975),(1136,1103505068840812700),(1137,1802357),(1138,16376537308),(1139,7084261359569871495198),(1140,1117027414004408500),(1141,19647258430258388293386262),(1142,14765433011),(1143,1071952929991499918),(1144,132504104657065),(1145,1802349),(1147,16174882992),(1148,1117027414004564148),(1149,1657454966879428688),(1150,11142914397690499817510),(1151,7121285486199600152726),(1152,10551893420373096783894),(1153,3449191),(1154,8966158074496899727516),(1155,111230326070596808081154095),(1156,121510599164104),(1157,999917875740459143),(1158,122059885191318),(1160,279803768724178316658479456278),(1161,9187577558973267247304),(1162,96218408665227),(1163,8855306449626147848336),(1164,8539496118570289373311757392994342),(1165,1094477526070509718),(1167,1089998118316605641),(1168,1013397337668722827),(1169,12987016787981636993041),(1171,1013412731167121555),(1172,136905573867689),(1173,136905573990569),(1175,12282159242),(1176,32946327979816185804161037),(1177,29319845722898681519357974),(1178,1094498968359362743),(1179,1035937327380496551),(1180,8302034753246612430993),(1183,72543851211628798608523421),(1184,106115221397657),(1185,123709622419609),(1186,13577312604388730871887),(1187,29319698112917294823981070),(1190,127007687565462),(1191,8781650092566124912779),(1192,8191070525190499868814),(1193,12987052816778052313120),(1194,1035925232752582790),(1195,69521204567150204940370054),(1196,130307363135666),(1197,87421510402190),(1198,1818831),(1199,1094477525802115206),(1200,122060287918215),(1201,34156139369260889183813712),(1203,8486502191785020342472),(1206,15906537672),(1209,1067476821644869837),(1210,13208413754460270772294),(1211,1892574),(1212,16712098028),(1213,136905507045596),(1215,9187577558973266985127),(1216,1094504467058352298),(1217,15839535304),(1218,1071983720075436198),(1219,1974494),(1221,1071986468854546636),(1222,98967926169768),(1224,999887088878010507),(1226,10551893412126692425745),(1227,106695894908219739962204174),(1228,96718234826095207838384153),(1229,101167352135815),(1230,599232499111769452597506064552),(1231,12550660235),(1233,1974479),(1236,106114416115865),(1237,123709823844512),(1238,12952477745),(1239,1071959527463968938),(1240,1693474414291255352),(1242,128105185681579),(1243,1843407),(1244,34155991687204313848217632),(1247,123709823844560),(1248,106115154288793),(1249,122059884716167),(1250,123709823778976),(1252,11843318655411108053024),(1253,1949855),(1254,14832697501),(1255,8965959893569615552647),(1256,132506655146185),(1261,112163474890905),(1263,133606502359242),(1264,16309305557),(1265,999917877821104281),(1266,86445796998760756906041391),(1267,133605830860978),(1268,122059885166615),(1272,29319845686869884500394006),(1273,133605830910133),(1274,1974492),(1277,12550643851),(1279,12550774938),(1280,106114684543121),(1282,136902151168176),(1283,71939646596776408078729384),(1286,132505379938449),(1287,16711885004),(1288,136903761952921),(1290,1802413),(1291,1103515515275239590),(1292,16711909557),(1293,102816418168986),(1294,1089973926376145066),(1295,133056746307754),(1297,136904768684245),(1298,1121523315305275561),(1299,136905372663977),(1301,16712098018),(1302,16376537261),(1303,1999089),(1306,9187573055373639614641),(1307,8781713152856848720072),(1308,1121528264047395029),(1309,9187559539076260004040),(1311,1589832798117167152),(1312,1802445),(1316,106115221397649),(1317,136902151168160),(1319,73450729886136376067539078),(1320,34156139369260888915304480),(1321,133055471313042),(1322,1949903),(1325,1121523315305160857),(1326,34155991763780352463994912),(1328,1094477524124123270),(1331,1013431975909359776),(1332,136903694680245),(1333,16926990841650492131713038),(1334,8855148803289835233310),(1335,16309256373),(1336,15101305049),(1337,34156139337730741036646417),(1338,34155991763778153507848224),(1339,8191178615430451503246),(1340,207),(1341,7626800096939443895885715120914528),(1342,999886538786586759),(1343,2140056523923073073162),(1344,123708346933398),(1345,8781474434036165386382),(1347,94018647244934),(1348,128108608602279),(1349,1445681871819456526),(1351,8782877617357913024862267493269518),(1352,15839535317),(1353,123709286916241),(1354,12550791322),(1355,869291496448450713),(1357,106115020095641),(1358,106114483224721),(1359,133603213394067),(1360,12550750355),(1361,869296444989079705),(1362,999886538719502471),(1363,1103514961828012178),(1366,1117025214175502509),(1368,131955220553809),(1371,8966135548799832473746),(1372,8486502188486216564870),(1373,18438037404183536125165574),(1374,15839207605),(1375,10671546506),(1376,71939609680754869359984774),(1378,9150666050929376960608),(1379,16175136944),(1380,72542670417323005469524112),(1381,102815075917971),(1384,134155452711068),(1387,128108004450454),(1388,1445686270402904102),(1389,1117024113388904602),(1390,8486511180284925698087),(1391,14765629613),(1392,1080963428250927248),(1393,34155069304946488477171729),(1394,927828394320977935),(1395,13577312602188029493265),(1396,16644980909),(1398,160949132097932079029763121166),(1399,130857051840685),(1402,7600923336362504347663),(1403,106114953126063),(1404,1071959527463968941),(1407,56524108186543937176166553),(1408,1085464278964977830),(1409,1071958427885191337),(1412,15168037037),(1413,1818799),(1414,102816753819818),(1415,1080977169931051089),(1416,8264857502583775559738),(1417,1013397337601654926),(1419,136349643186265),(1420,133603213631661),(1421,36574175471427282584936465),(1422,106115154485424),(1423,73450730043775005798588550),(1424,1017926778034184330),(1425,87420973490319),(1426,127558852591782),(1428,869297544567840928),(1429,55617118610871343442477204),(1430,36574175493945280184918033),(1431,67103352927907749632868498),(1433,1004399485672153223),(1435,15839404232),(1436,111225640025577860217970735),(1437,1121528814205984944),(1439,16712040629),(1440,8892344075504718643412),(1441,11806425149670160719904),(1442,136905506619549),(1443,133606166700233),(1446,133605830836371),(1449,75263823598263028034232470),(1450,1103483076057931942),(1451,8597218688323234185422),(1452,106115221545133),(1453,8929061902373466046630),(1455,586850075887736166076705276042),(1456,132504104632497),(1457,1071984816164249742),(1458,106115288719532),(1460,1657386791521091632),(1461,8855364996965891448886),(1462,106114953126033),(1463,65288783476248604570755208),(1464,828762948898119827),(1465,114912791191690),(1468,74962293209700666021634215),(1470,75264635363083714307678358),(1472,1616836251993292814),(1473,58336611359628461123166238),(1474,106115221414045),(1475,1892511),(1476,828762948898177171),(1477,36574175471427282383609873),(1478,711654513434615946),(1480,6715326496793754263686),(1482,101167352135833),(1485,130304678707373),(1487,842273747646120104),(1488,914333540103209116),(1489,13872496542763753201720),(1490,12550799535),(1491,13023910282176974159889),(1494,56524034381556543437242513),(1495,7121285486199533084817),(1496,101167352037511),(1497,133603213631658),(1498,1094477526137757831),(1499,6899911046515666518166),(1500,6899911046515666370695),(1501,136355684122804),(1502,106393736979051713818525726),(1504,999920627405652118),(1506,136904030462136),(1507,124258371362986),(1509,1040432681274720431),(1510,8523238036351483216022),(1511,136901614297260),(1512,824254950418882710),(1513,1826894),(1515,8486430115490425069607),(1516,85765866643483),(1517,10552240204141474078734),(1519,129754922934453),(1520,23878056036510077672480790),(1522,8855301948225745174700),(1523,106114617442449),(1524,71937986182620551457398954),(1525,1099011913835569335),(1526,1860004240370647062),(1527,130854434504879),(1531,207996898847095434571656912911),(1532,13577312602188029632529),(1533,106115020071065),(1535,1085473625216540847),(1536,132506654736553),(1539,15237276345301798739990),(1540,75264672189037656981840017),(1541,13577312604388260708369),(1542,16712098012),(1543,123708011618457),(1544,299615645461932311582263738393),(1545,16712097965),(1548,6288294709540321106910483858055195),(1549,1121531013564604623),(1551,1823983689688825871),(1553,132506990543024),(1554,16174940336),(1555,1013431976446197920),(1556,1292559484488859662),(1557,130855441146029),(1558,11142189240628413808657),(1561,995398333932773533),(1563,136903694655641),(1566,1121529912912150684),(1568,1121529912375017644),(1569,132505916833992),(1576,279805884528888647386187292704),(1578,711654513434574991),(1579,279803768724178326555694850080),(1580,2250764017109920178204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574500,get4 s2574500 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574500 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb341a7c3e90f55 0x12d46098c41186e 0x13ec4e6856d07e2 0x13fc283828b0572) (w 0x21ec30a812b0c5a 0xe1427380830be6 0x1cc088837e8107 0xfcc0b9813a8257)) (q (w 0xdfc08889db034a 0x5ce4e684fb03b2 0x14a454989170255 0x46c58581e70c5e) (w 0xe14041898709de 0x12dc0108ac08257 0x16d429883d3130a 0x1c640d880608517))) (q (q (w 0x1863d080870e8a 0x1eb215cc1fb10f1 0xa2c15c875900c2 0x2c2c3b5885b0256) (w 0x23f2030c083130e 0x2afa095c9071026 0x78c0398111007e 0x6d4426403f8c5e)) (q (w 0x4ac01f875913ca 0x1df43d6844b0422 0x1e843d587450f5e 0x123427e84230852) (w 0x19644828967090a 0x1dac273898700c2 0xfe1c280831616 0x7640b9866d0015)))) (q (q (q (w 0x2e044ba40618236 0x1d643d680870896 0x1e843d987ab0f5e 0x1dd41e4852d00c2) (w 0xe143b584af12c2 0xf1c14584f702ca 0x2c2c01f84fb09f2 0x15f44f340618106)) (q (w 0x5cc31786a5157a 0x2512039c1d9170a 0x189436c85970dd2 0x46e29685df0a76) (w 0x5ce182882f16dd 0xee441882470415 0x46c0b989e70776 0x1cc409581eb0072))) (q (q (w 0x1eb445482110ab2 0x1eac3d787590efa 0x121403987a10f66 0x5941e3828b00c2) (w 0xfc27b84fb09f2 0x20c585876b09ce 0xfe041805f070a 0x13fc32c89050c6d)) (q (w 0x82a039c03f00c3 0x7d41408a9b10e2 0x27c438c81010e62 0x6d42258bd91096) (w 0x1d143d787590efa 0x139c28387a10f56 0x22a4398411b89fe 0x1ebc3ac877d0257))))) (q (q (q (q (w 0x1dac01e87a10f56 0x20c27380730236 0x1ce01f850709fe 0x46e0d68be708f5) (w 0xb440b641738ce6 0x166c47b862505ae 0x1b2460386ee82db 0x5cc080834d0da6)) (q (w 0x1eac3d987310236 0x21c4551411b8eb2 0x5ce0f5894117f6 0xf4095411b8236) (w 0x1d643be811b0ed6 0x5b43d087ab0f5e 0x20c2738073139a 0x1ce01f850709fe))) (q (q (w 0xfba08dc70f0ed5 0x45c1b0835b17a2 0xd441ab88c08257 0x3fc3fb807d04ee) (w 0x1cc45ed85c101fa 0x29740958667115a 0x1dac4f886d30d9a 0x112c23f8bd90ab2)) (q (w 0x1d643d68283036a 0x1ecc3d587450f5e 0x139c03089050f42 0xfc28384ff0106) (w 0x2c7411c406180e6 0x273203ec8f10596 0x1f408d416d82da 0xfc27f862d0106)))) (q (q (q (w 0x2f9a03ec06100e6 0x62c422411b83de 0xd5c15a418b8a62 0x15643fb8b8b14ba) (w 0x18d431d86b3079a 0x10cc0a7814d01fe 0x1c6403b89950322 0x1b2408d86670e0e)) (q (w 0x6ec1f0876b0da6 0x2734141844b0a1a 0x1ebc3ac8b170e62 0x1f43d087b30f56) (w 0x141c03980611382 0x20c273803f09fe 0x24ac1b68062807f 0xfc2f9806190f6))) (q (q (w 0x18143ca403f8106 0x1964482886e80e7 0x1f639483b280ef 0x20e1fa84fb00ed) (w 0x13f43d6840d046d 0x1fac36688ad120a 0x1e84225850d0d96 0x258a0dac7ab09ce)) (q (w 0x1eb42ac87fd11a2 0x1fac0da89cd168e 0x1ebc225850d0d96 0x1ecc53887ab0106) (w 0x124c25d84e70f42 0x124c5684083807e 0x20c2f984cd036b 0x20c26889cd007e)))))) (q (q (q (q (q (w 0x1d9c384403f807e 0x20e0e281c90016 0x2c11589210e05 0x20e0c280830e46) (w 0x8ae39281c50e75 0x4840d4808f0d11 0x20e56584ff0106 0x8ae415883f0455)) (q (w 0x8de48d890b149d 0x8e638e82110e21 0x298213bc6ab165d 0x49448d42b584ce) (w 0x16405642cd844e 0x1c9a02ccbb30de2 0x8942aa41d983b2 0xad21a8c5bd07ba))) (q (q (w 0x162056c267015a 0x4044804267859a 0x1e0c3af8737056b 0x76628381d8859b) (w 0x1dea1abc15514f9 0x26ba1bccbd71832 0x1074446437b854e 0xd2c48c43a1884e)) (q (w 0x12342498966877f 0xf860438a6a8797 0x2eca1f7cae50521 0x125c5f543f18b12) (w 0x10ac00543f3891a 0x5541ab81ab07ff 0x1046441847e86af 0x1baa211c03f0f15)))) (q (q (q (w 0x156415785c7077e 0xa2e5a3828a8853 0x244423f80fb132d 0x21b4480448b8896) (w 0x11cc0f2852889a3 0x13a613b85ec88e7 0x1fc06d84bd01a1 0xcb42ad850f010a)) (q (w 0xefc4238293104a 0x1a6c34f87f50d0e 0xd2c10883b30d2e 0x21cc14583c680ff) (w 0x24144f084ff09e6 0x13fc0b240858a62 0x1a6a068c4ef09e6 0x1dec5eb8815077e))) (q (q (w 0x14a2286c7a50ab2 0xefc0d686eb0db6 0x15641578bd70a1a 0x1dec3d387a514e2) (w 0x13fc3ca87a90ac6 0x156e2ac83be8a73 0xd2c10888150d36 0x1dac3d987ad0f5e)) (q (w 0x21406884ff1616 0x166603c86828adb 0x1e7438a8617089e 0x177e08084d08b7b) (w 0x11cc319872d0eaa 0x8442ac85bd0caa 0x1e7c3ce885b14e2 0x1dac29c856d0f36))))) (q (q (q (q (w 0x21406884ff1616 0xfb4041456d8efa 0x7243864083835a 0x1c2c04186058e76) (w 0x216c53885291526 0x6b427784f309fe 0x1de410885bc8107 0x29c42ac85291526)) (q (w 0x20c3cd879f0f3a 0x1dac29c856d035a 0x2c2c04280d109de 0x1e9a041c42309fe) (w 0x3463d485630a1a 0x11241d184bd0d59 0x1a6c36583af0a1e 0x643b9830e8747))) (q (q (w 0x1832187c4b707be 0x36c18784bb05e2 0x1904334832d01f6 0xaac15483a30fd6) (w 0x84403f82a70c2e 0x1d2c3dd87b70696 0x34420684e70f86 0x1a6c10883be80ff)) (q (w 0x315c40a87b50fae 0x4444a840db8696 0x1fc06d87b28553 0x34432c803f09ce) (w 0x1e0c2ac8c5080ff 0x1e14155c77f0f02 0x1dac03b80d100fe 0x139c1e58b0b09fa)))) (q (q (q (w 0x1de0418659010a 0xeca03fc6590c6d 0x1ac425a42f186f6 0xcac10680fb101a) (w 0xbc434b8687104a 0xba43d982690696 0x13f4246809b0926 0xbc631686590742)) (q (w 0x1ebc06d8c570f71 0xbc43b5803d0c66 0x1e8403f877d09ce 0x20c042842300ee) (w 0x1ce03987a280ef 0x1fe3a581cd0f6d 0x4445528b110349 0x7140e487330e36))) (q (q (w 0xbc628381ad0e8e 0x1c434182110e7d 0x1d2439182a90ab2 0x74c222844b0e9a) (w 0x1fc15782f1039a 0x2c2c4c3876b00e6 0xfc03b81090a0e 0x1ce3cb8083010a)) (q (w 0x257c56d89c306ad 0xe6c1cc89fb0c5e 0x1b74334407782aa 0xe7436a82e90a5e) (w 0x10413681590c76 0x206425b800b0792 0x2f0439b848509a6 0x3ec08081050206))))))) (q (q (q (q (q (q (w 0x1eec3af821109a2 0x1764273834b01b6 0x11fc043888480ff 0x1ee446f8763055e) (w 0x1fc15540838f86 0xa2c06880770106 0x139c0b28b0b0ed6 0x273427b84f909f6)) (q (w 0x1d8a03fc0730846 0x1d420e9c7b90382 0x20d2155c77f0382 0x84415780870ab6) (w 0xbc63da87b70eb6 0x22c43af82110851 0xa2c17881c104ae 0xaac0b28b0b0ed6))) (q (q (w 0x6b439381ff03a6 0x13e427d89cd00fe 0x1fe03984f70846 0x22a424584d30e59) (w 0x1dc3ce875515ea 0x13e427d84e702ca 0x273427b87990f2a 0x1de42118b0b0ed6)) (q (w 0x123a03bc07300fe 0x134c40c803901de 0x6b4393881b07d2 0x1fc3cc89cd00ee) (w 0x1cc27b842309f6 0x1b4c33382cc80ef 0x3be10885de80ff 0x5962c187bd0eb5)))) (q (q (q (w 0x1f34423818f1779 0x134c03e86970d3e 0xa9420080710976 0x92c124802b1036) (w 0xbec10582c5047e 0xf542cd82a7028a 0x22344d7839b072e 0x82a056c269015a)) (q (w 0x14c43f889f30ad6 0xa9c43441ff87a6 0x1d5c39788f70202 0x3463bd80d117ae) (w 0x1a5c16c87f507dd 0x17ec12a807d0416 0x23dc3128591054e 0x19ca145c62d0b36))) (q (q (w 0x20c17880db00fe 0x1dfc62b878280ff 0x1ca4068828b00fe 0x1dac01e81ff02ca) (w 0x27ec146840b015a 0x18b427b84fb09ce 0x108c03b89cd0a0e 0x1fe2039c79700e6)) (q (w 0x2a7442f4077962e 0x245c1bf407f8772 0x20e1e081e707da 0x2b62c4857d1301) (w 0x8442ac8b830d05 0x1d8c3ae875f14da 0x1e0c571871081a3 0x62439840db8ea2))))) (q (q (q (q (w 0xf2406d80d10f66 0x20a41748127096e 0x121456d814b028a 0x70c3d084e906fe) (w 0x18bc05689f3130e 0x346585876b15ca 0x170c1318ba10b25 0x7e437d83bb05c2)) (q (w 0x29c415c808301a2 0x261c585808510b6 0x108c039862f015a 0x1cbc28a87168107) (w 0x1ea43bd87a50f4e 0x182c38d40d18f46 0x1ed43db87330eda 0x225206dc1e3035a))) (q (q (w 0x1ee20b2c673161e 0x78c0d6816501b6 0x2c3c45c871081b7 0x1e42e4871b0e12) (w 0x12dc1e480d101b6 0x78c4b38adb032a 0x2c2c1bf84e5035a 0x77c4d440db930e)) (q (w 0x178c0a540db81b6 0x143c3d54165890a 0x2b941488681108e 0xee415382d5035a) (w 0x12ec272885f076e 0x82c06d816512ce 0x17bc2c9825504c6 0x13f45688427083a)))) (q (q (q (w 0x27cc04189e10cb2 0x214585876b015a 0x1cc211862f09ce 0x217c13e84d68107) (w 0x7ac4a088190776 0x18244528ac481b7 0x19843e687eb0d92 0x1bc32b890111be)) (q (w 0x2f0425d85ef01f6 0x2b9412a82770bce 0xe6c1cc8adb01a2 0xdfc0d6817103de) (w 0x261c056876b13e6 0x273406d85b51616 0x20c27d84f703b2 0x108c03984e70c5e))) (q (q (w 0xb2c57c885e8107 0xb0c10540ad911e 0x26bc17d8af681a3 0x36e3168269072e) (w 0x20a4242842b12ad 0x26c1cc814b09ca 0x109c23c80ce8137 0x57c027859100a6)) (q (w 0x13e32c839b1742 0x33e2f085850c49 0x13f420e84270b19 0x934027416593c2) (w 0x7f40318b6d076e 0xc0c1bf85e1019e 0x1964283809b05f6 0xf431684ff02ca)))))) (q (q (q (q (q (w 0x1964042863701b6 0x20c27f842300e6 0x26bc17d80d0809f 0x2af2031c269072e) (w 0xdfc04dc9f30b0a 0x3461cb8c330772 0x12a42008245004d 0x262c31085e7093e)) (q (w 0xe6c01580ab019e 0xf5401a817103de 0xbec40e820b06fe 0x13ec28384ff01a2) (w 0x18c4fd816d139a 0x20c316804f051a 0x18c01e842300e6 0x18b427f804f051a))) (q (q (w 0xd603984230106 0x2b42027c2471469 0x20a41ce40638796 0x35c4bc81270b0a) (w 0x12142f284dd026a 0x24ac5ab83f715ae 0x133442d887b0c2a 0x28ac04285f30846)) (q (w 0x19640314073806a 0xd404285f300e6 0x1ce27f8c3c80c7 0x24ac4898a2d0415) (w 0x1cc24684930bee 0x21403184ff0cb2 0x18e01a85f30846 0x18942138a0f00c1)))) (q (q (q (w 0x18601a85f300c6 0x168c2c28b0d0415 0x17cc5a289291456 0xd40308979139a) (w 0x18c454340358846 0x216c53886f11766 0x80437840618afe 0x21f2039c00b00c7)) (q (w 0xd4211806107e2 0x8dc092807280c3 0x82a039c1d109ca 0x1cc1ad8b9506ca) (w 0x196448284fd0742 0x2c641f982ff00c2 0x1d7a030c0350846 0x185c1ba875d025e))) (q (q (w 0x12ec065881b15ca 0x8dc5f28017003a 0x2ed412a876b1236 0x5540b88175024a) (w 0x1bc402c8bb3028a 0x18427b8b0b04ce 0xd42118b19130e 0x246c10e8a4e802f)) (q (w 0x2f7c136820b125e 0x109c20e83a10b22 0x2c641f9890509fa 0x18627f862d006a) (w 0x172c10e809b0705 0x2ecc0928bb51236 0x108c00b806100b2 0x2d943b04017806a))))) (q (q (q (q (w 0x166c1658aad16f2 0xa9c106876080e7 0x1fdc2e3853b0686 0x1cc3c8844b0ab2) (w 0x594482852d0f1e 0x1b2436c862d0f12 0x16a428786cd115a 0x1dac095872b0376)) (q (w 0x1d4c1d487930092 0x17c27f878d0a0e 0x139c01f8035002e 0x4b44d680e680e7) (w 0x1cc0b6818b0236 0x1e34024876b0256 0xea401f805f09fe 0x15d201fc035002e))) (q (q (w 0xe5c134862f12ee 0x49447f407385fe 0x1846198059115e 0xfc17f8b1900e6) (w 0x21ea00bc035002e 0x2fac58c8bcf0dce 0x5c21185f305fe 0x1c2c3024017806a)) (q (w 0x2e7c586833a806b 0x6c152403f8416 0x16617e83350016 0x1dda030c4ab0ed5) (w 0x8440b740738bae 0x2162fa892a8107 0x26e00f80130801 0xa82065c51d0c31)))) (q (q (q (w 0x1df2067cb01045a 0x9e42af40d194d6 0x64206bc5c70b8a 0x13fc27840db80ea) (w 0x46e424851281cf 0x4ae1ae8b550c31 0x1ba428884150b89 0x10ca096c4510d92)) (q (w 0x2e540fe412f810e 0x59622b80b4826b 0x6420b6c9c90765 0x62603a816f9852) (w 0x11c00882331575 0x63c149829101b2 0xc4433386470322 0x44023863c8317))) (q (q (w 0x63c149829101b2 0x21c3e687f51202 0x1c3638ab88023 0xecc0c583b081b3) (w 0x191c20b418b8d42 0x5d406641c38d42 0x316062818283a3 0x4ea0b0c1610a51)) (q (w 0x7ae2678525113e 0x23ba0ffc15d073d 0x46a100c5b904d2 0x1fac4d8411b8896) (w 0x31641d8422d8cc2 0x19fc34b82930766 0x63c1ba86630f9a 0x287a11bc2af010e)))))))) (q (q (q (q (q (q (q (w 0x250c29542678b42 0x3004299427783ee 0x99e203826684fb 0x85c19c8059067d) (w 0x102a145c5b904d2 0x27fc44683a10d4e 0xa3631685a3142a 0xaae28b857910b5)) (q (w 0x127215cc4e30a65 0x1243cc42f1976a 0x141c178833e8093 0x260a178c12102b6) (w 0x18217dc59b11ee 0x1863168071010e 0x116a187c41d0815 0x82a1abc5cd1446))) (q (q (w 0x28721adc37706de 0x1ca43b8437b961a 0x7942398c26873b 0xe8e2fe861c873f) (w 0x9821e5c3771071 0x166c59b43df82ba 0x163420d898a87db 0xfc612a839687df)) (q (w 0x21a21f9c9a30f41 0xe7a205c1010372 0x6e43e8439f8a06 0xd9c10b8760881b) (w 0x105e15789b8882b 0x28544ff805b061d 0x171202dc62d1856 0xd7c349441b8576)))) (q (q (q (w 0xecc188866a8847 0x16c42e9427b84f6 0x5d445e442788d2 0x1a44a1827716de) (w 0x6c34889f084ef 0x1f9c0c7442981f6 0x112624c80f8888b 0x1146103820905bd)) (q (w 0x2a2a239c1f90079 0x11fe1578815010e 0xf2245c2af0815 0x1224498448f8a06) (w 0x1444059823d07d6 0x59449186830b8a 0x211c3288457025a 0xa4c3fa86e90d02))) (q (q (w 0x115c288412d8562 0x8f626f865482cb 0x144a1f5c4d910b6 0x2da40b244998896) (w 0x165c1d5449d88ae 0x11c431243ab8bde 0x135e55e8bba8957 0x173c15385570fdd)) (q (w 0x1f1c51344d98ba6 0x81c2cd86291776 0x137e2998565085e 0x10fa274c6010c49) (w 0x2af227dc0970a12 0x192c357450d8b36 0x10c1a386768a2b 0x1e02021c2110766))))) (q (q (q (q (w 0x263228bc78511ba 0x14761dd83b9048e 0x16229cc531081d 0x16619a82a500a6) (w 0x1e1a2adc7d30f2d 0xa3a2afc7930696 0x16e45814563855e 0xaf412e8be88acb)) (q (w 0x2f1a12ec62d16b2 0x2322135c40904d6 0xec215ec3750716 0xaf41c483910f9e) (w 0xe2c47542bd810e 0x4041a488cd071e 0xaf615782bc8713 0x10ba1c5c93f08f1))) (q (q (w 0xf2a204cc250496 0xf0440c442f8ae6 0x15b62c0862e8ad7 0x18942b9c283154d) (w 0xe640a283748aeb 0x15f61a48aec8af3 0xeea2bfc9b70f41 0x13bc2908a931592)) (q (w 0x189c2388a1c8a43 0x16464ae87a08b07 0x1e822c9c1550735 0x23dc1f645a994f2) (w 0xb04255820a87db 0x117c134859b058e 0x16c62c987448583 0x17261d4833d039a)))) (q (q (q (w 0x2fbc1cb8bad0b05 0x1f4c0de84f70e32 0x2164281828d0eb2 0x9a42dc85c90f56) (w 0x1d62146c1ad08be 0x160e0de81c90b62 0x256552888b0129 0x25419e83eb0f55)) (q (w 0xea414685830e32 0x2560d6845f04d2 0x1e5c1dc836106f5 0x117c13481ad012a) (w 0x1eac5d38164812b 0x12ac60784e70b2e 0xb2457b871911da 0x2b45f787af054e))) (q (q (w 0x2b613485b9072e 0xe9c24b816909f9 0x165c13c823b0c4a 0x1b3445685c50b8e) (w 0xe1427383a102ca 0x59618884570a16 0x8ee11f8059067d 0x285431382e7154e)) (q (w 0x5b41d8834302ca 0x2b43cb84571392 0x2a841cb8a95012a 0xb043d782a704d2) (w 0x2c422f85b917de 0x2a9c581823a82cb 0x2fbc50a862705ce 0x2a841cb8a950b72)))))) (q (q (q (q (q (w 0xae4428423b84d2 0x18842388aa70c06 0x9e61348aa1072e 0x92450e8059027d) (w 0x168c17382070aca 0x250c45082790c4a 0x13dc27984ef10b6 0x2c40b287ab0476)) (q (w 0xe5c54a8095015a 0x16e45f782c104d2 0xe40a1405988be 0x5960fb885b1286) (w 0x5d409c84290eb1 0xe42c981e910a6 0x51422f83850cb2 0x2f4a01cc7ab09ce))) (q (q (w 0x1d644f88b0b0896 0x50c09f81dd01f6 0x139c16087af028a 0xe41e384930f56) (w 0x2a54586831702ca 0x82c47683a1012a 0x16438c82c5057e 0x9a41cb85b917de)) (q (w 0x154c466414388be 0x83407d87590cca 0xb4406813d1116 0x124c0a180bf018e) (w 0xe840b28039078e 0x2c3423883170efa 0xafc1058b9f11da 0x51402c8719058a)))) (q (q (q (w 0x16e45f78a95072e 0x254056879704d2 0xa9c5f7403988be 0xa2a02cc45f0b72) (w 0x28742dc82691606 0x81c1008a9500a6 0x21ca04ac45f04d2 0x14cc3be8b9f00b6)) (q (w 0x1d642a08b210afa 0x2c04f87e30146 0x1cc4038829900a6 0x16e45f780590072) (w 0x2545508397152a 0x97a04fc45f04d2 0x16e45cf82230a66 0x1d140e283b28147))) (q (q (w 0x1d6434385930d2e 0x1df41a4840b0652 0x27c406820d0146 0x9a404a839705d2) (w 0x16401c873108be 0x124c30e8b16812b 0x2b4432c857714e6 0x222c0f382250f56)) (q (w 0x27e0b881ad0f5e 0x27c0fe851b0c5d 0x2c3416487190586 0xe6c476817108e2) (w 0x12ac2cb82cb1652 0x16e45f7839715ee 0x2640af409f84d2 0x5c404f82a500a6))))) (q (q (q (q (w 0x2a8457b8b2911da 0x1e5c1cd839717de 0x9a401c8059012a 0x315201cc45f0b72) (w 0xd7c19f405981d2 0x5bc080877d173e 0x2b841834095835e 0x2662ba82830b36)) (q (w 0xee40fc81f50f56 0x254398885f076e 0xe43b5800b0036 0x117c136825500e2) (w 0x14740fa8730813f 0x10ac17c87e1012a 0xe6c12a809f000e 0x1dac3a2805913fe))) (q (q (w 0x1d6422f80710072 0x27e42f8940812b 0x1eac08082830ef9 0x28e0d681f302de) (w 0x28c1dc83150a39 0x27fc12a809f0e62 0x117c01c876b0736 0xd7c574803e813f)) (q (w 0xfe22f837b06c6 0x5c43d585730c4d 0x6c01f83b903e6 0x27c074839510a6) (w 0x1dac1c28759012a 0x25622f80710072 0xbe45b0849d0f5d 0x1fd442386e90132)))) (q (q (q (w 0x1eac12a82910d02 0x65c0f387190736 0xedc1dc81ad03c6 0x117c03880390ed6) (w 0x165c59687ae813f 0x93c3d98bbb158e 0x27fc3d5820b06e6 0xed40f387190e62)) (q (w 0x117c0f181df032e 0xe6c0ce803e8147 0x27c18a80a30a3a 0x2b1a04ac45f012a) (w 0xac410587af049e 0x28040cb871913fe 0xedc1dd80390ed6 0x342051c45f054e))) (q (q (w 0x217c105873106be 0x5c402c40ad8686 0x1d6405689ff142a 0xedc0d683150146) (w 0xba404a82a70776 0x25da04ac45f00e2 0x8442c287ad05d6 0xd7c1b9877d1776)) (q (w 0x98c01c876b0416 0x7ec3d540a388be 0xac42ed8719118e 0x1df43d787b314d6) (w 0x28c58e850d06da 0x198c3f5867f052a 0xed41ba818f0cc2 0xe43b587b1035a))))))) (q (q (q (q (q (q (w 0xd0c1cc814504aa 0xe5c131885f0e62 0x213c3a240a388be 0x6ec0d780b90f56) (w 0x143418d837505c2 0xeec28e82a7048e 0x1c401c876b0146 0x1cc41cc814504aa)) (q (w 0x117c1cb826310be 0x91c28682e0817f 0x23141dd851d0162 0xe405f8759032e) (w 0x117c1cb82630732 0x65c1ba87588163 0xedc1dc82a7035a 0xe6412a81450162))) (q (q (w 0x1c401c876b072e 0x56402c40b188be 0x27c3f080a50736 0xedc1dc82a70182) (w 0x25400e845f0072 0xcc4114409f8162 0x7404f80bf8482 0x25601c80b1012a)) (q (w 0x117a04fc01d017d 0x6e453540b19436 0x8444a687ac817f 0x1eaa063c77d0b2a) (w 0x31c0d6833d10c2 0x2bc05f842d0e62 0x1c401c876b0eb2 0x3463be80950f2e)))) (q (q (q (w 0x123c0a1c8410f55 0x5660d681a50a06 0x16541088b870f59 0x1e5c3be807102b2) (w 0x1ebc068876b012a 0x2c4123824f158e 0x3b4072803901d2 0xc5418380070012)) (q (w 0x18a2058c2e90686 0x287c05080e9861e 0xf7c13185a30016 0x2c417e83150416) (w 0x15644dc416588be 0x73c22787ad02eb 0x7c38c87a1164a 0x1e5c157808f0142))) (q (q (w 0x6be01c876b012a 0x113c2cb86f30b89 0x56438c8a1f0386 0x222c136808900ae) (w 0xabc0d7800b10c6 0x1e5c03880390ed6 0x15e3d9845f012a 0x15c0d7cac70f5d)) (q (w 0x91c12783650e62 0x27c1a1816506ce 0xccc22f82fd0072 0x9cc59c40578162) (w 0x19d433c821504b6 0x63c14880470c76 0x3fc07e87cd0fea 0x70c44e86970de6))))) (q (q (q (q (w 0x1ebc15788150b2a 0x91c12787b3158e 0xc8c1a1822f06ce 0x26c4e6409f8372) (w 0x184c18784370016 0x287c02980590c22 0x168c1cd86290c4a 0x27c105838304c6)) (q (w 0xe43b583850e62 0xc5404a879700e2 0x2c4199845f05fa 0xc4a02bc0570eb2) (w 0x2c402b836906ca 0x14c16d4057862a 0x15c22f82fd0736 0xbf413682da8137))) (q (q (w 0x26e22f80570136 0x31c41e83251125 0x1eaa058c77d055e 0x7a40f68719037e) (w 0x31c02c839a818f 0x1b4c09c813f0976 0x117c2be818b0e62 0x1d643be805700e2)) (q (w 0x6c04d8307062e 0x2543cb82af0026 0x1cc202cc0390ed6 0x31e0d681b90272) (w 0x242205fc349017d 0x59609c813d07fa 0x16400580530735 0x15c22f8165035a)))) (q (q (q (w 0x1df43ac80bf0e62 0x1ebc18b807105d2 0x23b404a8797145e 0x2a9c31285a1060e) (w 0x5ec2ad40598136 0x1ecc1a58809035a 0x1fcc029804d0c32 0x16407d801b0016)) (q (w 0x1cc402b86250b42 0xba43be8759017e 0x2a9c03880950f2e 0x13604d8307062e) (w 0x16609f80bd0279 0x1ebc3d9834b01a1 0x99c02c83f51422 0x39407080a5015e))) (q (q (w 0x134003800901da 0xe43ac80bf0e62 0xba404a879700e2 0x13604d877d00ae) (w 0x222c0cf819d0ae1 0x13622f804d0736 0xadc2e2841904f5 0x194434b86e90166)) (q (w 0xa4422786810fea 0x185c3d081591192 0x28400d87af0e32 0x2a9c0058a2f011e) (w 0x1e5c03880390ed6 0x95404d877d012a 0x117c026839504da 0x25dc459812c8167)))))) (q (q (q (q (q (w 0x249c2a487ab0e32 0x20543988345091e 0xa443fa86971332 0x1e5c038876b055e) (w 0x56412a809b0efa 0x1341ca80b301ca 0x2f601c809508be 0x28bc5dd8c1b07dd)) (q (w 0x16b42cd84df0812 0xbe410580bd0f5e 0x117c02682630166 0x1b4c0b5850e8167) (w 0xabc058818b06ea 0x7dc20487ab0f5e 0x18ac09c87450186 0x16401b84bb018e))) (q (q (w 0x38410587e1015e 0x1c17c80ed01ca 0x95402b80390ed6 0x117c026826304da) (w 0x2cc3ac80bf0e62 0x1e5c174809b0efa 0x205202cc071012a 0x1fd434b84d50aa6)) (q (w 0x31c09f82af0522 0x28bc00d80130f5e 0xc1c553800b062e 0x1d6405f873100b2) (w 0x13412a826d0166 0xba402b809b0efa 0x1c401c876b08be 0x1daa026c0950f2e)))) (q (q (q (w 0x13403880390af2 0x1d6402683f108be 0x1dac04a8797055e 0x9da02bc45f0072) (w 0x13dc0c180bb016e 0x1cc438c87ab01e2 0x156c0dc81bd067a 0x1e5c22f8057035a)) (q (w 0x4ea02cc759012a 0x250c301801b0936 0x1684604800b006e 0x18a431388810416) (w 0x1c643d584f7142a 0x6e40de833d0e62 0x1e5c22f81ad0ab6 0xde3ac804d012a))) (q (q (w 0xe5c0a2825506e9 0x1c422f809b8732 0x2c61578759009a 0xde02c803700ad) (w 0x15e506845b0155 0x15c61282a70135 0x117c3148a2f092e 0x13403880390ed6)) (q (w 0xdc3d7859b0eb2 0x1eac27b89f480af 0x1ebc02b855b067a 0x5ea01bc095006e) (w 0x1f4c04d405782ae 0x304517831f00ae 0x109c15380b910ae 0x1c43b5845f0b36))))) (q (q (q (q (w 0x1d6402680950f2e 0x1c00480af014a 0x26a02bc039006e 0x2c43d74059855e) (w 0x1dac04a879700ae 0x21643d540578072 0x6e419e8731014b 0x240578057035a)) (q (w 0xe43ac8037000e 0xe6201bc0950f2e 0x136c568405782b6 0x4e40a087b3050a) (w 0x2c00983430696 0x2543cb846100ae 0x5540cb804d03fe 0x32057c45f006e))) (q (q (w 0x144428983e50a2a 0x211c1498433016a 0x1a7c3fa87070c9e 0x3622686970d3a) (w 0x2bc058c3370ef9 0x1eac00683b30686 0x2843d0801d0252 0xab41cc81550e8a)) (q (w 0x15c005808f0e32 0xe43b581ff08c2 0x2543cb804d00e2 0x189a050c45f006e) (w 0xa144a180af89e6 0x117c0aa81390282 0x1fd41f882908167 0x2cc1a183810d2e)))) (q (q (q (w 0x4c1cc81970142 0x2c0478719055a 0x7fc038846100ae 0x1dac01b845f009a) (w 0x28604a87970072 0x5640e481550e89 0x2c04787190142 0x1e5c01c846100ae)) (q (w 0xdc02681ff012a 0x140c0ed405788be 0x21040e287ab0e8a 0xd0c1a480b08143) (w 0xa443fa86970766 0x67412a801d055a 0xe641cb888b118a 0x15c39880a100e2))) (q (q (w 0x2543cb804d006e 0xde01c876b08be 0x6143d083e312b9 0x166c2e287ae809b) (w 0x10c42018a1f0b2e 0x1ebc13e851880af 0x6aa04ac2a7055e 0xe02058c461091e)) (q (w 0x1e8446a8343001a 0x1d14094848705e2 0x1eac0d680b102aa 0x77c3cb82ad1626) (w 0x1c643b584610352 0x41c4cf800b154a 0xe4247845f006e 0x4fc00c84b6801b))))))))) (q (q (q (q (q (q (q (q (w 0x23643d940b38976 0x1b4c2cb86a1167e 0x2de156892314e6 0x2da05cca3f0a21) (w 0xc5c51787af0166 0x1df41838aa706f6 0x1eac0d68397001a 0x6a40ef87971626)) (q (w 0x2a9438c876b08c2 0xdc083899f0016 0x3601c848f08be 0x4fc30080190961) (w 0x2b42059c4bb0642 0x2ce059828501ea 0x4fc14284490c4d 0x12ec059820b0062))) (q (q (w 0x1ebc22b89c88167 0xd6c26b83810b36 0xe43b582ad0686 0xf6a05bc45f04c6) (w 0x144c46a87ad0886 0x1fd44238291101e 0x1aba05dc6970d3e 0x211c287851308aa)) (q (w 0x25dc3d680430d02 0xadc1a283a50c7e 0xab405d83b30762 0x2dc05940438e32) (w 0x5543a283850086 0x1e5c58987ab035a 0x1dac23081a903be 0x41c0058aa50e32)))) (q (q (q (w 0xe541318255091e 0x117c4cf80b1001a 0xcea021c039006e 0x10c3be839515fe) (w 0xe40588461001a 0x3622f899f006e 0x98c4cf8701176d 0x874445404388be)) (q (w 0x47a058c399066e 0xe543a780b3843a 0x267c38080430162 0x2cc005404388be) (w 0x117c4cf80431542 0xf6420e8a148163 0x287c08f82270a66 0x2c058820b0b46))) (q (q (w 0x10c1cb8aa105e6 0x2662021c45f133e 0xea4050834915b2 0xee40f182e08163) (w 0x294c4f440b3876e 0x1eb4283888907ba 0x28443380b10422 0x28bc3d780b30f2e)) (q (w 0x2a9c44582070412 0xe6c5508a1d05d2 0x117c01c876b072e 0x10c3be800d0e62) (w 0x26643ee85628163 0xc3c1e88a36816f 0x18a4517858d092e 0x2ee4cf85ad0b36))))) (q (q (q (q (w 0x20cc31288e10c51 0x6b40aa80b70f2e 0xe1c46784070356 0x61401b80390ed6) (w 0x1df4006873108be 0x3a405882550086 0x1dac108845f133e 0x2f6021877d0072)) (q (w 0x78c3d5841111f9 0x139c05b87971066 0x6a431487a1035a 0x2f42c6862d0b6e) (w 0x9540068731006e 0xe43b582110162 0x2ec3d780430efa 0x71c3d540bd88be))) (q (q (w 0x6a40aa85030e8a 0x302a05fc1ad0342 0xa3c38c87f50dd2 0x2cc3d582a705aa) (w 0x2dc3cb8833076e 0x1ebc05e8597017e 0x14cc3d682110176 0xdc01c876b170e)) (q (w 0x10c3be800d0e62 0x2c058826304aa 0x267c55f845f133e 0x2843cb404388be) (w 0x286006873108be 0x10c0ad842b12b5 0x1eba021c45f006e 0x91c3d58ac7102e)))) (q (q (q (w 0x82c28183e3049e 0x2a8445e81ab04c6 0xd0c0c2815b0856 0x2ce40b83e28163) (w 0x28405988170b21 0x61402183430f2e 0x2ce3d780390ed6 0x82c2168b731855)) (q (w 0x137c1f985af1676 0x2ec55e84d70a66 0x2de4cf85ad0b36 0x2a4c12a88d50521) (w 0x17142cb8a91143e 0x1eac157844316e6 0x22b434b87f50166 0x2dc3d788150d3a))) (q (q (w 0x267c01b80b10016 0x1dac050879708be 0x2ee02183430072 0x113c57385370865) (w 0x79438c88d511fa 0x1ebc4bb87ad09ba 0x1eb205ec42d0a06 0x135c4bb85970902)) (q (w 0x2ec05e40bf8f66 0x1a5c38387f5085a 0x205434e88ad017e 0x2cc3d585030686) (w 0x2c05b87af055e 0xdc3cb80a10162 0x10c4cf80390ed6 0x16dc34240bb88be)))))) (q (q (q (q (q (w 0x2cc3d580bb0f42 0x284058800b016e 0xdc01c876b0f2e 0x286021845f133e) (w 0x82c1b980770f65 0xd0c00685ef063a 0x1c6422681ad0086 0x2840f387ab03c6)) (q (w 0x1b3c2e24077809a 0x1ebc2cb84e70562 0x1dc51786250c4e 0x78c3d58719089a) (w 0xe43b581ad03ce 0x11e203bc04d0142 0x189c06685210cb2 0x2b8400a85a100da))) (q (q (w 0x222c2868abd063a 0x6a40d383bb0a3a 0xdc01c826300ee 0x2840ec8043133e) (w 0x1b6026842d08be 0xe5c1bd8333007d 0x284021845f007f 0x156450387ac8163)) (q (w 0x16143d98a510aae 0x71c58b87af0b2e 0x143455e835906da 0xeec28e87ab048e) (w 0x1b403b862d0a06 0x1d1402680b104c6 0x1cc402180a103b2 0x3601c845f001a)))) (q (q (q (w 0x10e0dd8b171265 0x139c021887d0f55 0x22f41b68627028a 0x136080862d063a) (w 0x1eb410884d117a5 0x6b426b858505d6 0x134105851d06e6 0x1d6401c876b0202)) (q (w 0x217c3988343001a 0xb92026c45f04c6 0x11041e4881f0ab2 0x40401b80390ed6) (w 0x1ecc00687590efa 0xba4056406d8f5e 0x1b43d080870146 0x2b1c26b85870b02))) (q (q (w 0x93c1b98247035a 0xe43b5820b0a3a 0x1cc41a1800d0eb2 0x2d943be804d10be) (w 0x2af2036c45f04c6 0x1df4026806d0ada 0x13622f826316ca 0x161c31484e909f9)) (q (w 0x2f4c2db843d0cbe 0x7ec06487a10416 0x1c640438a4905aa 0x1dac080818902de) (w 0x343ac80370072 0xedc153826304aa 0x117c02683b9035a 0x1ebc17c8b6080db))))) (q (q (q (q (w 0x1ba41cc88db0132 0xdd43d687f5028a 0x1eac03a89770522 0x7d40fc84730e32) (w 0xe43b5806d0e62 0xa9c12a800d0eb2 0x1341dc81ad076e 0x1cc2036c77d08be)) (q (w 0x62441c80778202 0x1dac12582d50e32 0x95400687590072 0xee40d683b7054e) (w 0x1b43d9877d009a 0x7ec5e28ad08143 0xb842ff8a191492 0x1ecc23580a10416))) (q (q (w 0xedc131803900da 0x1b622f804d0772 0x1c640c480fb1001 0x1b414187ab03f6) (w 0xedc1dc82a7035a 0x1dac12a8263009a 0x117c00687590072 0x13fc2db894e809b)) (q (w 0x1714221844f0f42 0x287c2cb859b0f5e 0xe6c0068ba102be 0x1b622f804d1542) (w 0x13dc1dc8a1516c9 0x202c37940a183e6 0x5143a2806d0362 0x1d422f804d0736)))) (q (q (q (w 0xe43b5800d0eb2 0x2841bd83b880db 0x2643d5806d03e6 0xe5c01c876b054e) (w 0x1c6422f804d1542 0x117c026803e80db 0x124c5348042807f 0x4044768ad109ce)) (q (w 0x1cc43be8a1d154e 0x7ec0fa8baf0f56 0xedc1dc806d1492 0xe6c5508145007e) (w 0x1d6422f804d072e 0x28bc228403f801a 0x2a8450e8aa70087 0x10c183404d872e))) (q (q (w 0x4044334043954e 0x4e40fb81b480db 0x1b4398813f0c56 0x28bc31387af05c6) (w 0x1d6406380390ed6 0x26601f8797001a 0x1cc409f883911d1 0xe43b587af00da)) (q (w 0x343ac80c70efa 0xd5a050c03f0f2e 0x137c5dd83ef0f8e 0x16b42cd86290812) (w 0x92c12480990142 0x10ac17c80e1131a 0x1343be82e90086 0x10e22f8039007e))))))) (q (q (q (q (q (q (w 0x2cfc3d9834b09b1 0x1c643d0885708d2 0x117c04d8075010e 0x343ac80390ed6) (w 0x16b4153803f0f2e 0x28e51785ef0b36 0x156c19e84f70f55 0x166c31480a3015b)) (q (w 0x742051c03f001a 0x2f4c32f40b182e2 0x8f439840b389fa 0xe9442d84ff081a) (w 0x307c17682030166 0x57c5c680d50142 0x1e8422e80b10e8a 0x227c056809b010e))) (q (q (w 0x1dac3128629092e 0x1e5c0068759006e 0xe640a2826d054e 0x92c11782e308a2) (w 0x10c05182df0492 0x13413187b10efa 0x2ce01f845f0072 0x132c34b832717d9)) (q (w 0xbb410183a50762 0x35404c80b7983e 0x1ec43a2815f171a 0x343ac80390ed6) (w 0x954153803f0f2e 0x2660a2845f04da 0x26427c845d0161 0x2b404d80870f42)))) (q (q (q (w 0xdc3b58621113e 0xe64153800d0eb2 0x92411782e308a2 0x98c01c80a305be) (w 0x31204cc03f08be 0x8d422e849b0192 0x1cc407387aa8163 0x1e8411b81b9067a)) (q (w 0xe140b488530162 0x1d6401c876b08be 0x51401f8797001a 0x2dc05040b18c4e) (w 0x2e34142809b01aa 0x2c43a287d302be 0x2cc2c080990c4e 0xb7c117824b0492))) (q (q (w 0x28c3d7845105c6 0x1dac0218399028a 0x1df43cb800d0eb2 0x9b412a82a70f62) (w 0xe401f804d04c6 0x143442b404388be 0x98c0218be505ba 0x117c01c803f009a)) (q (w 0x1b0437980568087 0x1dac043844b0316 0x1e5c00687590072 0x21c21a404d807e) (w 0x1adc025840480af 0x4402b844708fe 0x12e1b788388023 0x15e2db8aef0416))))) (q (q (q (q (w 0xa1c50f8051061d 0x82c13185a3142a 0x12c29a853300ae 0x2b1c3d7848b0e62) (w 0x84400687590086 0xfc3cb80390ed6 0x29202bc45f0efa 0xe8a04cc1ad067a)) (q (w 0x10fc32f845d1422 0x140401e409b8b6e 0x1cc41e580568143 0x1d6456387af0916) (w 0x10c01f8797001a 0x1df401c876b0422 0xfcc5088a3a80af 0x110421f840707ee))) (q (q (w 0x2842db842d0a6a 0x4041a4832c8143 0xa4c1d681908147 0x14ec36f86470cce) (w 0x844197832d0bba 0x12dc540803c814b 0x3ec059c4d50163 0x2843d08087014a)) (q (w 0x15c2ab80a30e62 0x1e5c0068759006e 0xe43b58211007e 0x1cc202bc7b10efa) (w 0xe407d81010166 0x28e3be800d0eb2 0x12c04d83770415 0x16dc050871915de)))) (q (q (q (w 0x24040c887a100ea 0x117c3d5803d067a 0x1d6401b80390ed6 0x14d4299803f001a) (w 0x28c02b868d0c8a 0x2860de80da8097 0x12c052c4ff07d5 0x191405180a10e32)) (q (w 0xfc3cb80570d1a 0xe43b5800d0eb2 0x1ebc27687a08097 0x6e424589010167) (w 0x28438c804b0e62 0x15c34686450146 0xfc3cb800d0eb2 0xe43b582110086))) (q (q (w 0x2054059404b8efa 0x1dac32687191202 0x1e5c00687590072 0x2ce43d74057807e) (w 0x1eac31482fb0b2e 0x1a5c02b833d015a 0x1a3434388ad0c8a 0x10c006832d0d16)) (q (w 0xd2c01c876b0422 0x15e3be803f0f2e 0x28638c80a50f55 0xe02051c1bd067a) (w 0x2ce156807510ca 0x2de2ab8559035d 0x309423784271315 0x2fda05dc5ad0b36)))))) (q (q (q (q (q (w 0x26e425f84bd0826 0xabc3f686ed0b2a 0x2a043d580bb0f5e 0xd2c059871901f6) (w 0x1cc405180b70422 0x12c3d980570202 0xe43b585350a66 0xfc3cb800d0eb2)) (q (w 0x5b2025c0430efa 0x28641054057855e 0xd2c39887b314b6 0x139c50a80570692) (w 0xcf43cb80390ed6 0x15e25d803f001a 0xd2c1a383e701ad 0xecc5a185c7068a))) (q (q (w 0x1b4c36686a1115a 0xabc3d680570a22 0xcf401c876b0f2e 0x10fa02bc03f001a) (w 0x110c22587a117a6 0x12c3d685b5006e 0x1ecc01e809a8167 0xd2c39887190f42)) (q (w 0x266403a80870686 0x155c350818b0766 0x15c2898a750da6 0xdc285833d0166) (w 0x1e5c157800d0eb2 0x12c01c876b007e 0x134c48f40578efa 0x17142cb862910b6)))) (q (q (q (w 0x1c6403a818b0de6 0xabc006875907d6 0xe43b5803f0f2e 0x15c3d5804b0f5a) (w 0x1c6441087a08137 0xd242be864d010e 0x13fc04d87310202 0x1df40068759006e)) (q (w 0xabc02587ad0b6a 0xe43b5803f0f2e 0x10fa04dc0570f56 0xde01b87a109fe) (w 0x15f438c80a50e61 0x110c01b8087089e 0x16d400687590136 0x1dac01f8797055e))) (q (q (w 0x1df402587ad0072 0x1cc201bc0570f56 0x343ac81b90146 0xdc025c03f0f2e) (w 0xdc2a287ae806f 0x10c2a240378086 0x2eec1a586528087 0x16dc3a140578f66)) (q (w 0x26c26d8a388137 0x14cc3d7809900ae 0x14f204cc2070f5a 0x62c02b83cb0dbe) (w 0x2643d080870146 0xabc01b83c9040e 0x1dac108848b0e62 0x1ebc00687590072))))) (q (q (q (q (w 0x1df401f87970086 0x28c3f240578f5a 0xf241a5889b0dbe 0x122c39882af006e) (w 0x1d6401c876b0422 0x1e5c02187af001a 0x15a04cc77d007e 0x135461b8393085e)) (q (w 0x844245873108be 0x343ac80390ed6 0xfc3cb80430f5e 0x1eb404c87b30efa) (w 0x1c1c008812e80af 0x4615783b30d2e 0x4404cc3d70f41 0xdc1e4800d0eb2))) (q (q (w 0xfc3cb80430f5e 0x4602b80390ed6 0x4bc225844f0141 0x1d64043818b0d82) (w 0xabc01b83c9001a 0xe43b580430f5e 0x12c00883490e62 0x2643be803f0f2e)) (q (w 0x171a008c03700ae 0x112c0c580378de6 0x1e84021c2af010e 0xcf44c3895d0f5e) (w 0xe43b587ab007a 0xfc3cb800d0eb2 0xda426a861b0aae 0x1b0c105404b8022)))) (q (q (q (w 0xfac0fb8c090556 0x62c3798ae70e32 0x82a02bc087055e 0x167c2d68a2715de) (w 0x2b460487188133 0x2e7a04dc1ad037a 0x138c512885b142a 0x167c02b80590a66)) (q (w 0x1e84043861b0aae 0xe43b5845f136e 0x135430c804b0136 0xfc3cb801106d2) (w 0x262025c00d0eb2 0x12c3d785610a66 0x117c1b484d50c36 0x2f7c5dd404b8022))) (q (q (w 0x166c008845f0096 0x1bcc573857e80af 0x15640de80750316 0x25dc1f587ad0e32) (w 0x1ecc006875909fe 0x15c3d782af0096 0xe43b5803f0f2e 0x156402185908133)) (q (w 0xf419e89770f5a 0x343ac80990f56 0x15c3d7804b0f66 0xe43b5803f0f2e) (w 0x9c41888a7e8087 0x228c41e889d0466 0x5a40af404b82de 0xc44020839b074e)))))))) (q (q (q (w 0x12c12a823304e2 0x5bc451883d113a 0xd0c5dc4041870a 0x11c1cd847f04c6) (w 0xe140b48237028a 0x52440883748097 0x3ec02587451052 0x21c02c82fd0082)) (q (w 0x27c19f404b855e 0x107450f4057843a 0x98c2d18a1507b2 0x16d42998057173e) (w 0x1adc46187ab10fa 0xe14005804b0c7a 0x62c37986d30d82 0x10407e80ff01f6))) (q (q (w 0xabc043805905fa 0x1dac01f87970372 0x343ac845f0072 0x12e00880430e62) (w 0x21f427f85b508a5 0x14136804d0f56 0xbf402080fb0096 0x44216808700b2)) (w 0x10c39881b908be 0x1e5c157800d0eb2 0x16a401c876b007e 0x97)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2139948428184489377798),(6,1982623),(7,100957333674368742474727496),(8,1982646),(11,16309264590),(21,1080987069898670224),(25,65289410570967669760229511),(26,711654512695713825),(27,1945617168411000880),(28,1982639),(29,4888595568657767060404891605606545),(30,123160269013145),(31,1982657),(32,31073909383687923780052369547259461646),(33,1982617),(34,100948405351157325292437574),(36,8265145753304180457519),(37,1982577),(39,9187573055373639557289),(42,1071953480082833547),(45,1004415979152089261),(46,8781713152855103619244),(47,136354341593271),(48,552177781629452632989154664463),(49,133603213631627),(50,869295344000442415),(53,37222846517228018622968136861435986064),(54,279794095952431733781381242905),(55,337599989490908791126102832523629985792030),(57,38219077857660543034895253730585075744),(59,83566574952471),(62,96723215973969593341706272),(63,106113610752145),(65,31131869222130632009891854),(66,1121529912375287977),(69,96768768483467),(70,74962256289212361784475745),(74,8928989836525170991151),(79,30742109501952718211620166327156809742),(82,15100747921),(85,927837191354318991),(87,16376406221),(88,972886382841372822),(91,96765144277095),(92,34156139337732942207516704),(101,9187577550726460014753),(103,596759038619039029267589882026),(108,69521425910052044816957587),(119,255039526444008785631066185753),(132,1008911880251736097),(134,932333094467477639),(137,100616656593031),(140,569519520206555583657253429382),(141,11843318655411645177888),(149,1121515066753458342),(153,1008893188419747873),(154,554652754939862696329502490768),(161,123158188458017),(163,8929264569304701395113),(165,842270997457633426),(168,1292558934397468686),(176,123709957996704),(177,123709286916303),(182,34155733432787281914495008),(185,106114617417881),(186,299615645461855742692017176608),(197,130868618266211813188427790),(225,1072111387911702669827462397966),(229,711654512695975969),(233,9150593953745940783137),(245,557140119702958263322039992456),(255,102816283877515),(256,102816082632846),(265,824246703410528401),(268,8781442908838773792903),(277,864778000343957537),(278,1292654047455281208),(284,8486322008206566809616),(299,8486367051903113371681),(302,8228117154419162079405),(304,842273746907775115),(309,124258706907275),(320,106114214731921),(334,1076466425558990991),(340,999886538719502478),(345,34231515393912578560979619022712987680),(346,86441110935733452277014553),(350,34155069282443334821085215),(358,5801363412875189371982506428325920),(359,106114483216529),(369,1080969475564880016),(373,1040455773703315625),(384,73448995856160250357997706),(388,75264524646616316373377207),(389,10551803346181526118414),(414,105563720261665),(423,1008911880251703329),(424,127008761045127),(425,1035942827086372998),(444,422000318004268870413859115859993249964059),(446,1116998273120780440),(447,9150454355355659141272),(452,19647221532257294190108697),(453,4868328015543697124120356732862621),(462,1116998272919207993),(463,123709554942097),(467,2250764014361208225820),(469,7627097208897392872371151748735037),(478,34155991763778151293124625),(479,1042418959786412277015595376678),(496,195611453197931742172597706777),(500,864778000075071521),(502,16174948528),(503,1071986468854571214),(506,16175014092),(509,75264487744095128357609640),(511,102814471766150),(516,16174940329),(518,2398346975798534291481),(519,1017936125158047882),(522,9187482952041386860713),(523,34155991687204313848209440),(525,13577312604387119996945),(527,130857051988138),(529,106115154436265),(531,1085497266461343889),(540,8818557095910674391200),(546,19647110820264355939172366),(556,1013429227197423769),(558,116562259992721),(559,1982650),(561,133605830647955),(562,1085491220020134095),(573,1008893188151312417),(575,279798327561762288056119066655),(576,13577348635934797389872),(581,34154552728566677006180377),(584,65289853522512868277403784),(586,299615645461891771488432029721),(588,12987016787981637378080),(592,1085468127255675049),(597,129754922918058),(609,1826846),(610,15101272268),(632,1013431972486389905),(634,123709890822301),(637,8781587041620981964945),(651,931005871429744064899861381174),(654,106114953076896),(668,8966158073946136985738),(671,1612398074918617126),(675,39880044870635198900265773264640671774),(676,8191196629278802469009),(678,12953518113),(685,105563720744993),(686,69520134534379144305860742),(687,9150449853946866901047),(689,11142342363015744405542),(691,8892402629994106716329),(693,122059280818311),(695,75264524651099022461124785),(701,74962256325246109491724454),(702,19647073926776208520060942),(714,34154552733070276633559054),(716,279805883901640785041268457489),(719,136903694672053),(733,71939609680756518627426438),(734,594269252609454745176567570470),(735,711654513232846881),(737,8855504605810728960144),(751,195611453197918226425913270297),(757,34155991687204313848086545),(760,299615645646426783814875996192),(771,1020099166546597742856454406176),(779,1080969473349263407),(789,55616380669045303061651592),(796,213310893555784),(797,222652312666118),(798,224851335921670),(800,3449143),(803,3547439),(804,9003105606937009897652),(807,3481873),(811,14206428078128464511811598),(812,123160135016604),(814,9150512885652569923662),(815,999912930488230030),(819,3547423),(823,3187015),(824,1004405532986228875),(825,871584749913088801011032358944),(829,1094507215367856330),(831,3481903),(835,3383607),(839,3547447),(841,106115221545129),(842,999887088877969543),(849,911160443089511307411196608584),(851,130857722667147),(858,3187019),(860,828762948898070675),(861,2941263),(862,3481935),(863,131947905556559),(866,122055857741895),(872,29319698112917294823981078),(880,8265069165717538734161),(881,490943492311810092),(888,133603213631642),(890,8486331036855090684078),(891,1013431976244854934),(892,36574286156395326617550880),(896,100615985488010),(898,1013431975707648145),(899,3383631),(905,8302034753247350349977),(912,123708951330976),(926,999917878626623689),(944,8228076619823022727334),(948,534854175943384603354314457224),(951,1085498367248285900),(953,122060287369351),(994,8265006119719660691487),(995,14832836817),(997,87971601784974),(998,3383583),(1002,1364647868610920486),(1003,9150621011627119288416),(1004,9150621011629736509529),(1005,69518842983037269615321177),(1007,9150666047626010296409),(1012,11437823592292419944470),(1013,3449209),(1017,14564294809),(1018,3383599),(1019,299615645461932312132019552281),(1020,36574286124865180886564896),(1021,12986944725439260139551),(1023,842273747176341672),(1025,1914087023150120998),(1026,824256599686439062),(1027,74962256325246109492125894),(1028,16926990841650492131688462),(1031,11142297321521979711530),(1034,11806425149669892284448),(1037,1008911880251637793),(1038,1094477525801844870),(1043,122059818082454),(1044,86871888846983),(1046,73451025209694036388372614),(1057,999905230819901593),(1059,3514721),(1062,1292586425543950368),(1067,132503232192657),(1068,123708950970521),(1070,120959232483488),(1071,106115288629401),(1077,1292563332980850710),(1082,9150593972441799458873),(1083,8191286716664982528139),(1085,136905506881720),(1086,1949921),(1087,1818670),(1088,12550815883),(1095,132504104665263),(1096,133606502359210),(1099,8781650092566125289614),(1101,13208413754460270542886),(1102,19647110820264355939139598),(1107,8264843959342521901081),(1109,1085498366644265136),(1110,3481969),(1111,106115154485408),(1112,8855364983771751915550),(1114,126456051392551),(1115,9187573050975391776947),(1117,65289669010057027776749704),(1119,549710667111534226756569497735),(1125,136905507012792),(1126,16926990787607296603275286),(1129,130857051578507),(1130,113259361722383),(1131,130857051480203),(1135,9150620988537844391975),(1137,1802357),(1138,16376537308),(1139,7084261359569871495198),(1142,14765433011),(1145,1802349),(1148,1117027414004564148),(1149,1657454966879428688),(1150,11142914397690499817510),(1152,10551893420373096783894),(1153,3449191),(1158,122059885191318),(1162,96218408665227),(1165,1094477526070509718),(1171,1013412731167121555),(1172,136905573867689),(1175,12282159242),(1178,1094498968359362743),(1179,1035937327380496551),(1180,8302034753246612430993),(1184,106115221397657),(1185,123709622419609),(1186,13577312604388730871887),(1187,29319698112917294823981070),(1193,12987052816778052313120),(1194,1035925232752582790),(1196,130307363135666),(1198,1818831),(1199,1094477525802115206),(1203,8486502191785020342472),(1206,15906537672),(1209,1067476821644869837),(1211,1892574),(1212,16712098028),(1213,136905507045596),(1215,9187577558973266985127),(1218,1071983720075436198),(1219,1974494),(1221,1071986468854546636),(1222,98967926169768),(1224,999887088878010507),(1229,101167352135815),(1230,599232499111769452597506064552),(1231,12550660235),(1237,123709823844512),(1242,128105185681579),(1244,34155991687204313848217632),(1247,123709823844560),(1250,123709823778976),(1253,1949855),(1255,8965959893569615552647),(1256,132506655146185),(1263,133606502359242),(1264,16309305557),(1265,999917877821104281),(1274,1974492),(1279,12550774938),(1282,136902151168176),(1290,1802413),(1291,1103515515275239590),(1295,133056746307754),(1298,1121523315305275561),(1301,16712098018),(1306,9187573055373639614641),(1312,1802445),(1316,106115221397649),(1317,136902151168160),(1319,73450729886136376067539078),(1322,1949903),(1331,1013431975909359776),(1333,16926990841650492131713038),(1335,16309256373),(1338,34155991763778153507848224),(1339,8191178615430451503246),(1340,207),(1341,7626800096939443895885715120914528),(1345,8781474434036165386382),(1348,128108608602279),(1351,8782877617357913024862267493269518),(1353,123709286916241),(1355,869291496448450713),(1357,106115020095641),(1358,106114483224721),(1359,133603213394067),(1360,12550750355),(1368,131955220553809),(1371,8966135548799832473746),(1374,15839207605),(1379,16175136944),(1388,1445686270402904102),(1390,8486511180284925698087),(1391,14765629613),(1394,927828394320977935),(1395,13577312602188029493265),(1399,130857051840685),(1408,1085464278964977830),(1409,1071958427885191337),(1412,15168037037),(1413,1818799),(1414,102816753819818),(1415,1080977169931051089),(1419,136349643186265),(1420,133603213631661),(1421,36574175471427282584936465),(1422,106115154485424),(1423,73450730043775005798588550),(1424,1017926778034184330),(1425,87420973490319),(1429,55617118610871343442477204),(1431,67103352927907749632868498),(1433,1004399485672153223),(1435,15839404232),(1437,1121528814205984944),(1440,8892344075504718643412),(1446,133605830836371),(1449,75263823598263028034232470),(1452,106115221545133),(1453,8929061902373466046630),(1455,586850075887736166076705276042),(1456,132504104632497),(1457,1071984816164249742),(1458,106115288719532),(1461,8855364996965891448886),(1464,828762948898119827),(1470,75264635363083714307678358),(1474,106115221414045),(1476,828762948898177171),(1478,711654513434615946),(1480,6715326496793754263686),(1482,101167352135833),(1485,130304678707373),(1489,13872496542763753201720),(1490,12550799535),(1496,101167352037511),(1498,1094477526137757831),(1501,136355684122804),(1507,124258371362986),(1509,1040432681274720431),(1510,8523238036351483216022),(1511,136901614297260),(1512,824254950418882710),(1513,1826894),(1515,8486430115490425069607),(1516,85765866643483),(1517,10552240204141474078734),(1519,129754922934453),(1520,23878056036510077672480790),(1532,13577312602188029632529),(1533,106115020071065),(1535,1085473625216540847),(1542,16712098012),(1544,299615645461932311582263738393),(1553,132506990543024),(1554,16174940336),(1558,11142189240628413808657),(1561,995398333932773533),(1563,136903694655641),(1568,1121529912375017644),(1569,132505916833992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574500 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1024612805b0415 0x109c5ef8856809b 0x1d404387190f42 0x1d6401c876b08be) (w 0x1ebc2cd8011001a 0x1a9c13040578096 0x2c020826d012a 0x1dac07d8125023a)) (q (w 0x6e422f80110072 0x343ac80430e62 0x166c2d6803f0f2e 0x10602b804b0f5e) (w 0x287c512898d1675 0x1fec20184bb162e 0x1f3435e86c90862 0x1e5c00687590cc6))) (q (q (w 0x1eac02b8043007e 0x14cc2218bd310fa 0x14145ef804d07de 0x16b422f8011130e) (w 0x16602587af0b36 0x27fc105809f1799 0x14cc02c818f028a 0x14145ef804d07de)) (q (w 0xe43b58385130e 0x1cc40dc845f0022 0x1e5c00687590086 0x1ebc2cd85ad007e) (w 0x3602080570096 0x12b42aa401185fe 0xfe043875c8073 0x10658786e10f6d)))) (q (q (q (w 0xffa021c8d30735 0x12e19d899b1102 0x12a026c01106c6 0x974105404b8022) (w 0x12d202bc35f06b2 0x118c48d855d0a96 0x2e3441484e501d6 0x17e461986590296)) (q (w 0x22043128bbb0c52 0x14740cc836104fe 0x2d941cb83590732 0x134025801100ae) (w 0xa5c299858e8097 0x2c7418c83391796 0x189431685fb157a 0x18b452a8016809b))) (q (q (w 0x18a402688f900af 0xd645d8404d8c4a 0x16e58780b880b3 0x1640058915013a) (w 0xb2415381ad0b2e 0x223c4578b89163a 0xce447684e7009a 0x21340c8405986b2)) (q (w 0x245404e8071161e 0x6b402c875f125e 0x66c07d8b1d0592 0x139c44788af067e) (w 0x1661ac833911da 0x374190862116bd 0x1ae419d81fd01c6 0x25600582f516e2))))) (q (q (q (q (w 0x234c02881810269 0x17ec18f8533178e 0xcec0cd862d0c4e 0x5dc09881fc80a3) (w 0x66c02886210642 0x9ac02d40518676 0xbdc476853309ce 0x88c15381ad00a2)) (q (w 0x8844478297012a 0xd6458e82c900b2 0x165c211820b115e 0x187c3e0405b809a) (w 0x16c3c8805105ee 0x8841118297012a 0x2c7444782c900b2 0x108c10588af06b2))) (q (q (w 0x1342d1804b009a 0x1341b18b58809b 0x2df402640518f56 0x1eac19d8bff0632) (w 0x1343d5405986b2 0x134252859e809b 0x108c105404d80b2 0x1eaa026c04d00a2)) (q (w 0x141c026876b00ca 0x8fc0278b5a809b 0x1462278432809f 0x16602f84cd16a5) (w 0x4aa02dc1f31495 0x25dc37a4065899a 0x2c7417983590096 0x94011891a812b)))) (q (q (q (w 0x7600e89ce8047 0x2c34012cb190415 0xcec120862f0b12 0x9204cc2ff0682) (w 0x17a418e83410482 0x9604c82ff0676 0x94031812507fd 0x18e56c8814804b)) (q (w 0xce204cc0870315 0xd2c0ba409b8022 0x1d540d88714813b 0xaa201ac0350e82) (w 0x6e42be409f8a0e 0x28e00381188143 0x299a056c5b3019d 0xf0c01d40b389fe))) (q (q (w 0x2e61d482b28077 0x1dba05dc3c30715 0xd741fd40bd8b5a 0xee23a803a817f) (w 0x2ea060c11d01b1 0x2ac01340bb878a 0x31647387508187 0x31e22588e30ff1)) (q (w 0xc3413a8231074d 0x190434b832b0766 0x63446686610f9a 0x1492064c101081a) (w 0x13402f40cf83e6 0x13a02fc05f09fe 0x13e103805f06c6 0xd8c2b488cb028d)))))) (q (q (q (q (q (w 0x2672027c04f00be 0x2d6c1058b591512 0x186c2cf887b0496 0x17c1b184ff099a) (w 0x356525805e81a3 0x267206bca0500bd 0x13c05f820b16b2 0x13e02f8363146a)) (q (w 0x2d641cd882912a9 0x79c2ff820b131a 0x26c525897f047e 0x16c1b180d7009e) (w 0x150c30d405b80be 0x18a428d851f0c5e 0x8fc11181fb0b86 0x17c1b1809b1496))) (q (q (w 0x17c50280d100b6 0x13c026897680b7 0xe5a027c0d700b6 0xa6c04a898d0022) (w 0x8fc02d804b0c5e 0x17c06b83630136 0x1344c3804b809e 0x1bd42b78308809b)) (q (w 0xb2c026805f06c6 0xcd4032404f8096 0xb5c168820b00be 0x16e027804b009a) (w 0x32c02d801100b1 0xb5c105804f0632 0x35402f836305a2 0x17c502804b009a)))) (q (q (q (w 0x16fc45387328097 0x2c8446b8200809b 0x174c4da85ce809f 0x16620f859d07de) (w 0x16e0d6817d0455 0x17e39881010ef9 0x10e3168043081d 0x1960d6837f07d1)) (q (w 0x31a04ac62d1059 0x13c2dd409b8982 0x2bbc04a820b078e 0xbfc4f085050c5a) (w 0xf4c40384b4812b 0x18b431383c70bc6 0x21ac48040bf80ae 0x1e8408081bb05d2))) (q (q (w 0x18b42aa820d0a0a 0x1eac39882ff0efa 0xd4401e876b07ba 0x141c3ac84ff012a) (w 0x82c5cd8628812b 0x129c2a78555048a 0x15c31680950bda 0x31e50a820a812b)) (q (w 0x129c2a78555048a 0x32e02b862d0bda 0x2c13285a31121 0x155410f820b044e) (w 0x32c2538485060a 0x2fa068c62d012a 0x169c2d5857b066a 0x17cc31482050c5a))))) (q (q (q (q (w 0xe419f40d580ae 0x35410582eb043e 0x179c06589e10c5a 0xd343d9403981a2) (w 0x6b4398877d14d6 0x108403880a701a6 0x1741f789df16c6 0x285c3ac82510496)) (q (w 0xba41058251027e 0x15ea02ec5510be6 0x17cc02e820500b2 0x82a02ec985078e) (w 0x128c02e824f15be 0x26142a88555078e 0x15c28385050c5a 0x384004800713c2))) (q (q (w 0x25401c8ab701ca 0x17606885e70196 0x14e206ac9d11885 0x35e102821b04de) (w 0x35c1058adf017d 0x14142f9805d01aa 0x242f389e100ae 0x34401c8ab701ca)) (q (w 0x1e2a004c0cb012a 0xc0c2f6403997b6 0x3845a6405d890a 0x45c5e8409581ee) (w 0x29ea05fc4ff007a 0x32e3db87b90fae 0x1d8a068c1d30f3d 0x157c3bb40c5818a)))) (q (q (q (w 0x1d745d1876281ab 0x18a447d83b681af 0x2c24349820a81b3 0x2c5c36840db807a) (w 0x130c35f8bd900be 0x13fc3d080db0b7e 0x36e3c585050a0e 0x191c333830b0521)) (q (w 0x1bcc572806f00e6 0xb0c3d780d90ed6 0xedc23d8b0f054e 0x28544a08a490416) (w 0x13fc283850501b6 0x19242f7800900ae 0xdc4584820a80df 0x1fdc3d94073807a))) (q (q (w 0x1ebc35f87310f5a 0xd0c039837f035a 0x13fc00487a100de 0x15643d9406f8a0a) (w 0x1eb43148597128a 0x1eca039c6fd115a 0x1e8403987ad1746 0xd2c3be40738f5e)) (q (w 0x17bc03987b30f2e 0x15c282806f0c92 0x1be27f87ab0012 0x17c202cc0590179) (w 0x1ce3d087af162e 0x1eb205ec3550fed 0x1eac1f4807380e6 0x82c05f87b30096))))))) (q (q (q (q (q (q (w 0x1644c585970b46 0x141c27f862d0a0a 0x2402b806f1482 0x28ac316850500b2) (w 0x36602b8c0c80df 0x1f0c3cf806d0e71 0x15c313406d8f0a 0x13fc027803c81b7)) (q (w 0x376316850500de 0x1bc02e85070295 0x1cb4608879c81c3 0x1e643ca879b0f3e) (w 0x1f0c3ef822c81c7 0x21c23f818f01cb 0x1dec064872e81cf 0x3261ce80e301ce))) (q (q (w 0x1daa073c0650f89 0x3261c280c9009e 0x16941e3803b00d5 0x26c3af403b840a) (w 0x1d5c3ad87630e4a 0x1d6a035c39d0192 0xec035806501ce 0xe640a2862902d2)) (q (w 0x2c6a01dc39704aa 0x1c943af870d069a 0x1d6c3ae87510ec6 0x8fc12480c280cb) (w 0x10044b6406b8586 0x934563809b8056 0x7bc03583b7049e 0x2204005803b06fe)))) (q (q (q (w 0x37404a80e10c52 0x15c27f85070c5a 0x174282800913c2 0x129c25480d900de) (w 0x246a01dc0db0bc6 0x36c2f1803b100a 0x18a201dc06f0952 0x30e1e3806b884a)) (q (w 0x25b2064c26d0085 0x2784064881d07aa 0x1bc2f680c98a0a 0x1ccc0308a6a81b7) (w 0x3861a187a30efe 0x1cba073c8090ef9 0x1e943d387a90fee 0x130c07080e700c2))) (q (q (w 0x16841e384010886 0x1bc28289e109fe 0x6b407d83430012 0x16406c837d06fe) (w 0xba4282862d022a 0x12d403789350bda 0x1bc02e800b01b6 0x19c401e812680c3)) (q (w 0x36c25a8061000a 0x904127824d0c52 0x17402b84ff0a0e 0x186037803b126a) (w 0x1d6c3d1847f0f6d 0x1e0c1f0873681b7 0x36c05c875f0f4e 0x9541ca805b01c6))))) (q (q (q (q (w 0x18a42cb80590086 0x94c1ce876b0aae 0x13fc31683b70546 0x17b4174850500ae) (w 0x254030800901b2 0x5400d802113c2 0xec49a80dd024e 0x6e283806f00ba)) (q (w 0x110c06d816d0f5d 0xf1c02d840101c6 0x10c2d08255072a 0x2427f862d00b2) (w 0x278404a806f0a0a 0x18a4283876b054e 0x8606c839d00ae 0x8416b82d50135))) (q (q (w 0x278402b84ff0c52 0x49c00a84ad0a0a 0x1bc02e893501ba 0xec2f6801b0496) (w 0x1414316804f0a0e 0x18b4027401b80de 0x1ba010c06f0a0a 0x17b402b86290192)) (q (w 0x6e01d801b096a 0x1d8a01dc07300d9 0x36c01d875d0a8e 0x165c1ce805b01c6) (w 0xee3b5803d0c52 0x1a3c2258379031d 0x1bfc3d786470cce 0x20a027c60d0ff2)))) (q (q (q (w 0x1e143df87390202 0x1c426180e1009e 0x6b41a18241004e 0xe5401d837f076e) (w 0x22ac021825512be 0x129425d85050c5a 0x179c2f782e90946 0x15c004806f126a)) (q (w 0x141c24f85ed0ed6 0xf427283fd012a 0x13fc06c89e10042 0x1f4071403b8036) (w 0x1fd41ce805b0d2e 0x1c4055829105aa 0x9544af8395004e 0xa9c3b5803d0086))) (q (q (w 0xff401d83f5047e 0xf404a84e50782 0x128c2f689350042 0x141c00d849f094a) (w 0x244f0805709fe 0x31c06c806f0a0a 0x134261400980ae 0x285200dc4ff0a0e)) (q (w 0xd02010c20b00ae 0x85c541892f0602 0x862013c0210c5a 0x18a201dc2c50c5a) (w 0x18b414f80438b0a 0x84162800900ae 0xe243fb8792809b 0x1eac1ce87af0e62)))))) (q (q (q (q (q (w 0x1eb43cb877d069e 0x166085862a809f 0x1ebc3d0844b009d 0x14fc25a404f8f56) (w 0x168448187f30f5a 0x42401c86290cc2 0xa8202cc10b00b2 0x16403886290b0a)) (q (w 0x18b43ac852d009e 0x141c02b84ff0a0a 0x83401d800b090a 0x9044658ac70486) (w 0x24298804d048a 0x84162808b004e 0x9e01082c5174a 0x308c2ea85850159))) (q (q (w 0x131c042403b8c5a 0x3140ba8762809b 0x24a44b6404f8eaa 0x15c2f9897b009a) (w 0xaec04e404d8042 0x1df43d687af0f66 0x13429887190f2e 0x13fc283881b0012)) (q (w 0x92c45b4059804e 0x8145e784150672 0x2f43d9405b842e 0x14c402ec7ad0e62) (w 0x13fc283881b0012 0x141427f80410f5e 0x2fc3d5805b0f2e 0x84282804100b2)))) (q (q (q (w 0x16627f80270012 0x12843b085850acd 0x16e163862d042e 0x12d425d86f90f65) (w 0x15c472867b0bde 0x1eac27f85071036 0x1744599801f0aae 0xa8c2c2858b014e)) (q (w 0x14143168b0100aa 0x2b1a00fc4ff0a0e 0x164163801f048a 0x110c01380090042) (w 0xb1c02d803b009a 0x24298802100b2 0x1ccc56e85de803f 0x27d2013c7a30efe))) (q (q (w 0x197424a403b80ae 0x1e943d3872f0f52 0x1d7c157804e80ab 0x13e3ad875d1162) (w 0xb3202cc44b00b9 0x9c02a805901ca 0x1341ce80e3009e 0x2429880570a0a)) (q (w 0x7c01e834f0ed6 0x9e01d850709fe 0x141402a80590f5d 0x13fc0248507069e) (w 0xf400485310f56 0x1dac27f80270076 0x102200fc04d003e 0x7c01082d707da))))) (q (q (q (q (w 0xf41b88692804f 0xee00f802109fe 0x1f343648b170931 0x7a01cc039007b) (w 0x2c0a024c0210d26 0x15c31680490086 0xe2010c0090042 0x1ebc3d087ab010e)) (q (w 0xec282801b0986 0x240200dc02709fe 0x1eac032803d00be 0x6b40f787af0f42) (w 0xec282801b06fe 0x14c4026802709fe 0x7c025876b0012 0x256200dc0210a0e))) (q (q (w 0x6c31386290bc2 0x3042004c00900ae 0x29bc004401b869a 0x2fec099400980ae) (w 0x10cc35d889a803f 0x5e00b800c8043 0x9e006800912ba 0x1ea201cc00d181a)) (q (w 0x171422587a50902 0xf601c87b28077 0x48c39283550ec5 0x10e1a1833b172a) (w 0x2ea024cbb5149d 0x13142338a9308ee 0x32026c7050166 0x140c389404f92f2)))) (q (q (q (w 0x50418d813a80af 0x16e5ec878a80b3 0x1d2a02ec04b06fd 0x106a030c75f0366) (w 0xabc2e2406d889e 0x1c0048b1e80df 0x120c26484b280e7 0x244c3407d8012)) (q (w 0x26004800c810b 0x1e7438f81bd0ebd 0x216042800c8117 0x2c204ac2af14e9) (w 0x46c40a409b926e 0x149c22c8524813b 0x54c04481a2814f 0x2ae39e89668113))) (q (q (w 0x132044c1d70111 0x244bb404d83e2 0x14040fc80a6815b 0x2c6004862e814f) (w 0xf3400780010809 0x18e4022866f0d6a 0x254c25e84eb0d46 0x22b442385130a22)) (q (w 0x1a5c34e869f0e0e 0x16e405840018896 0x2d0424180aa801f 0x11627f84650a46) (w 0x13ea055c4f70a49 0x2ce22e83c7079e 0x198412a86410fd1 0x2e610881910cae)))))))) (q (q (q (q (q (q (q (w 0x3205dc9390989 0x6e4384407380e6 0x6f439240bf8e1a 0x3205fc0bf039e) (w 0x121400640c78bf2 0x3662f1800c8193 0x3206dc91b0019 0x2c6400640dd953e)) (q (w 0x396606800c81c3 0x32073c3bf0019 0x1bc40064025804a 0x7600e800c81d3) (w 0x32011c0230019 0x29bc00640eb9882 0x126024800c81db 0x3203ec07d0019))) (q (q (w 0x9cc407400d808a 0x3d62dc89ca808b 0x5fa07bc0170a49 0x21ac0c940fd82ce) (w 0x1de0fc807681ff 0x4061dc8a1510bd 0x250a026c4ff0099 0x33c1bf86290b42)) (q (w 0x33e27b84ff03e6 0x1c62083c0171355 0x45e3cb87ab03aa 0x466169806701a5) (w 0x1a52059c5b70165 0xc409c411b8a0e 0x3d607a876a8063 0x170208ec27304b5)))) (q (q (q (w 0x14a41a7411f8886 0x14a42468162824b 0x21da053c1f9014e 0x5c07241298a12) (w 0xfe01f8bd681cb 0x1cb438a81b70ea9 0xef43b240bf817e 0x4ae2ac84c10036)) (q (w 0x372096c4ff02c1 0x2401240dd82b6 0x4be007876a804b 0x6e43db84f10e6d) (w 0x1d7c030808b0382 0x9c31440618f3a 0xb240b981ca8117 0x162098c1ad0776))) (q (q (w 0x172099c115005a 0x29e40d6801701da 0x6b41dd41358072 0x2405d85248273) (w 0x4f607680ce8177 0x5c053843914a9 0x29e00484cf0a4a 0x12ca09fc1ad026a)) (q (w 0x51e00487690922 0x6b41408a9d0415 0xdac2a64149826a 0x7c0a4c1350292) (w 0x82a00fc135027e 0xc608a885f0062 0xce26981150065 0x4e209fc13f0f55))))) (q (q (q (q (w 0x22a00fc01f16c2 0xee41dd83710b86 0x4fc098801f035a 0x12e200fc1350292) (w 0x43421d800b0192 0x14c08887cb0012 0x7c05888430f96 0x5c0d681350012)) (q (w 0x4c60d6829c8117 0xc442f8b8501f1 0x25740544031800e 0x217407681310062) (w 0x44403e80b10116 0x210c0d687cb00a6 0x22e09a8009003e 0x82c54b83711655))) (q (q (w 0x46c167800b01be 0x14c0888a9b0116 0x7c42181ad0f96 0x23f200fc1350012) (w 0x240f54053916a 0x7c04781168117 0x694009808b011f 0x22e0d680090242)) (q (w 0x22c02c84cf011d 0x6a40098121035a 0x4e09081ad0012 0x1e5a02cc1ad0235) (w 0x1cc4045c719039e 0x4e02c801f0026 0xf1c10583d51175 0x33202cc06900ce)))) (q (q (q (w 0x2445f40678ee6 0x15ac27a408f835a 0x24047881b0a56 0x23e009801f035a) (w 0x14ac27a802f00cd 0x24047834f017e 0xbe009801f035a 0x7c0d680090249)) (q (w 0x5e401940678026 0x162019c52b09ea 0x4cc0a0813b01e6 0x454019881b005a) (w 0x7c0d6802f00ce 0xb40a3402f8026 0xbc1158035022a 0x4c003801f035a))) (q (q (w 0xce12b87b4805f 0xb6410580f10305 0x6b401680d30232 0x206c08487f300d2) (w 0x7c009802f099e 0x1400e80fc80b3 0x1a40d680cd000e 0x19f2002c81b0212)) (q (w 0x8443cb829301ce 0xca033c0710ab2 0x143be8067015a 0x2400b805900c2) (w 0x34c15384d501a2 0x33404980910ed6 0x1fcc03481ad005a 0x133c00f881b0212)))))) (q (q (q (q (q (w 0x2fa002c013005e 0xd3c017c22b009a 0x16009801f000a 0xd426784f50a49) (w 0x6b400480bf1036 0x141fc8013003e 0xd3c37b8a928067 0x6400a8033005a)) (q (w 0x14009801f0012 0x4c00f802e802b 0x3cc0b180f68033 0x45409d80050012) (w 0x540d68019099e 0x6408a84cf028e 0x1e00a8007035a 0x4ec079856b0185))) (q (q (w 0x4241a78015022a 0x6b400f8009000a 0x117400b8013000e 0x6b408a813b01e6) (w 0x206c084834f002a 0x1400f8013000e 0x6619e87aa802b 0x143f987c700d5)) (q (w 0x4c003834f002a 0x24341e34005803e 0x2425c40078012 0x5600489e28027) (w 0x1312016c10b00e5 0x149c292802f88da 0x1c8400b40338012 0x1cc4045803309e6)))) (q (q (q (w 0x7c0a1801f035a 0x25c32f80b28067 0x2243a240358012 0x45c01a802d0016) (w 0x2b43cb87ab039a 0x1400f800900fa 0x15a002c0330222 0x142678859002e)) (q (w 0x156a002c033035a 0x7c0d680090156 0x6401984cf000a 0x1b5a002c01f000a) (w 0x47a00cc52f0c7a 0x12ec31185230b2e 0x22b45d1860f0bde 0xebc34d869d0fd6))) (q (q (w 0x189a00fc0090ab2 0x21fa019c6290756 0x1ebc53c87a1057a 0xd63c58009010a) (w 0x2422e8897078d 0x15e073869a809b 0x5c4fa4059902a 0x1cd4052871c80c3)) (q (w 0xd43cb40678f6a 0x3240934035800a 0x1a600484b7095e 0x3fc0c9838d02a1) (w 0x13632f804c80d7 0x22d42ac87d50529 0x643d687af007a 0x200a039c105030e))))) (q (q (q (q (w 0xcbc040868b0032 0xf445a80830ab2 0xe4403987ad0f5e 0x187c0a7814d071e) (w 0x84362894680e7 0x243d08ab1010e 0xa5412c80188043 0x198c481867f0a76)) (q (w 0x1c62041c18f0cc2 0x20c0388075009a 0x156403e80210b6e 0x1eac01e805f116a) (w 0x40c08287ad0f5e 0x1dac039861f01f6 0x2402580ad001e 0x1ec17780188043))) (q (q (w 0x1ac197853b0102 0x1ebc01e88b50ab2 0x198432089030f5a 0x12c0398021031a) (w 0x187c056800f0ed6 0x3e002804b0efa 0x1e8445a808700d5 0x21400740198efa)) (q (w 0x1dc053400f8f16 0x3c025877d00be 0x33c02d80188043 0x5c58580ed0ed6) (w 0xe400780ad0096 0x4f2007c0090042 0x3a00cc04b09ee 0x2642007c78b14f2)))) (q (q (q (w 0x3c3ac40218012 0x1f4018800a801f 0xb4088885d0042 0x6c3988a9b002e) (w 0x3c3d087af0f5a 0x25dc3d5803d14f2 0x6e00489870012 0x6c010c04b0ef9)) (q (w 0x1cc409587188037 0x2c2c3d087b30f5a 0x3c0f181df0096 0x1ebc0048a790036) (w 0x261c3d580ad0072 0x24413401b8012 0xc60048972805b 0x232026c009165d))) (q (q (w 0x24051405b8012 0x1ae004854880bf 0x29da038c0090181 0xac42cc40098012) (w 0x1e8401e87190ab2 0x110c3d682110f5e 0x16e44e280bb0ed6 0x79c43e80270b6e)) (q (w 0x3e042801b001e 0x17a00dc28905c5 0xa24038405f8512 0x126144804880e3) (w 0x3a039c2890135 0x3e01080ad000a 0xc8c06a80590f0d 0x8443c98559001e))))))) (q (q (q (q (q (q (w 0x1042f5871a8043 0x1d6007879680b3 0x84407838d00c5 0x1a5c3fa82af0422) (w 0x1ebc09787ad102a 0xf400280750696 0x2b401c8a7900c2 0xe7c017812c8043)) (q (w 0x843be402f83ca 0x3c01a87588043 0xcfa030c0f5006b 0x44c25d834300e6) (w 0x15643988095082e 0x1eb401e844b017a 0x16c03a8a790f42 0x18401a80210246))) (q (q (w 0x1eac3d780ad0072 0x79402f821280b7 0x16c0308021006a 0x2fe40e186f280b7) (w 0xf438c80b711aa 0x185c09187a10f5a 0xd453c800f0036 0x16c3d7802100c2)) (q (w 0x21400280ad00ea 0x3a010c385001f 0x56c007403582ba 0x16e1cb800e807b) (w 0x3a008c011001d 0x36c007405f924e 0x1ce550800e80c3 0x3a03ac39b001d)))) (q (q (q (w 0x84001407781c2 0x1ae035800e8007 0x3a03dc1ff001d 0x267c007407d8956) (w 0x96012800e8103 0x3a041c0e9001d 0x8c007401d803a 0x126024800e8047)) (q (w 0x472044c0b9001d 0x4a400740218042 0x2363ff800e8117 0xfa007c0dd001d) (w 0xabc2b18291101e 0x19c010806c807f 0x22b431d80010cf2 0x83c08180470006))) (q (q (w 0x111434e8bd70422 0xd2c40a8595113a 0x609782af0142 0x32a001c1f500fd) (w 0x18a42f785970076 0x1a6c3f582af0c4e 0x38c40a869d115a 0x5c097834f073a)) (q (w 0x21407287af015a 0x1e54077879a8043 0x1a2023c7550ef2 0x122a033c9bf06a6) (w 0x17bc06b82b517ae 0x12ec2628517015e 0x1fac34b87cd015a 0x4bc00288150d36))))) (q (q (q (q (w 0x110c479806e80d3 0x1a744568069137e 0x1cc40238017102a 0xe7401080ad000a) (w 0x1eba010c12f01ca 0x9400b802113ea 0x2f3c38080488043 0x1ec0978077015a)) (q (w 0x1143c240478022 0x12241f387db0dc6 0x27401d89b90fb2 0x1fd415786730896) (w 0x211c34e88ad0d2e 0x39a01dc8150d3e 0x2b743da87b90fae 0x152022c12f0efe))) (q (q (w 0x1a6c05680450076 0x4bc3d78005102a 0x214072839d0f2e 0x1f4129820a8077) (w 0x9542ab85970052 0x30b4573806d016a 0x83411c844f00f2 0x16a014c12f055e)) (q (w 0xa3c031825505d2 0x1a5c3fa82af0052 0x205434e864f115a 0x7a014ca15025e) (w 0xa43d287a90066 0x1a6c3f5802f0036 0x1ebc40a869d115a 0x21400b80ad025e)))) (q (q (q (w 0xe7401d87970042 0x1df400280e506fa 0x1fd412a85628037 0x83410e8697011a) (w 0x1ebc0058061102a 0x4bc091804300e2 0x1dc008807b030a 0x1e5c0108047015a)) (q (w 0x29e404280050036 0x251c04487b48037 0x7bc0328ae50082 0x12ec07d8b911052) (w 0x51406c804d000e 0x17403a805b00e6 0x3b42d08581018e 0x4bc00b86290c4e))) (q (q (w 0x2c42da80e5010a 0x12c3be801b0096 0x20a403340078036 0x16842c084c500ea) (w 0x12c00c80170c52 0x6c05885b501ca 0x4a003ca79000e 0x2c1ea819501b2)) (q (w 0x1741e3807500b6 0x3b42d08581018e 0x3c31480810c4e 0xe400d80b1004e) (w 0x13a003c005000e 0x1c61b80eb0b46 0x237c5f087a8801f 0x1a1c5eb832c8027)))))) (q (q (q (q (w 0x205444e8697010e 0x4e15780130696 0x4bc3d080870001 0x205434b87f5007e) (w 0x29e409787b30696 0x63cb80ad0072 0x1dec5b58099006d 0x1e142ac8a79055e)) (q (w 0x1e5c000877f0f02 0x601c80ad025e 0x2054108855900ad 0x1d44062875d0ec6) (w 0x2b401c80010eaa 0x21401287af025e 0x1c270800e8003 0x15642de400f8002))) (q (q (w 0xc459b40198f3a 0x4c07d802d08fa 0x5c00689bf0f5e 0x294056812f099e) (w 0x1e5c0078001000e 0x943ac8a790efa 0x2c8c04f4001800a 0x36003800100d6)) (q (w 0x1e7c3ca82110031 0x162007c7790f36 0x14a009c8750fae 0x4c3d986070fea) (w 0x3c02086170f5e 0xe4006812f015a 0x36042800514f2 0x78400384cf020d)))) (q (q (q (w 0x3e0038001001a 0x3c086808b0015 0x400681e100be 0x4dc00a400d800e) (w 0x2c00e80230012 0x20c19d8035007a 0x40068011021e 0x4040034001800e)) (q (w 0x14411c40098002 0x1ba4547870717ae 0x10042e283c90de6 0x92c1248145054e) (w 0x1fcc1e38075076e 0x16842c0885f0416 0x285407680c70b2e 0x1ebc01386270c52))) (q (q (w 0x12c04280410056 0x4bc57280050162 0x2b400380010006 0x77c00b80088007) (w 0x29e400080070006 0xc0fc80a68007 0x1000e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h45 h55 h61 h94 h95 h107 h109 h114 h117 h123 h126 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have good : Claims4 f s2574500 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z828,Z1850,(R u126 Z3010 126)⟩,⟨Z317,(R u82 Z1114 82),Z2062,Z3542⟩,⟨Z518,Z1277,(R u127 Z2416 127),Z3866⟩,⟨(R Z722 u94 94),Z1445,(R u117 Z2730 117),Z4044⟩⟩,⟨⟨(R u65 Z128 65),Z960,(R u98 Z1938 98),(R u126 Z3220 126)⟩,⟨Z344,(R Z1179 u95 95),(R u107 Z2200 107),Z3619⟩,⟨(R u107 Z556 107),(R Z1337 u94 94),Z2476,Z3916⟩,⟨(R Z771 u95 95),Z1503,(R u126 (R u117 Z2787 117) 126),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨Z194,(R u82 Z998 82),Z2010,Z3333⟩,⟨Z387,Z1212,Z2242,Z3688⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),Z2621,Z3946⟩,⟨Z787,(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z4162⟩⟩,⟨⟨Z249,Z1057,Z2043,Z3463⟩,⟨(R u65 Z440 65),Z1231,Z2268,Z3800⟩,⟨(R Z667 u109 109),Z1426,Z2678,Z3978⟩,⟨Z810,Z1799,Z2947,Z810⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z910 82),(R u117 Z1894 117),(R (R Z3092 u59 59) u64 64)⟩,⟨Z328,Z1129,(R u34 Z2128 34),Z3575⟩,⟨Z541,(R Z1286 u81 81),(R u127 Z2428 127),Z3895⟩,⟨(R Z745 u31 31),(R u61 Z1456 61),(R u117 Z2739 117),Z4053⟩⟩,⟨⟨Z141,(R Z964 u81 81),(R u98 Z1949 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z349,Z1184,(R u107 Z2209 107),Z3635⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),(R Z2486 u128 128),Z3923⟩,⟨(R Z775 u95 95),Z1606,Z2795,Z4112⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1008 82),Z2016,Z3341⟩,⟨Z399,Z1216,(R u107 Z2253 107),Z3758⟩,⟨Z620,Z1400,Z2633,Z3955⟩,⟨Z791,Z1746,Z2895,Z791⟩⟩,⟨⟨Z288,(R u117 Z1064 117),Z2047,Z3488⟩,⟨(R u65 Z449 65),Z1235,Z2342,Z3826⟩,⟨Z671,Z1430,Z2682,Z4022⟩,⟨Z814,(R u34 Z1814 34),(R (R Z2960 u123 123) u125 125),Z814⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z935,(R u34 Z1911 34),Z3112⟩,⟨Z332,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3591⟩,⟨(R u107 Z545 107),(R u18 Z1299 18),(R (R Z2459 u47 47) u64 64),Z3901⟩,⟨(R (R Z749 u31 31) u47 47),(R u61 Z1467 61),(R (R u117 Z2750 117) u125 125),Z4061⟩⟩,⟨⟨Z175,(R u18 Z971 18),(R (R Z1982 u47 47) u55 55),Z3317⟩,⟨Z353,Z1192,(R u107 Z2218 107),Z3642⟩,⟨Z592,Z1369,(R u117 Z2525 117),(R (R Z3930 u45 45) u109 109)⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),(R u127 Z2840 127),(R (R Z4130 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1012 82),Z2025,Z3397⟩,⟨Z403,Z1223,(R u107 Z2257 107),Z3763⟩,⟨(R Z643 u45 45),Z1410,(R Z2642 u123 123),Z3964⟩,⟨Z795,Z1779,(R Z2907 u128 128),Z795⟩⟩,⟨⟨Z300,(R u18 Z1081 18),Z2054,Z3496⟩,⟨Z497,(R Z1260 u17 17),Z2368,Z3831⟩,⟨Z701,Z1437,Z2692,Z4030⟩,⟨Z818,(R u98 Z1828 98),Z2969,Z818⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z949,(R u34 Z1924 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z340,Z1161,(R u98 Z2161 98),Z3615⟩,⟨Z550,(R u82 Z1323 82),Z2463,(R (R Z3908 u45 45) u109 109)⟩,⟨Z754,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2778 u50 50) u53 53) u62 62),Z4070⟩⟩,⟨⟨Z185,(R u18 Z983 18),Z1990,Z3324⟩,⟨Z382,Z1200,(R (R u107 Z2222 107) u123 123),Z3680⟩,⟨Z612,(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3938⟩,⟨Z783,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 (R u117 Z2847 117) 127),Z4139⟩⟩,⟨⟨(R u65 Z237 65),Z1037,Z2039,Z3452⟩,⟨(R u1 Z417 1),Z1227,Z2262,Z3784⟩,⟨Z652,Z1421,Z2652,(R (R Z3971 u45 45) u109 109)⟩,⟨Z806,(R u107 Z1790 107),Z2912,Z806⟩⟩,⟨⟨Z310,(R u18 Z1094 18),Z2058,Z3524⟩,⟨(R Z510 u66 66),Z1267,(R u126 Z2374 126),Z3860⟩,⟨Z715,Z1441,(R Z2697 u114 114),Z4035⟩,⟨Z822,(R u98 Z1838 98),(R u126 Z2997 126),Z822⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,(R Z3015 u114 114)⟩,⟨Z318,(R u82 Z1115 82),(R u107 Z2093 107),Z3543⟩,⟨Z524,Z1280,(R u127 Z2418 127),Z3868⟩,⟨(R Z723 u94 94),Z1446,(R u117 Z2732 117),Z4046⟩⟩,⟨⟨(R u65 Z129 65),Z961,(R u98 Z1942 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z345,(R Z1180 u95 95),(R u107 Z2201 107),Z3620⟩,⟨(R u107 Z557 107),Z1341,(R Z2482 u128 128),Z3918⟩,⟨Z772,Z1512,(R u126 (R u117 Z2788 117) 126),Z4105⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z999 82),Z2011,Z3335⟩,⟨Z388,Z1213,(R Z2247 u43 43),Z3729⟩,⟨Z617,Z1394,Z2627,Z3949⟩,⟨Z788,(R u98 Z1736 98),(R (R Z2881 u55 55) u64 64),Z4163⟩⟩,⟨⟨Z261,(R u117 Z1058 117),Z2044,Z3464⟩,⟨(R u65 Z443 65),Z1232,Z2269,Z3813⟩,⟨(R Z668 u109 109),Z1427,Z2679,Z3979⟩,⟨Z811,(R u34 Z1801 34),Z2948,Z811⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1900 u97 97) u109 109),(R (R Z3093 u59 59) u64 64)⟩,⟨Z329,Z1135,(R u98 Z2145 98),Z3577⟩,⟨(R u107 Z542 107),Z1288,Z2435,Z3896⟩,⟨(R Z746 u47 47),(R u61 Z1457 61),(R u117 Z2745 117),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R Z165 u2 2),(R Z966 u81 81),(R u98 Z1950 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z350,Z1187,(R u107 Z2211 107),Z3637⟩,⟨Z569,(R (R Z1364 u31 31) u59 59),(R Z2487 u128 128),Z3924⟩,⟨(R Z776 u95 95),Z1617,(R u126 Z2799 126),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1009 82),Z2019,Z3359⟩,⟨Z400,Z1217,(R u107 Z2254 107),Z3760⟩,⟨Z621,Z1401,Z2636,Z3957⟩,⟨Z792,Z1765,Z2898,Z792⟩⟩,⟨⟨(R Z296 u66 66),(R u117 Z1065 117),Z2051,Z3491⟩,⟨(R u65 Z450 65),Z1236,Z2344,Z3828⟩,⟨Z681,Z1432,Z2683,(R (R Z4024 u45 45) u109 109)⟩,⟨Z815,(R u34 Z1815 34),(R (R Z2961 u123 123) u125 125),Z815⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z936,(R u34 Z1917 34),Z3113⟩,⟨Z333,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3602⟩,⟨Z546,(R u18 Z1303 18),(R (R Z2460 u47 47) u64 64),Z3902⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1468 u31 31),(R (R u117 Z2751 117) u125 125),Z4063⟩⟩,⟨⟨Z176,(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),Z3318⟩,⟨Z377,Z1197,(R (R u107 Z2219 107) u123 123),Z3644⟩,⟨Z594,Z1370,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3931⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),(R u127 Z2841 127),(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1021,Z2028,Z3399⟩,⟨Z405,Z1224,(R u107 Z2258 107),Z3764⟩,⟨Z646,Z1412,(R Z2645 u123 123),Z3965⟩,⟨Z796,(R u107 Z1780 107),(R Z2909 u128 128),Z796⟩⟩,⟨⟨Z307,(R u18 Z1083 18),Z2055,Z3500⟩,⟨Z498,Z1262,(R u126 Z2369 126),Z3832⟩,⟨Z704,Z1438,Z2693,Z4031⟩,⟨Z819,(R u98 Z1829 98),(R u126 Z2992 126),Z819⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z950,(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z341,Z1162,(R u98 Z2163 98),Z3616⟩,⟨(R u107 Z551 107),(R u82 Z1328 82),Z2465,Z3909⟩,⟨Z757,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u126 (R u117 Z2781 117) 126),Z4073⟩⟩,⟨⟨Z186,(R u18 Z985 18),Z2003,Z3325⟩,⟨Z383,Z1202,Z2223,Z3683⟩,⟨Z613,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨Z784,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z2849 127),Z4154⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1048 u17 17) u53 53),Z2040,Z3458⟩,⟨(R u1 Z420 1),Z1228,Z2265,Z3787⟩,⟨Z656,Z1423,Z2655,Z3972⟩,⟨Z807,Z1791,(R u61 Z2919 61),Z807⟩⟩,⟨⟨Z314,(R u18 Z1095 18),Z2059,Z3536⟩,⟨Z512,Z1268,(R u126 Z2375 126),Z3861⟩,⟨(R Z718 u94 94),Z1442,(R Z2699 u114 114),Z4038⟩,⟨Z823,(R u98 Z1839 98),(R u126 Z2998 126),Z823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),(R (R (R Z1877 u33 33) u45 45) u53 53),Z3071⟩,⟨Z319,(R u82 Z1121 82),(R u107 Z2106 107),Z3559⟩,⟨Z529,(R Z1282 u81 81),(R u127 (R u107 Z2425 107) 127),Z3875⟩,⟨Z724,Z1447,(R u117 Z2733 117),Z4048⟩⟩,⟨⟨(R u65 Z130 65),Z962,(R u98 Z1943 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z347,(R Z1181 u95 95),(R u107 Z2203 107),Z3632⟩,⟨(R u107 Z558 107),Z1349,(R Z2484 u128 128),Z3919⟩,⟨(R Z773 u95 95),Z1514,(R u126 Z2793 126),Z4108⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1000 82),Z2013,Z3337⟩,⟨Z395,Z1214,(R u107 Z2250 107),Z3745⟩,⟨Z618,Z1395,Z2630,(R (R Z3951 u45 45) u109 109)⟩,⟨Z789,(R u98 Z1739 98),(R (R Z2883 u55 55) u64 64),Z4165⟩⟩,⟨⟨(R Z270 u2 2),(R u117 Z1059 117),Z2045,Z3465⟩,⟨(R u65 Z446 65),Z1233,Z2275,Z3817⟩,⟨(R Z669 u109 109),Z1428,Z2680,Z4017⟩,⟨Z812,(R u34 Z1803 34),Z2958,Z812⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z917,Z1905,(R (R Z3094 u59 59) u64 64)⟩,⟨Z330,(R Z1150 u31 31),(R u98 Z2148 98),Z3578⟩,⟨Z543,(R u18 Z1293 18),(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1465 61),(R (R u117 Z2747 117) u125 125),Z4056⟩⟩,⟨⟨Z172,(R Z967 u81 81),Z1958,(R u127 Z3260 127)⟩,⟨Z351,Z1190,(R u107 Z2214 107),Z3639⟩,⟨Z585,(R (R Z1366 u31 31) u59 59),Z2488,Z3925⟩,⟨Z777,Z1623,(R u127 (R u117 Z2834 117) 127),(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1010 82),Z2020,Z3378⟩,⟨Z401,Z1218,(R u107 Z2255 107),Z3761⟩,⟨Z630,Z1404,Z2639,Z3959⟩,⟨Z793,(R (R Z1770 u33 33) u43 43),Z2904,Z793⟩⟩,⟨⟨(R Z298 u66 66),(R u117 Z1069 117),Z2052,Z3493⟩,⟨(R u65 Z452 65),Z1239,(R (R Z2354 u45 45) u62 62),Z3829⟩,⟨Z694,Z1433,Z2690,Z4025⟩,⟨Z816,(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z816⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z941 u17 17),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z334,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3613⟩,⟨(R u107 Z547 107),(R u82 Z1316 82),(R Z2461 u64 64),Z3903⟩,⟨Z751,Z1490,(R (R u117 Z2752 117) u125 125),Z4067⟩⟩,⟨⟨Z177,(R u18 Z973 18),(R (R Z1984 u47 47) u55 55),Z3319⟩,⟨Z378,Z1198,(R (R u107 Z2220 107) u123 123),Z3661⟩,⟨Z597,Z1381,Z2594,Z3934⟩,⟨Z781,Z1649,(R u127 (R u117 Z2843 117) 127),Z4135⟩⟩,⟨⟨(R u65 Z232 65),Z1023,Z2029,Z3434⟩,⟨Z406,Z1225,(R u107 Z2259 107),Z3773⟩,⟨Z647,Z1413,(R Z2646 u123 123),Z3966⟩,⟨Z797,(R u107 Z1781 107),(R Z2910 u128 128),Z797⟩⟩,⟨⟨Z308,(R u18 Z1087 18),Z2056,Z3505⟩,⟨Z501,Z1264,Z2370,Z3854⟩,⟨Z706,Z1439,(R Z2695 u114 114),Z4032⟩,⟨Z820,(R u98 Z1836 98),Z2994,Z820⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z951,(R u98 Z1936 98),(R Z3123 u128 128)⟩,⟨Z342,Z1165,Z2166,Z3617⟩,⟨(R u107 Z554 107),(R u82 Z1329 82),Z2468,Z3912⟩,⟨Z761,(R (R Z1498 u94 94) u125 125),(R u117 Z2782 117),Z4075⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z986 18),Z2008,Z3327⟩,⟨Z384,Z1210,Z2235,Z3684⟩,⟨Z614,(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨Z785,(R (R Z1657 u95 95) u128 128),(R u127 Z2850 127),Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1051,Z2041,Z3460⟩,⟨(R u65 Z434 65),Z1229,Z2266,Z3789⟩,⟨Z658,Z1424,Z2665,Z3975⟩,⟨Z808,(R u107 Z1792 107),(R u61 Z2930 61),Z808⟩⟩,⟨⟨Z315,(R u82 Z1103 82),Z2060,Z3539⟩,⟨Z513,Z1273,(R Z2377 u109 109),Z3862⟩,⟨(R Z720 u94 94),Z1443,(R u117 Z2727 117),(R (R Z4040 u45 45) u109 109)⟩,⟨Z825,(R u98 Z1840 98),(R u126 Z3003 126),Z825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),(R u117 Z1881 117),Z3091⟩,⟨Z320,(R Z1126 u94 94),(R (R Z2115 u97 97) u109 109),Z3572⟩,⟨Z539,(R Z1285 u81 81),(R u127 (R u107 Z2427 107) 127),Z3881⟩,⟨Z735,Z1455,(R u117 Z2736 117),Z4050⟩⟩,⟨⟨Z139,Z963,(R u98 Z1948 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z348,Z1182,(R u107 Z2207 107),Z3633⟩,⟨Z559,Z1355,(R Z2485 u128 128),Z3922⟩,⟨(R Z774 u95 95),(R Z1525 u62 62),(R u126 Z2794 126),Z4110⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1007 82),Z2014,Z3339⟩,⟨Z396,Z1215,(R u107 Z2252 107),Z3756⟩,⟨Z619,Z1399,Z2632,Z3952⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2884 u55 55) u64 64),Z790⟩⟩,⟨⟨Z287,Z1063,Z2046,Z3467⟩,⟨(R u65 Z447 65),Z1234,Z2329,Z3823⟩,⟨(R Z670 u109 109),Z1429,Z2681,Z4019⟩,⟨Z813,(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),Z813⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z934,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z331,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3579⟩,⟨Z544,(R u18 Z1297 18),(R (R Z2458 u47 47) u64 64),Z3900⟩,⟨(R (R Z748 u31 31) u47 47),(R u61 Z1466 61),(R (R u117 Z2748 117) u125 125),Z4059⟩⟩,⟨⟨Z174,Z970,(R (R Z1979 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z352,Z1191,(R (R u107 Z2217 107) u123 123),Z3641⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3928⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),(R u127 Z2837 127),(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1011 82),Z2021,Z3395⟩,⟨Z402,Z1222,(R u107 Z2256 107),Z3762⟩,⟨Z632,Z1407,(R Z2641 u123 123),Z3963⟩,⟨Z794,(R u107 Z1777 107),(R Z2906 u128 128),Z794⟩⟩,⟨⟨(R Z299 u66 66),(R Z1070 u81 81),Z2053,Z3495⟩,⟨Z486,Z1247,(R u126 Z2367 126),Z3830⟩,⟨Z695,Z1436,Z2691,Z4028⟩,⟨Z817,(R u98 Z1827 98),Z2965,Z817⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z948,(R u34 Z1923 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z335,Z1156,(R u98 Z2160 98),Z3614⟩,⟨(R u107 Z548 107),(R u82 Z1322 82),Z2462,Z3906⟩,⟨Z752,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2753,(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨Z184,(R u18 Z981 18),Z1988,Z3321⟩,⟨Z380,Z1199,(R (R u107 Z2221 107) u123 123),Z3670⟩,⟨Z610,(R Z1388 u95 95),Z2604,Z3936⟩,⟨Z782,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 (R u117 Z2846 117) 127),Z4137⟩⟩,⟨⟨(R u65 Z233 65),Z1025,Z2031,Z3445⟩,⟨(R u1 Z408 1),Z1226,Z2261,Z3774⟩,⟨Z650,Z1414,Z2647,Z3969⟩,⟨Z805,(R u107 Z1789 107),(R Z2911 u128 128),Z805⟩⟩,⟨⟨Z309,(R u18 Z1089 18),Z2057,Z3517⟩,⟨(R Z509 u66 66),Z1265,(R u126 Z2371 126),Z3858⟩,⟨Z710,Z1440,(R Z2696 u114 114),Z4034⟩,⟨Z821,(R u98 Z1837 98),Z2995,Z821⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z952,(R u98 Z1937 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z343,(R Z1177 u95 95),(R u107 Z2197 107),Z3618⟩,⟨Z555,(R u82 Z1334 82),Z2474,Z3914⟩,⟨Z765,(R (R Z1499 u95 95) u125 125),(R u117 Z2783 117),Z4077⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z997 82),Z2009,Z3328⟩,⟨Z385,Z1211,Z2240,Z3686⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z786,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z4156⟩⟩,⟨⟨Z244,(R u117 Z1053 117),Z2042,Z3462⟩,⟨(R u65 Z437 65),Z1230,Z2267,Z3792⟩,⟨(R Z666 u109 109),Z1425,(R Z2671 u50 50),Z3977⟩,⟨Z809,(R Z1795 u97 97),Z2946,Z809⟩⟩,⟨⟨Z316,(R u82 Z1109 82),Z2061,Z3540⟩,⟨Z517,Z1274,(R u127 (R u107 Z2414 107) 127),Z3864⟩,⟨(R Z721 u94 94),Z1444,(R u117 Z2729 117),Z4041⟩,⟨Z827,(R u98 Z1841 98),(R u126 Z3004 126),Z827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
