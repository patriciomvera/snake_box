import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1779120 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1974503) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 974943) (lf 1269787) (lf 1269787)) (node (lf 4353710855362368126998) (lf 117661569302606) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 128656686538890)) (node (node (lf 11476787339) (lf 1990771) (lf 11476787339) (lf 11476787339)) (node (lf 1302559) (lf 113259361976336) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 1982578) (lf 136902151184537) (lf 136902151184537)) (lf 16309182611)) (node (node (lf 7600842263877932630150) (lf 7986896983) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 127005875298439) (lf 105563719991326) (lf 127005875298439) (lf 127005875298439)) (lf 139101174472891) (lf 14832787611)) (node (node (lf 87421443301523) (lf 8255332411) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622097) (lf 1490998) (lf 35737416622097) (lf 35737416622097)) (lf 4722659250934311747632) (lf 1769680))) (node (node (node (lf 9597689991) (lf 1925327) (lf 9597689991) (lf 9597689991)) (node (lf 12550643867) (lf 8658067577) (lf 12550643867) (lf 12550643867)) (node (lf 101167352135846) (lf 136353267253326) (lf 101167352135846) (lf 101167352135846)) (lf 114912858300615)) (node (node (lf 9664831626) (lf 1990834) (lf 9664831626) (lf 9664831626)) (node (lf 10671538318) (lf 136349106503696) (lf 10671538318) (lf 10671538318)) (node (lf 1531963) (lf 133056342933606) (lf 1531963) (lf 1531963)) (lf 4353854988144777674774)) (node (node (lf 14161191059) (lf 7986667575) (lf 14161191059) (lf 14161191059)) (node (lf 102816082649227) (lf 126454441230366) (lf 102816082649227) (lf 102816082649227)) (lf 138551351550108) (lf 14765605018)) (node (node (lf 100615582834823) (lf 4722929499901061201980) (lf 100615582834823) (lf 100615582834823)) (node (lf 106114751783057) (lf 113262180548666) (lf 106114751783057) (lf 106114751783057)) (lf 12953551032) (lf 531481387455791142))) (node (node (node (lf 11208417415) (lf 1695919) (lf 11208417415) (lf 11208417415)) (node (lf 10671579275) (lf 8658034753) (lf 10671579275) (lf 10671579275)) (node (lf 1515577) (lf 128657222615126) (lf 1515577) (lf 1515577)) (lf 16174948559)) (node (node (lf 87420906365067) (lf 68727329415221) (lf 87420906365067) (lf 87420906365067)) (node (lf 35736342732825) (lf 136349643374616) (lf 35736342732825) (lf 35736342732825)) (node (lf 103366643826842) (lf 136355146301546) (lf 103366643826842) (lf 103366643826842)) (lf 118761685827734)) (node (node (lf 12013756563) (lf 4722911483302723125304) (lf 12013756563) (lf 12013756563)) (node (lf 279249568330498086) (lf 102266258800686) (lf 279249568330498086) (lf 279249568330498086)) (lf 4362592287) (lf 1810589)) (node (node (lf 118209782145171) (lf 16980345020) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816619585683) (lf 131953878499386) (lf 102816619585683) (lf 102816619585683)) (lf 1630279) (lf 62129454243913))) (node (node (node (lf 10201669766) (lf 576522881959002160) (lf 10201669766) (lf 10201669766)) (node (lf 121506572230805) (lf 3342661) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524816023577) (lf 138552827412566) (lf 66524816023577) (lf 66524816023577)) (lf 1728595)) (node (node (lf 113810124955787) (lf 8121147495) (lf 113810124955787) (lf 113810124955787)) (node (lf 1368103) (lf 1277980) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 136355683172466) (lf 35738222026781) (lf 35738222026781)) (lf 16711885015)) (node (node (lf 10470203538) (lf 8389615731) (lf 10470203538) (lf 10470203538)) (node (lf 11745419407) (lf 1425454) (lf 11745419407) (lf 11745419407)) (lf 4228309039) (lf 6375989279)) (node (node (lf 118209782145159) (lf 1056863) (lf 118209782145159) (lf 118209782145159)) (node (lf 133053390700723) (lf 113262583201856) (lf 133053390700723) (lf 133053390700723)) (lf 127008023044231) (lf 68727060930667)))) (node (node (node (node (lf 1204359) (lf 1974479) (lf 1204359) (lf 1204359)) (node (lf 102815008792731) (lf 974911) (lf 102815008792731) (lf 102815008792731)) (node (lf 4353710854812276670486) (lf 1687630) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 6241755211)) (node (node (lf 13624270987) (lf 4501537042520553046098) (lf 13624270987) (lf 13624270987)) (node (lf 18144022454295) (lf 117657408552976) (lf 18144022454295) (lf 18144022454295)) (node (lf 105565532897432) (lf 2031736) (lf 105565532897432) (lf 105565532897432)) (lf 133055269986450)) (node (node (lf 114908697059465) (lf 7986896951) (lf 114908697059465) (lf 114908697059465)) (node (lf 126455515504774) (lf 113260301500446) (lf 126455515504774) (lf 126455515504774)) (lf 139101174472861) (lf 14832722075)) (node (node (lf 87421443301511) (lf 8255266875) (lf 87421443301511) (lf 87421443301511)) (node (lf 62126769446959) (lf 136351656640566) (lf 62126769446959) (lf 62126769446959)) (lf 4722659250934311747616) (lf 63229100089443))) (node (node (node (lf 10134610055) (lf 1925295) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776339) (lf 8658067569) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167352135830) (lf 138552290541646) (lf 101167352135830) (lf 101167352135830)) (lf 13893197967)) (node (node (lf 10470137994) (lf 16309174450) (lf 10470137994) (lf 10470137994)) (node (lf 87421510402190) (lf 100065759117336) (lf 87421510402190) (lf 87421510402190)) (node (lf 4501284810151336230954) (lf 136354877866086) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 119311441748119)) (node (node (lf 10403111059) (lf 4722911483303528562776) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 131951999451166) (lf 129205167055019) (lf 129205167055019)) (lf 4362592315) (lf 14094516378)) (node (node (lf 118209782161559) (lf 4722929499900524331068) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 1523770) (lf 132504104607919) (lf 132504104607919)) (lf 12953551024) (lf 15503777959))) (node (node (node (lf 13356032135) (lf 1080992568866095278) (lf 13356032135) (lf 13356032135)) (node (lf 12550660251) (lf 8657969217) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 131955757547606) (lf 35737953558553) (lf 35737953558553)) (lf 14027448465)) (node (node (lf 87420906365063) (lf 68727597867093) (lf 87420906365063) (lf 87420906365063)) (node (lf 35736342732817) (lf 138548666662936) (lf 35736342732817) (lf 35736342732817)) (node (lf 103366643761306) (lf 138554169589866) (lf 103366643761306) (lf 103366643761306)) (lf 118211594469526)) (node (node (lf 14161240211) (lf 2040024) (lf 14161240211) (lf 14161240211)) (node (lf 279249568330498062) (lf 105564793733166) (lf 279249568330498062) (lf 279249568330498062)) (lf 4228341815) (lf 16980353181)) (node (node (lf 100615985488007) (lf 16980345020) (lf 100615985488007) (lf 100615985488007)) (node (lf 133603213631667) (lf 133053390143546) (lf 133603213631667) (lf 133603213631667)) (lf 56630687948871) (lf 62129454243881))) (node (node (node (lf 10403029131) (lf 576522881958805552) (lf 10403029131) (lf 10403029131)) (node (lf 990878240020267148) (lf 86871082516496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 1884262) (lf 106115288719513) (lf 106115288719513)) (lf 16309215443)) (node (node (lf 96217938911367) (lf 8121147479) (lf 96217938911367) (lf 96217938911367)) (node (lf 56628540203047) (lf 138548935098396) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311931) (lf 138554706460786) (lf 68723839311931) (lf 68723839311931)) (lf 14564384921)) (node (node (lf 1237015) (lf 8389615723) (lf 1237015) (lf 1237015)) (node (lf 792729753094504590) (lf 131953073193006) (lf 792729753094504590) (lf 792729753094504590)) (lf 4228309023) (lf 14832836817)) (node (node (lf 7896026202252887867526) (lf 1056831) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 133053122240658) (lf 117660629778496) (lf 133053122240658) (lf 133053122240658)) (lf 126457663250566) (lf 68727060930637)))) (node (node (node (node (lf 1204363) (lf 1974447) (lf 1204363) (lf 1204363)) (node (lf 10671595675) (lf 778303) (lf 10671595675) (lf 10671595675)) (node (lf 101717107859607) (lf 128656685744206) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109)) (node (node (lf 11476885643) (lf 4501537042520552914994) (lf 11476885643) (lf 11476885643)) (node (lf 10671571094) (lf 1179664) (lf 10671571094) (lf 10671571094)) (node (lf 136351858475160) (lf 2064508) (lf 136351858475160) (lf 136351858475160)) (lf 4353854988144777773126)) (node (node (lf 936828446616682632) (lf 7986798679) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 58827831877675) (lf 117658348077086) (lf 58827831877675) (lf 58827831877675)) (lf 138551351550138) (lf 14765670602)) (node (node (lf 100615985504407) (lf 4722929499901061333084) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688721) (lf 138550679928886) (lf 62125695688721) (lf 62125695688721)) (lf 4722659250934311682080) (lf 531481937547378726))) (node (node (node (lf 11208351879) (lf 1892559) (lf 11208351879) (lf 11208351879)) (node (lf 10671579283) (lf 8658067521) (lf 10671579283) (lf 10671579283)) (node (lf 101167352037526) (lf 1753174) (lf 101167352037526) (lf 101167352037526)) (lf 1712209)) (node (node (lf 1171471) (lf 68727597867123) (lf 1171471) (lf 1171471)) (node (lf 35736342749213) (lf 1245208) (lf 35736342749213) (lf 35736342749213)) (node (lf 4501284810151336230938) (lf 138553901154406) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 118761685926086)) (node (node (lf 12013723795) (lf 4722911483303528562744) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022219) (lf 136350046027806) (lf 129205167022219) (lf 129205167022219)) (lf 4362592311) (lf 1810525)) (node (node (lf 100615985488019) (lf 2072796) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (lf 12953518256) (lf 15503769766))) (node (node (node (lf 84122371432583) (lf 1974385) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550627467) (lf 3350935) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023607) (lf 133055269191766) (lf 66524816023607) (lf 66524816023607)) (lf 16174948497)) (node (node (lf 96217938927759) (lf 68727597867061) (lf 96217938927759) (lf 96217938927759)) (node (lf 35736342700049) (lf 102265050841116) (lf 35736342700049) (lf 35736342700049)) (node (lf 102816283967642) (lf 136355548954736) (lf 102816283967642) (lf 102816283967642)) (lf 1777753)) (node (node (lf 14161436819) (lf 2039992) (lf 14161436819) (lf 14161436819)) (node (lf 279249018239107086) (lf 113261375242286) (lf 279249018239107086) (lf 279249018239107086)) (lf 4228341807) (lf 6376054863)) (node (node (lf 118208171532423) (lf 1056891) (lf 118208171532423) (lf 118208171532423)) (node (lf 133602945163411) (lf 136351925076026) (lf 133602945163411) (lf 133602945163411)) (lf 127008023109831) (lf 549498535348551754))) (node (node (node (lf 13624254603) (lf 576522881690370096) (lf 13624254603) (lf 13624254603)) (node (lf 990895282651873428) (lf 95667175669776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 136902151184567) (lf 1917034) (lf 136902151184567) (lf 136902151184567)) (lf 14430134419)) (node (node (lf 113810124955783) (lf 8121147447) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617059360903) (lf 95668115193886) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 16711884953)) (node (node (lf 47832447000599) (lf 8389615675) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (lf 4228243487) (lf 1802456)) (node (node (lf 972861642219094152) (lf 1007711) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 133053390676114) (lf 1572928) (lf 133053390676114) (lf 133053390676114)) (lf 13893197963) (lf 68727060930605)))) (node (node (node (node (lf 9799024774) (lf 1925351) (lf 9799024774) (lf 9799024774)) (node (lf 10537361547) (lf 576527830432333886) (lf 10537361547) (lf 10537361547)) (node (lf 100617327796375) (lf 131955220676686) (lf 100617327796375) (lf 100617327796375)) (lf 1695823)) (node (node (lf 13624369291) (lf 1990866) (lf 13624369291) (lf 13624369291)) (node (lf 10671571086) (lf 131951059927056) (lf 10671571086) (lf 10671571086)) (node (lf 136352328261784) (lf 131956831289446) (lf 136352328261784) (lf 136352328261784)) (lf 4353854988144777773078)) (node (node (lf 10403094675) (lf 7986798647) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 1294366) (lf 58827831894059) (lf 58827831894059)) (lf 138551150198940) (lf 14765670554)) (node (node (lf 118208171548823) (lf 4722929499901061333052) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446929) (lf 105565599039546) (lf 62126769446929) (lf 62126769446929)) (lf 106115490054320) (lf 531481937547149350))) (node (node (node (lf 13355835527) (lf 1892527) (lf 13355835527) (lf 13355835527)) (node (lf 102815008776331) (lf 8658034801) (lf 102815008776331) (lf 102815008776331)) (node (lf 100617260679318) (lf 126458199326806) (lf 100617260679318) (lf 100617260679318)) (lf 62127843434513)) (node (node (lf 25840603766799) (lf 68727329415253) (lf 25840603766799) (lf 25840603766799)) (node (lf 35736342749209) (lf 133051108442136) (lf 35736342749209) (lf 35736342749209)) (node (lf 4501284810151336165402) (lf 133056611369066) (lf 4501284810151336165402) (lf 4501284810151336165402)) (lf 118761685926038)) (node (node (lf 14161207443) (lf 4722911483303528431672) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (lf 4362592303) (lf 2072797)) (node (node (lf 118208171532435) (lf 2072764) (lf 118208171532435) (lf 118208171532435)) (node (lf 63225878470707) (lf 128655343566906) (lf 63225878470707) (lf 63225878470707)) (lf 178126521466952) (lf 66528037642343))) (node (node (node (lf 9664798854) (lf 576522881959002192) (lf 9664798854) (lf 9664798854)) (node (lf 6862900449933387776138) (lf 3326245) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279136281) (lf 136353804124246) (lf 66524279136281) (lf 66524279136281)) (lf 131955422773392)) (node (node (lf 96217938911371) (lf 8121147507) (lf 96217938911371) (lf 96217938911371)) (node (lf 160532187676712) (lf 113260167282716) (lf 160532187676712) (lf 160532187676712)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (lf 66526426767385)) (node (node (lf 10201768082) (lf 16711876792) (lf 10201768082) (lf 10201768082)) (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (lf 4228341791) (lf 6376054815)) (node (node (lf 118209782210711) (lf 1056887) (lf 118209782210711) (lf 118209782210711)) (node (lf 102266796662930) (lf 138550948364346) (lf 102266796662930) (lf 102266796662930)) (lf 118211393151111) (lf 549498535348551722))) (node (node (node (lf 10403045515) (lf 16174940336) (lf 10403045515) (lf 10403045515)) (node (lf 990895282651873420) (lf 105562780467216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 136901614297241) (lf 1966192) (lf 136901614297241) (lf 136901614297241)) (lf 133605092909203)) (node (node (lf 113811198828687) (lf 7986896999) (lf 113811198828687) (lf 113811198828687)) (node (lf 127005875364007) (lf 102265185058846) (lf 127005875364007) (lf 127005875364007)) (lf 68723839311901) (lf 136354006220952)) (node (node (lf 47832447049751) (lf 8255332459) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688745) (lf 113261912113206) (lf 62125695688745) (lf 62125695688745)) (lf 1581121) (lf 1802448)) (node (node (lf 972878684850667656) (lf 1007679) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 15772246155) (lf 1974507)))))
set_option maxRecDepth 65536 in
private def p1779120 : Prog := (q (q (q (q (q (q (q (q (w 0x39607280e705a5 0x39414e80e3053d 0x7bc11c824a81cb 0xcfe11c8286853b) (w 0xd0608480b903c9 0xb4a1a1c0bb01a1 0x8ec187434582aa 0x91418b430f8472)) (q (w 0xb42187c30f0656 0x2aa1a3c14f0296 0x4ec0b0434980ee 0xd2e0f7825082c3) (w 0x2a21a6c13b02c5 0x19c03e434f80ce 0xdc003407d8376 0x5921a9c2cf06a3))) (q (q (w 0x6f412b43558296 0xa62090c12104af 0x5be14b816f052a 0xa5617c821105a5) (w 0xa5e16181d70601 0xa5c0ec81d50589 0x2340488006852f 0xb160e7826c8533)) (q (w 0xc060a581570581 0x29a1abc039014d 0x1840524359806e 0x2aa1aec08b06b7) (w 0x6740d7435f8126 0xe401b82d4835f 0xd8e01b80aa86c3 0xd96047808b000d)))) (q (q (q (w 0xc321b3c08d0149 0xb420ebc2c703ae 0xafa1b4c2bd02ae 0xafe1b4815d02aa) (w 0xaee09d81390575 0xaf21b4c259050d 0xb4a15ec2c1029e 0xaf615e815102ba)) (q (w 0x11e023809900b1 0x1a02cc1f904c9 0x4ba04cc07500de 0x24c053412f827a) (w 0xa1407080d2827b 0xb060fc826a81a7 0xd32112c22d0449 0xac2169c28504f2))) (q (q (w 0x2a2089c113022a 0x4e40b1434d807a 0x4021b5c28504f2 0xf4003436d80ba) (w 0xb6c07082a686df 0x66c0e540e581ca 0x86e0fc821a854f 0x4ba16dc1ef0499)) (q (w 0x4be063828504fa 0x6b21b8c0bb03c9 0x7bc10c41898312 0x4be09782d8835b) (w 0x866192831d05d6 0x24c10882090572 0x7440e781cb0102 0x30c0874373838a))))) (q (q (q (q (w 0x1b4052805106eb 0xa040f7837086ef 0x51c092816886e3 0x8407d8135024b) (w 0x73c12980a7000e 0x19c0d581dd03a2 0x67414c80a500ee 0xc405341478336)) (q (w 0x29c011809882d3 0x51c14c81cb014a 0x51e07e810e8133 0x6ec0dc826d024a) (w 0x24c042819b0382 0x3c0d981b1014a 0xc03a80a9001a 0x12c05440998132))) (q (q (w 0x7541814125814e 0x72c0c5819d861a 0x23405280a7009e 0x3cc09a418b8132) (w 0x2de0b780b68357 0xdba0b7c0990339 0x62c0b7836f8072 0x70c0e0837282df)) (q (w 0xae413682188317 0x20410882090316 0x5bc05380850126 0xc140ea831082df) (w 0xa8c0ea82a08317 0xb540ea82d68383 0xc4c0ea83068387 0x2640b7819c8433)))) (q (q (q (w 0x70407081c28133 0x5be17e80e50406 0x80c15080e105a9 0x13c03d40e581ca) (w 0x9c203dc1cb054e 0x8dc14342a3839e 0x7140138180854f 0xa440b142d7838e)) (q (w 0x5d60ba81b282c7 0x6a2079c0f30451 0x3340d5429180b6 0xc1e0b981a8860b) (w 0x2aa188c25d050d 0x4440b640398072 0x42c00880c28627 0xa3c12540118212))) (q (q (w 0x72a125c1ef0472 0x24c1a34373812a 0x7c05442bd857a 0x57c15e4379814a) (w 0x3960af80e4857b 0x4020b0c14b02c1 0xa341b4410182b6 0x586146816086d3)) (q (w 0xdd21bdc14104dd 0xd521bec003009e 0x17c080437f8276 0x4060bc81b280bf) (w 0x1a111c1e30445 0x2a21c0c07300da 0x98414343838066 0xe1e0fc8266870b)))))) (q (q (q (q (q (w 0x2da1c4c0730151 0xdf20fdc1fd03f6 0x5c40d941fd80aa 0xdf600781b282e3) (w 0x7d2080c0790201 0x1620c1c1850306 0x24c0524059845a 0x7d6028810a830b)) (q (w 0x1402981810391 0x942002c2d70346 0x3040a342518222 0x73c0ee42d780e6) (w 0xe36078810e8717 0x5d20d0c1a10455 0x292025c0530096 0x8cc0fd405380da))) (q (q (w 0x3240994175846a 0x7ee08c82e28193 0x872119c25b0581 0x2c003423581ce) (w 0x31c06942c1809a 0xe3e026800681a7 0xd9a0f4c1e303d1 0xf41c4436780de)) (q (w 0xa1413c8164807b 0xe4603780a48713 0x51a1c9c091014d 0x95419143958186) (w 0xe6605d81e6872f 0x3e0d9800f02f5 0x5ee1ca800d028d 0xd521b9c1a306e5)))) (q (q (q (w 0x1cc1c7435584f2 0xdaa1cac10d0212 0xa04111436b8166 0x63c11a422384fa) (w 0x17408142358526 0xc340ac82470176 0xb64170831b055a 0x8a407681bd0416)) (q (w 0x40e10382270336 0x94a123c19b044d 0xd7416341038206 0x18c1a8429385d6) (w 0xb1c04980a5014e 0x54c16c829305d6 0x46c170815902b6 0xd4601d80a88527))) (q (q (w 0x2341ad435d80c6 0x54e0a982e086b7 0xe6e16c815905c1 0xe76141827b05b5) (w 0x546163815105f9 0xec003439f8526 0xa4e14982fc8743 0xb9a1d1c0370741)) (q (w 0x14402942e7868a 0x5cc17d4345821e 0xfc0c043a585fe 0x2941cf43a78396) (w 0xe76116839c8753 0x18c0308353014d 0x53c1cf83a900ca 0xe7a030c293029a))))) (q (q (q (q (w 0xe7c030829906ba 0x3e080800e86a7 0x18414983530579 0x40604582ea80c3) (w 0x292149c34705cd 0x49a15ec0770532 0x66c007412780c2 0xc0a3834d0152)) (q (w 0x2a2007c077057a 0xaf403b800f001a 0xb9e0a982ea801f 0x22c1c8400f801e) (w 0x6060c081ca868f 0xb621a9c3a10151 0x1a1aec2fd029e 0xd22019c0310066))) (q (q (w 0x56416c43918126 0x93e0da824e873f 0x4ca1d0c0750309 0x4ce04780a70042) (w 0x3ea1d0c3a1001d 0x8c030813500f6 0x29403b80a70042 0xd1c1d08007011e)) (q (w 0xb04098400f801e 0x872030c133014e 0xec09e407b84f6 0x56c16341338736) (w 0x4ce099815b85c2 0x602160c08f014d 0x4d406580a5009e 0x13e045803f006e)))) (q (q (q (w 0x22c027838f0149 0x56c1cd8037000e 0x22c053404f8266 0x56c16080068117) (w 0x13c045804f0266 0x534170404f82b6 0x9ec133408b85fa 0x25a065c1f904fe)) (q (w 0x41406d4027804e 0x3a40cb409782da 0x1c012809701d6 0x29c03680730422) (w 0x25e0da81e10152 0xfc01a8205032d 0x54c0da81e1012e 0x14a01ac157058e))) (q (q (w 0x1b41a2403f811a 0x52c01a82fc812f 0x3ae10882c2806b 0x434084804d01f9) (w 0x55401a82d8809b 0x4261b28348806b 0xa2015c01d0055 0xa341bf4029803a)) (q (w 0x56e145821a8267 0x1620c0c28b0465 0xc16b405984be 0x8ce14482a68437) (w 0x692134c28d04d1 0xa3c02c427f83aa 0x8ce12c823280b3 0xdf20f4c23f03d1))))))) (q (q (q (q (q (q (w 0x4fc13442c18016 0xb7a16bc2f70587 0x81416c42df8422 0x2aa1a3c155068b) (w 0xc0614349874e 0x5cc13f436581fa 0xc2c0b9832c84ff 0xdfe005810c86fb)) (q (w 0xe3e0a9811d02d9 0x36405e82990155 0x15402883488533 0x2a4028c3a3006e) (w 0x82c1808153021e 0xa641c781290526 0x4a4149830102a6 0xc1c17d4299871e))) (q (q (w 0xbfc14c805b00ee 0xc041498295041e 0x4a41428283071e 0x54c0a5803502aa) (w 0x2f4093839480b7 0x54c048808d000e 0x23609482930602 0xd414282830521)) (q (w 0xa4c10782ff02e6 0x52c0aa82950252 0x364028810e824f 0x54c04681270156) (w 0x4a4149820b0602 0x36404680aa80a3 0xbec0078077021a 0xa4c180815300a2)))) (q (q (q (w 0x14602d814b0252 0xd4141827b0695 0x29c01280da811b 0xe040a94025806e) (w 0x54c04b802506a6 0x7bc128816c804b 0x9416582cd0592 0x55c141827b041e)) (q (w 0x14402d8347006a 0x16c04682cc804b 0x2fc16483470596 0xc4c0ab8153004a) (w 0x7bc19e403580a2 0x7d4029405b865a 0x5b4028408d80da 0x41406c80a880a3))) (q (q (w 0xd40a9802500a2 0xd603280a4804b 0x960aa802505b1 0x1ea028c15505b1) (w 0x1a03dc02501ba 0x1a05fc395017a 0x36e054812500e6 0x36c1d180d7012d)) (q (w 0x35e028802502a6 0x63c14f80190089 0x6c032821105f2 0x40c680a70152) (w 0x1440a9814b006e 0xc0c0c782a48033 0x35c00c80e90422 0x3aa00cc02500a2))))) (q (q (q (q (w 0xc04074829b031e 0x14401281570032 0x474191401980f6 0x6c0a582fc8037) (w 0xc6a00dc39702a6 0x640f78051041e 0x3c08540198036 0x81400c831e8037)) (q (w 0x57416c401980a2 0xb1a012c205058e 0x63c0ad404582ba 0xc84116832480a3) (w 0x3cc08e807b8646 0xc8c16d831a81af 0x47406b820f063e 0x94141827b0222))) (q (q (w 0x4fc0c040d785b2 0x3ae0cd82c081b7 0x36003800d06fd 0xbba065c22d0195) (w 0x4b2082c26104be 0x10c00b410b8032 0x6402782e8802f 0x18603080a48087)) (q (w 0x6414340838106 0x492093c261024b 0x64095412984c6 0x37c0ba40ef81de) (w 0x4ae0c6815a81bf 0xb4a096c2370629 0x3d40d041198232 0x8ec12083388297)))) (q (q (q (w 0x96c12c832e82a7 0x3b4124805e82ab 0x44c0fd82aa80bf 0x2ec0b981e88227) (w 0x56e0b9839882af 0xc2a085c0ed0215 0x4b418b41338266 0x454191412d82a6)) (q (w 0x98c197415385c2 0xcca082c10505e6 0x494175417584be 0x63e12e82ee8303) (w 0x686131825b05ed 0xbac0f4c25d0649 0x98412e833a83eb 0xbdc12c82f283f7))) (q (q (w 0x8ec18641fb83f6 0x8ce11983208477 0x946192832301e6 0xcea0c7c1a1031d) (w 0xcca0aac15502ea 0x6ca0bac1a1031e 0x8cc191418f83d6 0x8e419441a1864a)) (q (w 0x8fc19c41b3846e 0xa1c0d9c1b30656 0xc84153832283d7 0x8fe12e833e8467) (w 0x132009c0130185 0xbd2008c01106ca 0x96419240c3824a 0x4e00981b084bb)))))) (q (q (q (q (q (w 0xe4a12fc2390635 0x3041ca40318062 0x1cc1c14261800e 0xcc03b80a884c7) (w 0x10402580068067 0xc1bb4041803e 0x7c07580068097 0x3ae03b80a50152)) (q (w 0x98c018803f000d 0x29402080a88507 0x5ec054404180ee 0xa4603b804b02f7) (w 0x6a004c009002d 0xa3c0d6401780ee 0x35e02280d68037 0x56a0d6c11d04a9))) (q (q (w 0x8c1b9415b848a 0xa4e03b8184851f 0x14c005828f000d 0x14e04980a7014a) (w 0x49e17581270641 0x3211dc23b0645 0x294054801f011a 0x3d4013400d80ee)) (q (w 0x7e11581c7038a 0x60200dc1f90035 0x9e02981fb025a 0x6b401380450341) (w 0x14e0a08126804f 0x9c02982a3004d 0x602013c1ad025a 0x8ec01380f303ea)))) (q (q (q (w 0x3c40034027858a 0xbc400d82ec80a7 0xc7a046c2ef05ee 0xc7403d8325070e) (w 0xb62054c155026e 0xb62054c0a90416 0x6c18e4127804e 0xc7c06e831b0416)) (q (w 0x49c191820f0037 0x2a40b54127864a 0x9c1a28027024e 0x49e10581748153) (w 0x2a4079801905d5 0xb640938286825b 0x4b4054802701e6 0x9c16c820f061e))) (q (q (w 0x49e00780448153 0x2a2030c09300c1 0x114128412d8526 0x4220c0c2d9025a) (w 0x43405f80bd006e 0x1dc00b800f01e2 0xc9400d8322802f 0x4b406b818102da)) (q (w 0x3cc0d98155050e 0x23200dc1810416 0x5d40f540378032 0xde00d80dd006e) (w 0xaa402882110611 0xdc19e83350662 0x6c00880dd01d2 0xbc406582ee8023))))) (q (q (q (q (w 0x79a01bc01905e6 0x2e4083805502e2 0xa1a028c04d01fa 0x6cc0ba8137006e) (w 0x78c0288340806f 0xcdc199832d00b6 0x2da028c1b30676 0x2e40f281f303e2)) (q (w 0x8bc0c180c5009a 0x99c13581f70462 0xbd419881f903c6 0xdc19c83350656) (w 0x5d40b3813700a2 0x44054801b0366 0x3e00782be8023 0xbcc178839d05d9))) (q (q (w 0x5d4143801905ee 0x6cc00881110036 0x6c0ba81b30186 0xde00682be8023) (w 0x4605482470021 0x85a026c2470151 0x7bc126821d01be 0x6d40db81e1031a)) (q (w 0x14615682390696 0xbc202dc25f0621 0xbaa046c327047e 0xc6a01bc03700b6) (w 0x46c08882d900a2 0xdc007808d0416 0x6c008820b0152 0xc82007c323064a)))) (q (q (q (w 0x5540068045054e 0xb64054800f040e 0x6e09381a08023 0x46054801105b2) (w 0x4201bc2370249 0x3c10780a9048e 0x3040bc81ec801f 0x10610d80408023)) (q (w 0x32007c00f0645 0x940d0400d8036 0x3c0548345001a 0x3e11c8128801b) (w 0xdec006c04d0019 0x96137800c8037 0xafc17583850641 0xb6401381b30522))) (q (q (w 0x73c00f40458036 0x1360a1801f8336 0xc6a025c04b01d5 0xc8c18e82eb001e) (w 0x134012400f8036 0xb6401380450096 0x3a00dc01b001a 0xc82007c01b0416)) (q (w 0xcc0808323006e 0x9c03b8041014a 0x3c103810505b2 0x74c0a182708037) (w 0x6c15f8232804b 0x3c103837b020a 0x63c04b401b801a 0xce03b80eb033e)))))))) (q (q (q (q (q (q (q (w 0x6c0198025003d 0x3c1bd82d9004e 0x36007820f001a 0x4c2007c071035d) (w 0xbe200dc0c900a6 0xa8c15d401f874a 0x75a012c355026e 0xc0bd4027807a)) (q (w 0x39405980248067 0x75415b82e90542 0x21404c82fd061a 0xd44013829704c6) (w 0x96013829700e6 0x96012809303ad 0x94013c1b904a5 0x9403980a4804b))) (q (q (w 0xd52012c02703ae 0xbf4131820b02de 0xf61a88212806f 0xf4102816f0711) (w 0xba409c80b3006e 0xbf418681d5056e 0x98c0e080730132 0xadc1b582e8806f)) (q (w 0x44417e830d03aa 0x4042803704c2 0x26413181c10006 0x1cc0c28073014a) (w 0x60eb8073069a 0x1ec1254037848e 0x6d4191831b063e 0xb1c0ec8302807b)))) (q (q (q (w 0xdc012803c8083 0x1e40bb81b1058a 0xd32022c0410002 0x51a025c00100f2) (w 0xc05e803b0722 0x114025821300f2 0x102001c0370002 0xca022c0030406)) (q (w 0x814022803700f2 0x1140c280010006 0x4008800100f2 0xe10480408003) (w 0x7bc11a40118002 0xc6c18f82a50606 0xbf402580250646 0x7fc00882630132))) (q (q (w 0x600082070002 0x4613e82d70569 0x96003809106ad 0xce00081d700da) (w 0x1a01bc0910071 0x75c01b80398002 0x84a019c14b0066 0xa5c1c0809106b2)) (q (w 0xcc10940378066 0x1c0488362808b 0xcc14b8037008a 0x824019c0010296) (w 0x11615d8268806f 0x2d40ea813305d1 0x73c156830d01ce 0x5a40e483050382))))) (q (q (q (q (w 0x1941c0817f0122 0x12e14b809905fa 0x407a820b06e9 0x1341bc8006809b) (w 0xdc14b82190096 0x42019c0010066 0x91c0194011808a 0xde0d181ca8067)) (q (w 0xf2022c1890389 0xcc01c800f0372 0x4ba007c2c503ae 0xc9417582b90422) (w 0x21c0e48081063a 0x5f416281c9012a 0x164191400f801e 0xc7c190831d064a))) (q (q (w 0x9c0e680330073 0x3e0eb800f058a 0x9f413c807b04c9 0x10201ec32503f2) (w 0x9f4008400f801e 0xe001800e8023 0x3e13c807b0539 0xa025c03f0005)) (q (w 0x402580070726 0x1340118036809b 0x402580070122 0x415e80030066) (w 0x36c17e40038006 0x80c00140338132 0x75406982e88097 0x8401b81ab061a)))) (q (q (q (w 0x29c0e0802d0046 0xfc003809102d2 0x70c0ff818b0002 0x26417e8003040a) (w 0x102001c04b052e 0xc00082bd0096 0x860ce8003841a 0x415e80030081)) (q (w 0x9e412740018042 0x3c18f40038502 0x6e4191820d0636 0x644022800f836a) (w 0xc6a010c04103be 0xc8403d831d0446 0x10410680210332 0x8240c8800f04a6))) (q (q (w 0x75c136804103be 0xc8a007c1d7048e 0x73401c40218372 0x8240dc800f039e) (w 0x91c0f080410406 0x82401e831c8047 0x73c0e6831f04a6 0x3c020819103b6)) (q (w 0x3e0eb82470046 0xe0a011c0b102c5 0x8a01bc00f00ea 0x41704023827e) (w 0xc9401182b88073 0x7440e78023850a 0x10604c82fc807b 0xab408b800f007a)))))) (q (q (q (q (q (w 0x3a010c0210376 0x8401c403d8132 0x1a010c1e103be 0x840ce403986ce) (w 0x12e01e82fc808b 0xd6c01280630699 0x11400781e1037e 0x18400740218042)) (q (w 0x1160918254804b 0x6f400780010132 0xb0a010c02103c2 0x2403e404d84fa) (w 0x26010800f069e 0x82028c1bb03b9 0xae2029c0e70256 0x1360e681d1009a))) (q (q (w 0x46409b802505d5 0x14415680b502c6 0x65403d82a5009a 0xc8c18f8153048e) (w 0xc940108001050a 0xdc01c40258096 0x8540cb800f0062 0x961628021004a)) (q (w 0x78c1b8821105b1 0x91c190820d0636 0xc8c170831d063e 0x8400080250322) (w 0xae2012c19d004e 0x3c18e83250066 0xc7c0e881cf039a 0xc601080250322)))) (q (q (q (w 0x840128191063d 0xf402982fc8067 0x940c9831d054a 0x9b419280330042) (w 0x91c0ce40218062 0xc9403d8010804b 0x1040e881cd004a 0x9c0ce4011801e)) (q (w 0x12402b40118022 0x21404e81c70063 0x44c19181450046 0x44007800102be) (w 0x772011c00f0082 0xac411681130006 0xacc15780410002 0x4400780250046))) (q (q (w 0x6740dc81dc8007 0x1a001c0030022 0x407d8135019a 0x1bc0ce40018042) (w 0x294053800b0002 0xc012800f0126 0x410480208003 0x22001c0510003)) (q (w 0x3c03380a5008e 0x8240ce80010006 0xa1c000c2c50042 0x2600081248007) (w 0x692005c25f0645 0x40d4400f8002 0x8600081a68023 0x32011c00106d1))))) (q (q (q (q (w 0x9dc01040018002 0xc6414682fa801b 0xab41b682e0804b 0x44413d8277061a) (w 0xce0dc80ed037a 0x7a007c277001d 0x94007837d051a 0x7e0198254801f)) (q (w 0x80c00f81ad001d 0x89c0cc82290402 0x3e13681b9036a 0x7e192828d05f9) (w 0x4613b805d0021 0x3e190800f04a5 0x664170805d0019 0x89c18682ad023a))) (q (q (w 0x6d40dc81bd04aa 0x3c0e7801f04a6 0x44170400d8642 0xab418181ad02e6) (w 0x6d40dc831b061a 0x94c09082010406 0xc7c1458324801f 0x960e881488023)) (q (w 0x77c0ed826d003d 0x7a019c01f039e 0xa00fc0330716 0x4540b14033848a) (w 0x6402782dc806f 0xf60a782fc8073 0x95a020c1930605 0x3fc0214047823e)))) (q (q (q (w 0xb42021c39f0422 0x12e16380190126 0xb3c036836f014d 0xb1c16a804b014a) (w 0x6b4000404b8086 0xe201ec03d04f6 0x12c01e80398086 0xf402182de807b)) (q (w 0x12e108803c8087 0xec06c838d000d 0xb1c00c82e906be 0x1360258043007a) (w 0xb1c026836106bd 0x12c174803d019e 0x23c1ac404d8032 0x1b4003801905d2))) (q (q (w 0xf4021804d00e6 0x201ec04b058e 0x2840a8803904f6 0x54401c81ad007a) (w 0xc9201cc03d0142 0x10e191803d8512 0x24c01d80730155 0xc9412d831c8077)) (q (w 0x3e007801e8097 0x892026c1590685 0x57406a4051846e 0x57c00f816480a7) (w 0x14612c805080af 0xc8c00081cf0079 0x9b40218000807b 0x272000c1ad007a))))))) (q (q (q (q (q (q (w 0x73c0f4403d828a 0x9b40fa405985d6 0x7bc0ad405980b2 0x1760e982b880b7) (w 0xae2027c001009d 0x18616382fd015a 0xc32031c1b903c1 0x90c1908249048e)) (q (w 0x19e123832080cb 0x4f2017c02f00a5 0x3cc190402d805a 0xc7406382ea80a7) (w 0x42036c01f06f6 0x1b60368043001e 0x417081570635 0x13418d406f803e))) (q (q (w 0x1b400082e10402 0xb8a026c01f01ba 0x42038c2e50512 0x7a026c26f009a) (w 0x136026807382d6 0x3dc07c8055044d 0x400880558282 0x15203ac04d003e)) (q (w 0x3c03a40558002 0x403840758086 0x15403a4071803e 0x3ba026c04d003e) (w 0x8a4190405584ea 0x1b4038805500eb 0x1541704071809a 0x1b40008071001a)))) (q (q (q (w 0x1c6175801f026e 0x352017c02f058d 0xa9405d802f005a 0x1c4000827b05c2) (w 0xcaa016c01f00da 0x3c100832d0512 0x18c186400f805a 0x80c100830300de)) (q (w 0x654021831d001a 0xc6a006c073001e 0x2ec170400f8402 0x34400f8001001e) (w 0x1b400680dd04f6 0x4dc02a400d858a 0xb84114832104de 0x7c000837b05d6))) (q (q (w 0x34008804d00da 0x3e1628010801b 0x3a006c00d03fe 0x3600682d9040a) (w 0x3401940038006 0x4611081a2801f 0x12004c00d0011 0x40c19040058442)) (q (w 0x7e0a682fc801b 0xae2016c05d04e5 0xae2017c2ad0162 0xce17e82a50166) (w 0xb8400f804f05cd 0x14012801a803f 0x61c16280930076 0x82c00b80530072))))) (q (q (q (q (w 0x22c1ae801905d6 0x5e001800582a2 0x4ec09c802d0649 0x6541524019826e) (w 0xc7c06e80e1043e 0x9c186401b81c6 0x2e18d800b048a 0x96088825502a5)) (q (w 0xb602281bd04a5 0xb4191823d002d 0x8dc00b403985c2 0xb1412e80270646) (w 0x164001403b80ce 0xec1868249000a 0x1401b82fc8087 0x97402f8074806f))) (q (q (w 0xae404182c70006 0xc9401b8137027e 0xb41918043058a 0xbf407f8249004a) (w 0x9601d830d000a 0x904002802305f9 0x14c1628325061a 0x8e01d802505c2)) (q (w 0xbac00c800500ad 0xc6a012c02305fa 0x6c16c820f001e 0x8c16281f5004a) (w 0x1417e803b061a 0x5c107800a800b 0x1ac009810e801f 0x14400880ed0376)))) (q (q (q (w 0x4e0cc805303fa 0x8403a80a30215 0x6d40dd830d0022 0x1c00a806900fe) (w 0x640b080490222 0xab400982eb007a 0xb141928005015e 0xbf400782d90036)) (q (w 0x71c0cc800b0072 0x460e480290056 0x1e01f8263000d 0xe41918011058e) (w 0x102008c1c90052 0x77c18681b504fe 0xa4008802704a6 0x6640e4800b0636))) (q (q (w 0xc404d4011838e 0x51404f4015805e 0xd419180610026 0x1417e8015008e) (w 0x42009c2c5064a 0x71c0e48013003a 0xbaa008c039001e 0xca004c0890012)) (q (w 0x140048061000e 0x21c03040078072 0x1400880070122 0xa0c01940078016) (w 0x1a002c00500c2 0x1e01c800503a2 0x81c0ef812b0639 0x6c1628325063e)))))) (q (q (q (w 0x140e882fd05b2 0x3c00382010072 0x1e02d831a800b 0xc7c1048303040e) (w 0x82c19182d903fe 0xc7418682e1005a 0x7d412d806700a6 0xb14192800504ba)) (q (w 0x403282e0800b 0x8240254009800a 0x7c001400f858a 0x3e002800f0002) (w 0x2e007820d0015 0x81c1918007063d 0xc74006830d03fe 0xc9412e825b00ce))) (q (w 0x2c18182e1058a 0xc002800105b2 0x1e0028001003e 0x1c162820b0095) (w 0x7c00480030012 0x50002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779120 : (runProg 5 (evenMask 217) (s1779120,get4 s1779120 0) p1779120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h80 h95 h97 h109 h111 h112 h114 h123 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1779120 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u119 Z2837 119) 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,(R u63 Z3242 63),Z618,Z618⟩,⟨(R Z1364 u155 155),Z4103,(R Z1364 u155 155),(R Z1364 u155 155)⟩,(R (R Z1901 u97 97) u102 102)⟩,⟨⟨(R u65 Z232 65),Z2912,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z724,Z3906,Z724,Z724⟩,⟨Z1439,(R u114 Z4148 114),Z1439,Z1439⟩,(R u109 Z2109 109)⟩,⟨⟨Z349,(R u63 Z3030 63),Z349,Z349⟩,⟨Z963,Z3966,Z963,Z963⟩,Z1530,(R u109 Z2309 109)⟩,⟨⟨Z539,(R u63 Z3137 63),Z539,Z539⟩,⟨Z1190,(R u114 Z4043 114),Z1190,Z1190⟩,(R Z1628 u160 160),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u119 Z2846 119) 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u109 Z654 109),(R u63 Z3265 63),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R (R Z1389 u95 95) u123 123),Z4112,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z1985⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z3916,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1447,Z4155,Z1447,Z1447⟩,(R Z2195 u171 171)⟩,⟨⟨(R u65 Z441 65),(R u63 Z3037 63),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1063,Z3975,Z1063,Z1063⟩,(R (R Z1552 u86 86) u90 90),(R (R (R u109 Z2326 109) u111 111) u125 125)⟩,⟨⟨Z546,(R Z3200 u190 190),Z546,Z546⟩,⟨Z1216,Z4053,Z1216,Z1216⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2620 u55 55) u179 179)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u119 Z2852 119) 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u109 Z659 109),(R u63 Z3271 63),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1394,Z4119,Z1394,Z1394⟩,(R u112 Z2045 112)⟩,⟨⟨Z328,Z2972,Z328,Z328⟩,⟨Z789,Z3938,Z789,Z789⟩,⟨(R (R Z1496 u95 95) u125 125),Z4160,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z3096 u188 188),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1151 u55 55) u151 151),Z4018,(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,(R u63 Z1563 63),(R u112 (R u109 Z2359 109) 112)⟩,⟨⟨Z554,(R (R (R Z3226 u122 122) u125 125) u128 128),Z554,Z554⟩,⟨Z1273,Z4061,Z1273,Z1273⟩,Z1746,Z2653⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R Z2881 u55 55) u184 184),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z704,Z3641,Z704,Z704⟩,⟨Z1413,Z4123,Z1413,Z1413⟩,Z2064⟩,⟨⟨Z341,(R u63 Z3023 63),Z341,Z341⟩,⟨Z917,(R u114 Z3954 114),Z917,Z917⟩,⟨Z1503,Z4165,Z1503,Z1503⟩,(R u112 Z2255 112)⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R u63 Z3125 63),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u119 Z1174 119),(R u114 Z4027 114),(R u119 Z1174 119),(R u119 Z1174 119)⟩,(R u63 Z1571 63),(R u63 Z2402 63)⟩,⟨⟨Z558,(R u63 Z3235 63),Z558,Z558⟩,⟨(R (R Z1283 u81 81) u90 90),Z4067,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z1792,Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u119 Z2840 119) 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z647,(R u63 Z3243 63),Z647,Z647⟩,⟨(R Z1367 u155 155),(R u114 Z4107 114),(R Z1367 u155 155),(R Z1367 u155 155)⟩,(R u34 Z1910 34)⟩,⟨⟨(R u65 Z233 65),(R Z2933 u185 185),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z725,Z3907,Z725,Z725⟩,⟨(R (R Z1441 u84 84) u90 90),(R u114 Z4150 114),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R Z2114 u97 97) u106 106)⟩,⟨⟨Z386,(R u63 Z3031 63),Z386,Z386⟩,⟨(R (R Z966 u81 81) u84 84),Z3969,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z1542,(R u109 Z2311 109)⟩,⟨⟨Z543,(R u63 Z3139 63),Z543,Z543⟩,⟨Z1191,Z4048,Z1191,Z1191⟩,(R Z1629 u160 160),Z2499⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R u119 Z2847 119) 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z656,(R u63 Z3266 63),Z656,Z656⟩,⟨(R (R Z1390 u95 95) u123 123),Z4113,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u119 Z2000 119)⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z2964 u113 113) u123 123) u125 125),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R (R Z776 u95 95) u111 111),Z3923,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1469 u157 157),Z4156,(R Z1469 u157 157),(R Z1469 u157 157)⟩,Z2200⟩,⟨⟨(R u65 Z443 65),(R Z3092 u188 188),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1064,Z3977,Z1064,Z1064⟩,(R u63 Z1557 63),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨⟨Z548,(R Z3201 u190 190),Z548,Z548⟩,⟨Z1217,(R u114 Z4058 114),Z1217,Z1217⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u119 Z2639 119)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u119 Z2855 119),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u109 Z660 109),(R u63 Z3273 63),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1400,Z4120,Z1400,Z1400⟩,(R u112 Z2046 112)⟩,⟨⟨Z331,Z2977,Z331,Z331⟩,⟨Z791,Z3939,Z791,Z791⟩,⟨(R (R Z1497 u95 95) u125 125),Z4161,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1153 u55 55) u151 151),Z4019,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,(R u63 Z1566 63),(R u112 Z2371 112)⟩,⟨⟨Z555,(R (R (R Z3229 u118 118) u122 122) u128 128),Z555,Z555⟩,⟨Z1274,Z4062,Z1274,Z1274⟩,Z1763,Z2654⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z2883 u55 55) u184 184),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z719 u80 80),Z3897,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1426,(R u114 Z4142 114),Z1426,Z1426⟩,(R u109 Z2102 109)⟩,⟨⟨Z343,(R u63 Z3024 63),Z343,Z343⟩,⟨Z935,Z3960,Z935,Z935⟩,⟨Z1504,Z4166,Z1504,Z1504⟩,(R u112 Z2256 112)⟩,⟨⟨Z512,(R u63 Z3126 63),Z512,Z512⟩,⟨(R Z1176 u95 95),Z4030,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u63 Z1572 63),(R u112 Z2472 112)⟩,⟨⟨Z562,(R u63 Z3236 63),Z562,Z562⟩,⟨(R (R Z1285 u81 81) u90 90),Z4068,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R Z1795 u97 97) u100 100),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u119 Z2841 119) 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 Z648 109),(R u63 Z3246 63),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1375,Z4109,Z1375,Z1375⟩,(R u34 Z1922 34)⟩,⟨⟨(R u65 Z237 65),(R Z2935 u185 185),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u114 Z3911 114),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u114 Z4152 114),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R Z2191 u171 171)⟩,⟨⟨(R Z401 u80 80),(R u63 Z3035 63),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,(R (R Z1548 u86 86) u90 90),(R (R (R u109 Z2323 109) u111 111) u125 125)⟩,⟨⟨Z544,(R Z3198 u190 190),Z544,Z544⟩,⟨Z1192,Z4049,Z1192,Z1192⟩,(R Z1630 u160 160),(R (R Z2616 u55 55) u179 179)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u119 Z2849 119) 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u109 Z657 109),(R u63 Z3268 63),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u114 Z4117 114),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2011⟩,⟨⟨Z300,Z2966,Z300,Z300⟩,⟨Z780,(R u114 Z3933 114),Z780,Z780⟩,⟨(R Z1470 u157 157),Z4157,(R Z1470 u157 157),(R Z1470 u157 157)⟩,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨(R u65 Z446 65),(R Z3093 u188 188),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1069,Z3979,Z1069,Z1069⟩,(R u63 Z1560 63),Z2329⟩,⟨⟨Z550,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z550,Z550⟩,⟨Z1235,Z4059,Z1235,Z1235⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨Z172,Z2859,Z172,Z172⟩,⟨(R u109 Z664 109),Z3328,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1401,Z4121,Z1401,Z1401⟩,(R u112 Z2057 112)⟩,⟨⟨Z334,Z2978,Z334,Z334⟩,⟨Z794,Z3945,Z794,Z794⟩,⟨(R (R Z1499 u95 95) u125 125),Z4163,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2223⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1155 u55 55) u151 151),Z4022,(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,(R u63 Z1568 63),(R u63 Z2399 63)⟩,⟨⟨Z556,(R u63 Z3232 63),Z556,Z556⟩,⟨Z1277,Z4063,Z1277,Z1277⟩,Z1789,(R (R Z2721 u55 55) u181 181)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z2884 u55 55) u184 184),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z720 u80 80),Z3900,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1427,(R u114 Z4144 114),Z1427,Z1427⟩,(R u109 Z2103 109)⟩,⟨⟨Z344,(R u63 Z3025 63),Z344,Z344⟩,⟨Z960,Z3963,Z960,Z960⟩,⟨Z1510,Z4167,Z1510,Z1510⟩,(R u112 Z2268 112)⟩,⟨⟨Z522,(R u63 Z3128 63),Z522,Z522⟩,⟨Z1182,Z4034,Z1182,Z1182⟩,(R u63 Z1573 63),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R Z613 u80 80),(R u63 Z3239 63),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u114 Z4072 114),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u109 Z1893 109),Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u127 (R u119 Z2843 119) 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u109 Z653 109),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1381,Z4110,Z1381,Z1381⟩,Z1958⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z3914,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1446 u84 84) u90 90),Z4154,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2193 u171 171)⟩,⟨⟨(R u65 Z437 65),(R u63 Z3036 63),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1038,(R u114 Z3974 114),Z1038,Z1038⟩,(R (R Z1551 u86 86) u90 90),(R (R (R u109 Z2325 109) u111 111) u125 125)⟩,⟨⟨Z545,(R Z3199 u190 190),Z545,Z545⟩,⟨Z1202,Z4050,Z1202,Z1202⟩,(R (R Z1654 u95 95) u128 128),(R (R Z2619 u55 55) u179 179)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u119 Z2850 119) 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z658,(R u63 Z3269 63),Z658,Z658⟩,⟨(R (R Z1393 u95 95) u123 123),Z4118,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2021⟩,⟨⟨Z308,Z2971,Z308,Z308⟩,⟨Z783,Z3937,Z783,Z783⟩,⟨(R Z1471 u157 157),Z4159,(R Z1471 u157 157),(R Z1471 u157 157)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z3094 u188 188),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1129,Z4017,Z1129,Z1129⟩,(R u63 Z1562 63),(R u112 (R u109 Z2358 109) 112)⟩,⟨⟨Z551,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),Z551,Z551⟩,⟨Z1248,Z4060,Z1248,Z1248⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z2880 u55 55) u184 184),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z665,Z3496,Z665,Z665⟩,⟨Z1404,Z4122,Z1404,Z1404⟩,(R (R Z2060 u100 100) u102 102)⟩,⟨⟨Z340,(R u63 Z3019 63),Z340,Z340⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3949,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1500,Z4164,Z1500,Z1500⟩,Z2243⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1161,Z4023,Z1161,Z1161⟩,(R u63 Z1569 63),(R u63 Z2401 63)⟩,⟨⟨Z557,(R u63 Z3233 63),Z557,Z557⟩,⟨(R (R Z1282 u81 81) u90 90),Z4064,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z1790,(R (R Z2722 u55 55) u181 181)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z2911 u116 116) u118 118) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z721 u80 80),Z3903,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1430,(R u114 Z4146 114),Z1430,Z1430⟩,Z2106⟩,⟨⟨Z346,(R u63 Z3029 63),Z346,Z346⟩,⟨Z961,Z3965,Z961,Z961⟩,Z1516,(R (R Z2273 u100 100) u106 106)⟩,⟨⟨Z531,(R u63 Z3135 63),Z531,Z531⟩,⟨Z1189,Z4038,Z1189,Z1189⟩,Z1606,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R Z616 u80 80),(R u63 Z3240 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1341,Z4073,Z1341,Z1341⟩,(R u109 Z1898 109),(R u127 (R u119 Z2834 119) 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779120 ok1779120)
