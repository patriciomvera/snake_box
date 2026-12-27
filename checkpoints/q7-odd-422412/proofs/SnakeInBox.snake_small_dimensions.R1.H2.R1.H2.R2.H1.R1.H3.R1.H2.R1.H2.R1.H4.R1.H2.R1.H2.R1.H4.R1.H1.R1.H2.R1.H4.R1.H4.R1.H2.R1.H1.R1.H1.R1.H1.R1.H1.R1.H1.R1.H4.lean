import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1777329 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399648939) (lf 64329148555315) (lf 138550948364346)) (node (lf 3691192343) (lf 6241787981) (lf 3260675) (lf 3691192343)) (node (lf 106113677893777) (lf 66526426865689) (lf 3342667) (lf 106113677893777)) (node (lf 106114751783057) (lf 1013431976714764496) (lf 119856431841296) (lf 106114751783057))) (node (node (lf 84122371432583) (lf 68723839311901) (lf 13724918087124272185396) (lf 133055269191766)) (node (lf 7969822186296669536392) (lf 62128917192721) (lf 3440927) (lf 7969822186296669536392)) (node (lf 100617059360903) (lf 12765570287405265141786) (lf 3514795) (lf 100617059360903)) (node (lf 11289920815357093109778) (lf 66528037642343) (lf 126454038577176) (lf 11289920815357093109778))) (node (node (lf 10470137994) (lf 106115557171377) (lf 16711876792) (lf 136354475212896)) (node (lf 120407060603019) (lf 133605361344659) (lf 3162419) (lf 120407060603019)) (node (lf 58827831894059) (lf 68725987057749) (lf 3482023) (lf 58827831894059)) (node (lf 1396146674501730326) (lf 130857655943338) (lf 133051376877596) (lf 1396146674501730326))) (node (node (lf 5570256915) (lf 15503777927) (lf 1958111) (lf 138554169589866)) (node (lf 2214830105) (lf 119311441748167) (lf 3277117) (lf 2214830105)) (node (lf 3288719399) (lf 15101321435) (lf 3416479) (lf 3288719399)) (node (lf 35737953443865) (lf 1958063) (lf 123157516910646) (lf 35737953443865)))) (node (node (node (lf 1105927) (lf 103366643826842) (lf 1666395090623021106) (lf 1572928)) (node (lf 3691175955) (lf 14027415751) (lf 3350935) (lf 3691175955)) (node (lf 123708011454617) (lf 66526426767385) (lf 3424599) (lf 123708011454617)) (node (lf 105564995960976) (lf 63229100089443) (lf 128652524994576) (lf 105564995960976))) (node (node (lf 106507) (lf 139100906021021) (lf 66528306077785) (lf 1785946)) (node (lf 1946378251) (lf 16174948497) (lf 3195173) (lf 1946378251)) (node (lf 126455515504774) (lf 999920078253867210) (lf 3408231) (lf 126455515504774)) (node (lf 102266796662930) (lf 66527500754985) (lf 136349643374616) (lf 102266796662930))) (node (node (lf 1215997189231296518) (lf 106115490054320) (lf 68727329235005) (lf 1966192)) (node (lf 51131384569883) (lf 5973385299) (lf 3424567) (lf 51131384569883)) (node (lf 102816082649227) (lf 105181121517887267174711324) (lf 3424627) (lf 102816082649227)) (node (lf 828762948696850582) (lf 68726792478765) (lf 105564793733166) (lf 828762948696850582))) (node (node (lf 14161191059) (lf 7047094345) (lf 8658067553) (lf 136355683172466)) (node (lf 2214797329) (lf 999917878962077846) (lf 3506497) (lf 2214797329)) (node (lf 130853629149350) (lf 1827035) (lf 3408255) (lf 130853629149350)) (node (lf 94300641405253634983526424) (lf 70926084153393) (lf 136351656640566) (lf 94300641405253634983526424)))) (node (node (node (lf 4765048839) (lf 35738222026781) (lf 16309174450) (lf 133053792796736)) (node (lf 100615582834823) (lf 130855844004038) (lf 3547567) (lf 100615582834823)) (node (lf 1368103) (lf 123159866687640) (lf 3391835) (lf 1368103)) (node (lf 1466419) (lf 1612345848116297798) (lf 138548129792016) (lf 1466419))) (node (node (lf 5033517067) (lf 138551150198940) (lf 13872528070710125199448) (lf 133055537627226)) (node (lf 3959644179) (lf 63228026216531) (lf 3326245) (lf 3959644179)) (node (lf 7046832169) (lf 1810525) (lf 3359083) (lf 7046832169)) (node (lf 3825639475) (lf 59930565173323) (lf 105563585773596) (lf 3825639475))) (node (node (lf 936836693155217544) (lf 178126521466952) (lf 14020102025498824769596) (lf 128658296356966)) (node (lf 8117288054694580748428) (lf 7852499029) (lf 3211577) (lf 8117288054694580748428)) (node (lf 128654538793098) (lf 139103322218653) (lf 3375481) (lf 128654538793098)) (node (lf 100617260679318) (lf 16175194343) (lf 128654538260526) (lf 100617260679318))) (node (node (lf 14161240211) (lf 14698504331) (lf 8658034753) (lf 14161240211)) (node (lf 6509830161) (lf 66526426882133) (lf 3195205) (lf 6509830161)) (node (lf 35737416622121) (lf 53332555800609) (lf 3539327) (lf 35737416622121)) (node (lf 136902151184537) (lf 13577380161132188794928) (lf 119859250413626) (lf 136902151184537)))) (node (node (node (lf 11208417415) (lf 68723570860061) (lf 68727329415253) (lf 1753174)) (node (lf 1253401) (lf 1712209) (lf 3244315) (lf 1253401)) (node (lf 30239724199943) (lf 51133398278171) (lf 3318163) (lf 30239724199943)) (node (lf 63225878470707) (lf 15973802182) (lf 117657945423896) (lf 63225878470707))) (node (node (lf 13624369291) (lf 11806492703664571351088) (lf 2040024) (lf 126458870415456)) (node (lf 6107389979) (lf 12470512451469814947858) (lf 3408175) (lf 6107389979)) (node (lf 32438747504683) (lf 53332555816989) (lf 3375473) (lf 32438747504683)) (node (lf 7852236853) (lf 1630362445917274154) (lf 1277980) (lf 7852236853))) (node (node (lf 1543675923) (lf 1468220762355195910) (lf 16980345020) (lf 138553901154406)) (node (lf 270359) (lf 12617996333166656897094) (lf 3440955) (lf 270359)) (node (lf 7315365933) (lf 794719) (lf 3187075) (lf 7315365933)) (node (lf 66524816023607) (lf 1958123) (lf 138550143057966) (lf 66524816023607))) (node (node (lf 10470203538) (lf 5436448843) (lf 3162371) (lf 10470203538)) (node (lf 53330676293649) (lf 66526426882121) (lf 3342661) (lf 53330676293649)) (node (lf 62125695688721) (lf 106390194929471084095537184) (lf 100065222246416) (lf 62125695688721)) (node (lf 1414163272303001642) (lf 132507124760752) (lf 128655343566906) (lf 1414163272303001642))))) (node (node (node (node (lf 1138823) (lf 103916399648923) (lf 1666395641519816786) (lf 117660629778496)) (node (lf 5838675991) (lf 7315529805) (lf 3285391) (lf 5838675991)) (node (lf 123708011454621) (lf 66526963769417) (lf 3244369) (lf 123708011454621)) (node (lf 132504104607919) (lf 1013431976714764448) (lf 123154966773776) (lf 132504104607919))) (node (node (lf 9664798854) (lf 95509714816837451367415836) (lf 13724936101522781667380) (lf 136353804124246)) (node (lf 7969822190145161576584) (lf 12396644407632368042000) (lf 3490079) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 121510733439179) (lf 3539297) (lf 127005875364007)) (node (lf 102816619585683) (lf 62129454243913) (lf 128653061865496) (lf 102816619585683))) (node (node (lf 385041) (lf 106115557171361) (lf 16711876792) (lf 138553498501216)) (node (lf 120409073885339) (lf 119861130453138) (lf 3277107) (lf 120409073885339)) (node (lf 58827026554891) (lf 68725987057741) (lf 3506545) (lf 58827026554891)) (node (lf 1396146124410372118) (lf 68727060930667) (lf 136349911810076) (lf 1396146124410372118))) (node (node (lf 5570453523) (lf 5436416071) (lf 1949918) (lf 133057014022256)) (node (lf 2214830097) (lf 119311441748119) (lf 3350935) (lf 2214830097)) (node (lf 1360113478899417126) (lf 15101321431) (lf 3441021) (lf 1360113478899417126)) (node (lf 66524816023593) (lf 1974385) (lf 1490998) (lf 66524816023593)))) (node (node (node (lf 188423) (lf 103366643761306) (lf 1990866) (lf 126456722931776)) (node (lf 3691175943) (lf 16040730823) (lf 3449251) (lf 3691175943)) (node (lf 123708011454609) (lf 136904298930391) (lf 3490135) (lf 123708011454609)) (node (lf 131954281685166) (lf 194621209362531) (lf 131951059927056) (lf 131954281685166))) (node (node (lf 221195) (lf 139101174472861) (lf 66528306077753) (lf 126458467762266)) (node (lf 3959660571) (lf 132506252353681) (lf 3227941) (lf 3959660571)) (node (lf 126456052375686) (lf 999920078253867162) (lf 3424615) (lf 126456052375686)) (node (lf 133053390700723) (lf 66528037642313) (lf 138548666662936) (lf 133053390700723))) (node (node (lf 1187857) (lf 106115490054304) (lf 68726792364093) (lf 1982578)) (node (lf 85837127663781805736280084) (lf 6241820755) (lf 3473719) (lf 85837127663781805736280084)) (node (lf 129205167055019) (lf 139103322218715) (lf 3309941) (lf 129205167055019)) (node (lf 101167352135846) (lf 68727060930637) (lf 117659421818926) (lf 101167352135846))) (node (node (lf 12013723795) (lf 1663051) (lf 8658067521) (lf 138554706460786)) (node (lf 4362346521) (lf 999917328870719638) (lf 3522881) (lf 4362346521)) (node (lf 1450033) (lf 1827031) (lf 3441023) (lf 1450033)) (node (lf 106115288719513) (lf 62129454063665) (lf 138550679928886) (lf 106115288719513)))) (node (node (node (lf 10134560903) (lf 68723839311931) (lf 68727597867123) (lf 138551351017536)) (node (lf 118209782161559) (lf 130856783577290) (lf 3383707) (lf 118209782161559)) (node (lf 30239724216359) (lf 136354006220952) (lf 3490139) (lf 30239724216359)) (node (lf 32439284441139) (lf 1612345848116297766) (lf 85772107743256) (lf 32439284441139))) (node (node (lf 10403029131) (lf 1581121) (lf 13872528070710125199416) (lf 136354072559706)) (node (lf 6107127827) (lf 50033618214931) (lf 3162407) (lf 6107127827)) (node (lf 3825541129) (lf 53332555817045) (lf 3391851) (lf 3825541129)) (node (lf 7852171315) (lf 58830516477995) (lf 117658213859356) (lf 7852171315))) (node (node (lf 936845489248239752) (lf 1630279) (lf 14020102025498287898684) (lf 131956831289446)) (node (lf 8117414157133615939732) (lf 7852433429) (lf 3277113) (lf 8117414157133615939732)) (node (lf 4094009387) (lf 123160135155868) (lf 3424633) (lf 4094009387)) (node (lf 1515577) (lf 1974511) (lf 131953073193006) (lf 1515577))) (node (node (lf 14161436819) (lf 15772246155) (lf 8657969249) (lf 14161436819)) (node (lf 6510092321) (lf 53332287348809) (lf 3227973) (lf 6510092321)) (node (lf 62125695688745) (lf 53332555735073) (lf 83572547584016) (lf 62125695688745)) (node (lf 105565532897432) (lf 13577380161131920359472) (lf 123157785346106) (lf 105565532897432)))) (node (node (node (lf 13355901063) (lf 68723839311925) (lf 68727329415221) (lf 126458199326806)) (node (lf 48932092846103) (lf 62128917192781) (lf 3490077) (lf 48932092846103)) (node (lf 56628540203047) (lf 12765570287955625001034) (lf 3375457) (lf 56628540203047)) (node (lf 63225878437907) (lf 15973802150) (lf 119856968712216) (lf 63225878437907))) (node (node (lf 13624500363) (lf 11806492703664571351072) (lf 2039992) (lf 128657893703776)) (node (lf 50031738707987) (lf 133605361377491) (lf 3440943) (lf 50031738707987)) (node (lf 58827026571307) (lf 68725718605909) (lf 3408241) (lf 58827026571307)) (node (lf 1499191) (lf 1630361895557480490) (lf 126454307012636) (lf 1499191))) (node (node (lf 3422740499) (lf 1468229558448218118) (lf 16980345020) (lf 131957099724906)) (node (lf 221207) (lf 12617996333166656897046) (lf 3473723) (lf 221207)) (node (lf 1433647) (lf 6376087639) (lf 3219847) (lf 1433647)) (node (lf 66524279136297) (lf 16040943791) (lf 102266795671606) (lf 66524279136297))) (node (node (lf 1237015) (lf 6241755211) (lf 3187075) (lf 1237015)) (node (lf 88521223381137) (lf 66526426882073) (lf 3211591) (lf 88521223381137)) (node (lf 62126769446957) (lf 106390194929471084095471648) (lf 102264245534736) (lf 62126769446957)) (node (lf 1414163272303001626) (lf 132507124760752) (lf 131953878499386) (lf 1414163272303001626))))) (node (node (node (node (lf 1204359) (lf 102816351084699) (lf 1666395641519816754) (lf 119859653066816)) (node (lf 30238247673863) (lf 5436448781) (lf 3293443) (lf 30238247673863)) (node (lf 106113677861009) (lf 53332287234073) (lf 3162451) (lf 106113677861009)) (node (lf 132503030849681) (lf 1013431976714698912) (lf 1179664) (lf 132503030849681))) (node (node (lf 10201669766) (lf 106115557187741) (lf 13724936103172250435636) (lf 138552827412566)) (node (lf 1269787) (lf 16175079633) (lf 3522847) (lf 1269787)) (node (lf 127005875298439) (lf 121510733439131) (lf 3309923) (lf 127005875298439)) (node (lf 133603213631667) (lf 62129454243881) (lf 131951596797976) (lf 133603213631667))) (node (node (lf 385035) (lf 106115557105825) (lf 2072701) (lf 1884262)) (node (lf 120409073868947) (lf 133055269986450) (lf 3359031) (lf 120409073868947)) (node (lf 58827831861259) (lf 68725987057693) (lf 3359091) (lf 58827831861259)) (node (lf 101717107957911) (lf 62129722712141) (lf 138548935098396) (lf 101717107957911))) (node (node (lf 10403094675) (lf 7047028807) (lf 8658067577) (lf 136355548954736)) (node (lf 4362346525) (lf 999917878962176198) (lf 3375425) (lf 4362346525)) (node (lf 130853696299178) (lf 1843423) (lf 3359103) (lf 130853696299178)) (node (lf 66524816023577) (lf 70926084186217) (lf 126456051843126) (lf 66524816023577)))) (node (node (node (lf 319495) (lf 102816283967642) (lf 1990834) (lf 128655746220096)) (node (lf 5838921751) (lf 1071978771065159878) (lf 3482023) (lf 5838921751)) (node (lf 1008911880453062808) (lf 123709622509721) (lf 3539287) (lf 1008911880453062808)) (node (lf 131953275027600) (lf 57731273482311) (lf 133050571571216) (lf 131953275027600))) (node (node (lf 352267) (lf 105565801365660) (lf 66528305946681) (lf 128657491050586)) (node (lf 6107144219) (lf 1728595) (lf 3260709) (lf 6107144219)) (node (lf 3825541159) (lf 999920078253801626) (lf 3457383) (lf 3825541159)) (node (lf 133053122240658) (lf 66528037642281) (lf 100066027552796) (lf 133053122240658))) (node (node (lf 5436219409) (lf 106115489988768) (lf 14020102025498824900700) (lf 2031736)) (node (lf 85837127663781805736280076) (lf 7852433491) (lf 3506487) (lf 85837127663781805736280076)) (node (lf 129205167022219) (lf 123709890977949) (lf 3342709) (lf 129205167022219)) (node (lf 101167352135830) (lf 68727060930605) (lf 1425454) (lf 101167352135830))) (node (node (lf 14161207443) (lf 1486237360156401674) (lf 8658034801) (lf 138555109113976)) (node (lf 6509830169) (lf 1777753) (lf 3547567) (lf 6509830169)) (node (lf 35737416622125) (lf 1843297) (lf 3473791) (lf 35737416622125)) (node (lf 136902151184567) (lf 13577380161132188991568) (lf 105565599039546) (lf 136902151184567)))) (node (node (node (lf 11208302727) (lf 68723570860085) (lf 66528306159701) (lf 119861129461846)) (node (lf 118209782145171) (lf 130856783577286) (lf 3244303) (lf 118209782145171)) (node (lf 56628003282983) (lf 136354476007576) (lf 3244381) (lf 56628003282983)) (node (lf 63225878454323) (lf 1612345848116068390) (lf 102264782405656) (lf 63225878454323))) (node (node (lf 13624254603) (lf 35738222010417) (lf 13872528070710125068344) (lf 138553095848026)) (node (lf 3959644171) (lf 63227757748243) (lf 3326247) (lf 3959644171)) (node (lf 7046897705) (lf 53332555817037) (lf 3457387) (lf 7046897705)) (node (lf 4094107701) (lf 1630362445917470794) (lf 119857237147676) (lf 4094107701))) (node (node (lf 936845490254913676) (lf 56630687899719) (lf 2072796) (lf 133056342933606)) (node (lf 8117414157133615939724) (lf 1761367) (lf 3359035) (lf 8117414157133615939724)) (node (lf 4094042157) (lf 1826911) (lf 3449251) (lf 4094042157)) (node (lf 66524279136309) (lf 16175194287) (lf 133052584837166) (lf 66524279136309))) (node (node (lf 86321931657363) (lf 129207314768011) (lf 8657969217) (lf 86321931657363)) (node (lf 53330676293661) (lf 66526963769431) (lf 3260741) (lf 53330676293661)) (node (lf 35737416622097) (lf 53332287299617) (lf 85771570872336) (lf 35737416622097)) (node (lf 136352328261784) (lf 16175186128) (lf 1523770) (lf 136352328261784)))) (node (node (node (lf 13356032135) (lf 35738221912093) (lf 68727597867093) (lf 128657222615126)) (node (lf 6789122479188201341064) (lf 62127843418129) (lf 3359007) (lf 6789122479188201341064)) (node (lf 56628003266567) (lf 12765570287955625000986) (lf 3440993) (lf 56628003266567)) (node (lf 11289668611578937106450) (lf 15503769766) (lf 123155503644696) (lf 11289668611578937106450))) (node (node (lf 86321394720907) (lf 11806492703664571285536) (lf 16711876792) (lf 131956428636256)) (node (lf 85232590957988797898440714) (lf 120410953375891) (lf 3457327) (lf 85232590957988797898440714)) (node (lf 58827831877675) (lf 51133398229021) (lf 3441009) (lf 58827831877675)) (node (lf 1396146674501828646) (lf 15973834954) (lf 128653330300956) (lf 1396146674501828646))) (node (node (lf 5570224147) (lf 15503909063) (lf 1056863) (lf 133056611369066)) (node (lf 1288081172622163990) (lf 12617996333166656798742) (lf 3506491) (lf 1288081172622163990)) (node (lf 26941189349415) (lf 778331) (lf 3375485) (lf 26941189349415)) (node (lf 66524279136281) (lf 1958119) (lf 117659958689846) (lf 66524279136281))) (node (node (lf 47830433718291) (lf 7315497035) (lf 3195139) (lf 47830433718291)) (node (lf 106113677893785) (lf 66526963769429) (lf 3342663) (lf 106113677893785)) (node (lf 62126769446953) (lf 106390194929471083827036192) (lf 105562780467216) (lf 62126769446953)) (node (lf 1414163272302936090) (lf 16174940336) (lf 133053390143546) (lf 1414163272302936090))))) (node (node (node (node (lf 9799024774) (lf 103366643826858) (lf 1666395641519685682) (lf 123158187999296)) (node (lf 47830433718279) (lf 7315628109) (lf 3326211) (lf 47830433718279)) (node (lf 123705863905425) (lf 66526963769369) (lf 3359063) (lf 123705863905425)) (node (lf 132504104607889) (lf 1013431976446263456) (lf 126453501706256) (lf 132504104607889))) (node (node (lf 1138699) (lf 139101174472891) (lf 2039929) (lf 123159932829786)) (node (lf 1946378259) (lf 15101206673) (lf 3178789) (lf 1946378259)) (node (lf 100067236438150) (lf 121510733373595) (lf 3359079) (lf 100067236438150)) (node (lf 133602945163411) (lf 66527500755017) (lf 133051108442136) (lf 133602945163411))) (node (node (lf 385031) (lf 869298094524989600) (lf 68727329366077) (lf 1917034)) (node (lf 1286173) (lf 133055538421906) (lf 3408183) (lf 1286173)) (node (lf 10994520702001000833034) (lf 105180088500219139439820828) (lf 3391859) (lf 10994520702001000833034)) (node (lf 100617327796375) (lf 68726792478797) (lf 100067235512366) (lf 100617327796375))) (node (node (lf 12013707411) (lf 5973352521) (lf 8658067569) (lf 138554572243056)) (node (lf 6509830173) (lf 999917878962176150) (lf 3440961) (lf 6509830173)) (node (lf 130853696299174) (lf 14967070935) (lf 3383707) (lf 130853696299174)) (node (lf 94298575369917379513745432) (lf 62129722499121) (lf 131953610063926) (lf 94298575369917379513745432)))) (node (node (node (lf 581639) (lf 1548349) (lf 16309174450) (lf 131954281152576)) (node (lf 100615582834835) (lf 122059750981830) (lf 3514795) (lf 100615582834835)) (node (lf 160532187676712) (lf 136904298930329) (lf 3359067) (lf 160532187676712)) (node (lf 131954281685136) (lf 56631493189671) (lf 136349106503696) (lf 131954281685136))) (node (node (lf 614411) (lf 138551351550138) (lf 66527500640313) (lf 131956025983066)) (node (lf 50031738724379) (lf 50033618231379) (lf 3309861) (lf 50031738724379)) (node (lf 3825606697) (lf 999919527894007962) (lf 3309929) (lf 3825606697)) (node (lf 133053390676114) (lf 13282196226605859799080) (lf 102265050841116) (lf 133053390676114))) (node (node (lf 82209907429036952849055752) (lf 106115221553312) (lf 14020102025498824900668) (lf 2064508)) (node (lf 86322065875085) (lf 7852466261) (lf 3522871) (lf 86322065875085)) (node (lf 102266259726474) (lf 139103053766813) (lf 3252619) (lf 102266259726474)) (node (lf 101167352037526) (lf 16175194347) (lf 126455514972206) (lf 101167352037526))) (node (node (lf 12013756563) (lf 15772377291) (lf 8658034785) (lf 12013756563)) (node (lf 4362346513) (lf 53332287348821) (lf 3178821) (lf 4362346513)) (node (lf 62125695688749) (lf 53332555800657) (lf 3506559) (lf 62125695688749)) (node (lf 136901614297241) (lf 13577380161132188991536) (lf 117660227125306) (lf 136901614297241)))) (node (node (node (lf 13355786375) (lf 68723570860077) (lf 66528306159669) (lf 123159664394326)) (node (lf 118209782145159) (lf 130856783528134) (lf 3490065) (lf 118209782145159)) (node (lf 56628540153895) (lf 1794139) (lf 3342685) (lf 56628540153895)) (node (lf 32439284424723) (lf 1612345298024710182) (lf 105563317338136) (lf 32439284424723))) (node (node (lf 11476885643) (lf 35738222010401) (lf 13872528070709319761976) (lf 1835104)) (node (lf 6107127819) (lf 63228026183699) (lf 3162411) (lf 6107127819)) (node (lf 1400875) (lf 68725987057755) (lf 3285391) (lf 1400875)) (node (lf 7852204085) (lf 1630362445917470762) (lf 123155772080156) (lf 7852204085))) (node (node (lf 936845490254913672) (lf 56630687883271) (lf 2072764) (lf 136354877866086)) (node (lf 8117414157133615890572) (lf 48934106587159) (lf 3391803) (lf 8117414157133615890572)) (node (lf 7315267629) (lf 6510338139) (lf 3473785) (lf 7315267629)) (node (lf 35737953558569) (lf 16040943847) (lf 136351119769646) (lf 35737953558569))) (node (node (lf 10201768082) (lf 128657491845258) (lf 8657838145) (lf 10201768082)) (node (lf 53330676293657) (lf 53332287348761) (lf 3293509) (lf 53330676293657)) (node (lf 62126769446959) (lf 106390194929471084095537232) (lf 95667175669776) (lf 62126769446959)) (node (lf 1531963) (lf 16175186096) (lf 126456320278586) (lf 1531963)))) (node (node (node (lf 891803995751907463) (lf 68723839311917) (lf 68727597867061) (lf 131955757547606)) (node (lf 7969822190145161576596) (lf 62128917192777) (lf 3408159) (lf 7969822190145161576596)) (node (lf 10847144912192706764806) (lf 12765570287955624935450) (lf 3490145) (lf 10847144912192706764806)) (node (lf 11289920813158069854226) (lf 130857387475110) (lf 1245208) (lf 11289920813158069854226))) (node (node (lf 9664831626) (lf 11806492703664302850080) (lf 16711876792) (lf 133055940280416)) (node (lf 120407060603027) (lf 133605092909203) (lf 3522863) (lf 120407060603027)) (node (lf 32438747488267) (lf 68725718605853) (lf 3457393) (lf 32438747488267)) (node (lf 1396146674501828630) (lf 15973834922) (lf 131951865233436) (lf 1396146674501828630))) (node (node (lf 3422773267) (lf 14430036103) (lf 25636634718) (lf 136355146301546)) (node (lf 1318945) (lf 12617996332616565440534) (lf 3522875) (lf 1318945)) (node (lf 3288719403) (lf 778327) (lf 3391869) (lf 3288719403)) (node (lf 66524816023605) (lf 16040911023) (lf 119858981978166) (lf 66524816023605))) (node (node (lf 1677910023) (lf 5167996941) (lf 3227907) (lf 1677910023)) (node (lf 123705863938201) (lf 53332287332377) (lf 3244363) (lf 123705863938201)) (node (lf 62126769446929) (lf 123709890961617) (lf 117657408552976) (lf 62126769446929)) (node (lf 1414162721943142426) (lf 1990771) (lf 136351925076026) (lf 1414162721943142426))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17260bc817f0b91 0x17242bb81770af9 0x172602185868aef 0x1272293c5670a4d) (w 0x155425d449d8ace 0xe8432044bb8a56 0xc1c2d0466f8c72 0x1392339c3a10ce3)) (q (w 0xc1c2d246758ace 0x37233bc6650c7a 0x124427546798172 0x195c338863889d7) (w 0x19ee2aa85528ce3 0x155429e44e789ce 0x155428e467d8aa6 0xd641be451d8aa6))) (q (q (w 0x19fe1d084308aa7 0x117a340c49d0a35 0x1592249c4930aca 0x1a1628d86838ace) (w 0x1a261be868788be 0x19fc1c885270aa1 0x159c26a468b8742 0x13dc28c84ae89ab)) (q (w 0x14b2346c251021e 0x1a0c2a8452d891a 0x19fc347c45f0d07 0x1a4e13783288d23) (w 0x14e234ac25f052d 0x117c1f985650ace 0x1a6624884a48d2f 0x5a224bc521092d)))) (q (q (q (w 0x46c0b1469b8296 0x29409b820a8d3b 0x24409081ce8d3f 0x1a8e0bb823e8d43) (w 0x1a9631783390b7d 0x15c2353c56f08bd 0x1294354c45f0922 0x1aae1298294894b)) (q (w 0x160a356c07b0399 0xfca357c0f301de 0x14e411f837d085e 0x1302358c4e50a36) (w 0x43c0cf84a70ab2 0x13061098238833f 0x119420f8215089d 0x5cc1d683ee8d67))) (q (q (w 0x1ade00a80248d6b 0x13ca35cc2a507e9 0x48c1cd46bb8a9e 0x1af6290851e8247) (w 0xc3c22144e989d2 0x122e24584c88887 0x143a264c68106f5 0x135a287c51b0ace)) (q (w 0x11ac32144d78ac2 0x1b0624484f88d7f 0x133a2b5c56b08bd 0x123425e46a98d52) (w 0x1b0e1f08462897b 0x1422262c5670989 0x159c28345098aaa 0x12fe24884be8a0f))))) (q (q (q (q (w 0x180c2ee81d90c45 0x177417a85e88d8b 0x15842af46c78bc2 0x123e24784a28d93) (w 0x43c268855b0951 0x68424184c28947 0x13bc12841a1895a 0x43c24484b08907)) (q (w 0x12a6274823c8913 0x1442258c36508c5 0x119432044d18ac2 0xd7c30c44e988d2) (w 0x1b3613883288d97 0x117c11e86750ac9 0xe5233ac2210acb 0x128c0f446cf8742))) (q (q (w 0x128e1c4863a83d3 0x16ea368c3590c6d 0x15ba369c5f70156 0x68c0e6456f8a42) (w 0x123429f408f811e 0x190c19f8626891b 0x159c29846d58b6e 0x152236bc5510a63)) (q (w 0x159c2a245498aaa 0x8ea2b3c5390a8b 0x156423c46d989ca 0x43c00084a70db7) (w 0x4ee09d81430dbb 0x14a236fc5610a8d 0x22a3c5470ac2 0x14a223cc47b08f2)))) (q (q (q (w 0x104c203447b89ae 0x17fc0a085d68a53 0x124624884de8dc3 0x160a26fc41308a1) (w 0xcc422c46e38086 0x316062832a8dcb 0x14ca29ac5410a69 0x1b9e26385338ac2)) (q (w 0x1412374c49103f1 0x162a282c4ef0ab2 0x5dc375c5d302ea 0x15dc37546ed82b6) (w 0x1bbe1e184528dd7 0xfc2378c1910399 0x155429546f38786 0x155600e828e8a57))) (q (q (w 0x118a37ac3e102d1 0x6440e846f787a6 0x1bee17d84348df3 0xb9237ec18f02cd) (w 0xf8414b42898512 0x1bfe09481d0852f 0x1c061c3828b05c9 0x94400086db09dd)) (q (w 0x1b6e0d281d089df 0x184a375c3d30dd5 0xde2381c46908ee 0xa841be44a98952) (w 0x150e29085428e0b 0x1c1e1ec826f0519 0x15e62e380430af1 0xefa0d0c1a1021d)))))) (q (q (q (q (q (w 0x1a041bc45c787ae 0x372385c0dd0e13 0x1042386c35f0106 0x158424f470f834a) (w 0x117c34184348e23 0xde2389c4130d07 0x13442b447158d0e 0xcdc22f831b0e2f)) (q (w 0x8ea18dc35708d2 0xed238cc46b0442 0x5c012471b8786 0x1c7607e824a804b) (w 0xc7c33c87110a21 0x1aec28145118172 0x117a35dc2a304a2 0x15062a0856d8ada))) (q (q (w 0x372340c68106f9 0x38c2c947118156 0x143c1bc471f8ae6 0x150c28f450f863a) (w 0x150e0d2840c8a3f 0x1c861d1829f07d9 0x372354c6a9037d 0x1a0406e4723894a)) (q (w 0x1c9619c87148d03 0x117a393c3310e29 0x157c2b085698ad2 0x142a2b0c44f0abf) (w 0x15be16e845f0ade 0x1132394c4a50cf1 0xcdc38a472b8abe 0x1cbe112871c8e5b)))) (q (q (q (w 0x1c7227cc4f904a1 0x2342b747318456 0x1cce1ec84628adf 0x142a39ac2990701) (w 0x12442b8450b8a42 0x1ce622f81ff0e6f 0x19f633f867d07d9 0x148e29184eb0e31)) (q (w 0x1c52267c4ed099d 0x74c12744ed81ee 0x110617684408e33 0x73a39dc2ed05c9) (w 0x14fa39ec01d0036 0x15061f6853f8a82 0x4a239fc30b0701 0x1d060e581cd0032))) (q (q (w 0x118a3a1c0b90e71 0x23406e4745879e 0x1d2634784368e8f 0xe423a5c36b0e65) (w 0x1b40e6474d8742 0x1d461eb84628e9f 0xe7a279c4f304a1 0x2e40ff475384c2)) (q (w 0x1d5e05c831e8eab 0x117a27bc4f704a1 0x1b0425a475986ba 0xda423144b584a2) (w 0x141628282508d83 0x117a289c5210a25 0x2340df47378e6e 0x148e29183788eb7))))) (q (q (q (q (w 0xdea39bc73703f5 0x1a1619b87590d0a 0xc723acc68706f5 0x82238bc45f0e2e) (w 0x4441c9475d844a 0x73400c81ca8ebf 0x1d8e0f6843c8ec3 0x1e23b2c3d90961)) (q (w 0xd8c39f407980ce 0x19fe236867e8e7f 0x19e2366c3690d99 0x8cc375467986ba) (w 0x1a4e1b486928dd7 0x1a2a35ac46d0d69 0x11cc382468b88da 0x12a623b84a88e0b))) (q (q (w 0x1a02396c3570e59 0xd5c287468186b2 0x19d623586748a1f 0x1ac2342c3590d09) (w 0x121400046b188e2 0x121e2438000890b 0x223ec47d0001 0x1204000447f88fe)) (q (w 0x1206253810e8003 0x43a253c4ab021d 0x12bc08744ab895a 0x12b62788250821f) (w 0x117a128c4f504a1 0x148424d445f8ae2 0x12be2ac84b28937 0x11f2259c559096d)))) (q (q (q (w 0x156c256447d8ab6 0x11fe2a7847e895b 0x13ca253c54f094d 0x14dc00044b78a9e) (w 0x12ae29b84aa8003 0x1212128c53704a1 0x146427b44858a32 0x121e271848689e3)) (q (w 0x115a260c46b0981 0xd7c3a344e3844e 0x13d61ae851089e7 0x15ba27bc4690e59) (w 0x11a4342451186be 0x1486129828c8a33 0xfbc22782350865 0x124c24686c90aa2))) (q (q (w 0x103229bc56d0ad2 0x1a322a7c2c300e6 0xea4346455984ce 0xdc0a843a7874e) (w 0x1403686fe806f 0x8360a8820c8753 0xfc22adc49309c9 0x2b4279456f8a7e)) (q (w 0x1a161ee84628ae3 0xb0a396c21f0911 0xdc104474780da 0x156c11f4037840e) (w 0x8fc27384368ecf 0x1da609e868c89cf 0x10323b5c0ad0e19 0xf0c2b7476d8322))))))) (q (q (q (q (q (q (w 0x294156832a8adf 0xa941c2476f85b6 0x5ac107824c8ee3 0x1dd636484508ee7) (w 0x1a123bbc55f08a1 0x74c125477986ca 0x156e2ad823a8ef7 0x1ab238cc16b0e31)) (q (w 0x13c429746ad8322 0x19fc36b871a8a5f 0xb7236bc4130712 0x1582355c5090d56) (w 0xf2c34645618786 0x5ac1f9477d879a 0x10ae0e9842b049e 0x10da0c6c18d049d))) (q (q (w 0x10c429c85510856 0x13f412d442b8aa2 0x84c2b244fd890e 0x2b419f831c8eff) (w 0xea603983a88f03 0x1c723c1c1910411 0x19403b478583d6 0xbaa032c0d701aa)) (q (w 0x141415c40d784a6 0x3de07b823a8573 0xb1a282c3c30899 0x1e1e17482e500da) (w 0x108a3c4c1870499 0x108e2188437036e 0xe623c5c1e3021d 0x404126478d84a6)))) (q (q (q (w 0x12dc28a83488f1f 0x14560c3824e8693 0x9ee143827b0769 0x282282c4130a09) (w 0x132406e407980f2 0x13260c881be8143 0xb123c8c4e5047d 0x11423c9c32d00e2)) (q (w 0x5f411c4795885a 0x107c20e877d03c6 0xfb23cbc45308a2 0xab420347998796) (w 0x6940e5479b8322 0xe6400e81268f3b 0x6bc0e841278736 0x1e4e3c983288f3f))) (q (q (w 0x1e4a3d0c2130479 0x12cc0a3479384d6 0x152420141478902 0x1e8e1c484b38ad6) (w 0x102a160c2c10821 0x6943a0454f8a9e 0x148613585208f4b 0x1e9e1ee825d0731)) (q (w 0x100c20481b30849 0x1ea61ee8294884b 0x13ea28ec51d06f1 0x5f424444ad895a) (w 0x404125417b82f6 0x13c42a584208f57 0x1be037832a8f5b 0x1eb23d7c1d30379))))) (q (q (q (q (w 0xb9a0dcc1b9059e 0x1132167c2bf012a 0x6720dcc4530372 0x644204419d8986) (w 0x1ec6278854a8987 0x1b023d9c3d307e9 0x4943a946c187a6 0x98613087a88f6b)) (q (w 0x53a3d4c3690d09 0x53e1de83bf04e6 0x8fa139c36b08c5 0x13941be843707d6) (w 0x15ac24986bd0cf6 0x147c1f9437d8d4e 0xb6a1dec2a10e0a 0xac416c451f8562))) (q (q (w 0x1ede0c881ca85b3 0x7023dcc49103f9 0x1cc16247bb899e 0x66e0cd84788f7b) (w 0x1efe20f841d0ef9 0x1a3e0c0af0639 0xba23e1c01900da 0xc3417447c584be)) (q (w 0x148e1a285228f8f 0x12a611083450951 0x1df23e4c21908a5 0x67a3e5c3ab075a) (w 0x2d4243419f80be 0x86c11d47cd8162 0x5c424047cf83be 0x2dc24247d182da)))) (q (q (q (w 0x5c408747d38166 0x6140b247d582da 0x4ae095816882cb 0x108a0b4c2770525) (w 0xa9c1c241858f62 0x1f5e01280508f63 0x139e0bb83a109cd 0x13fa2b3c56707d9)) (q (w 0x1f0c17444a7894e 0x151c20244ff85ca 0xe4c0ae83b68a8f 0x1234296853507de) (w 0x1c6c321415d88ba 0x1f661e4844e8f87 0x18ea3edc1530db9 0x1e7a3eec5f30282))) (q (q (w 0xe24201479f8252 0x1f7e21d864c8807 0x101a12cc4ad04b1 0x12fc0b144ad8dbe) (w 0x1f8e0cc81bc8fc3 0x10ca3f2c7a70c89 0x4443db47e78826 0x12fc248816303f2)) (q (w 0x64c10a81f88f6f 0x1be608886f8842b 0x10123f4c3c3089d 0x23416d47eb8712) (w 0x181c078857c8fdb 0x17ec05585be8fdf 0x1fce23383ec8fe3 0x84c374c6e908bd)))))) (q (q (q (q (q (w 0xc9619282c68feb 0x1fde090809103a1 0xe7a28ec51d0869 0xce42e2439f84a6) (w 0xc1c2c947f9866e 0xd1431a47fb8b86 0x19723fcc7f90b6a 0x104c2c647fd8826)) (q (w 0xf6c34d47ff8b22 0x1b563fc86d48d37 0x4bc0da82810ab1 0x113c22683ed02aa) (w 0xcb2097c46707de 0xfba13ac2750182 0x1fe60bb85598742 0x13b23e3c3630f8d))) (q (q (w 0xf4c1fd44ed88ee 0x200e061832a9003 0x150623383c30a81 0xa4a402c141076d) (w 0xa42403c365054e 0x19b2147c28f08c2 0xa46274864308de 0x13a638186bf0c0d)) (q (w 0x1afe31b82f50fbd 0x1c0e17a82fb0b39 0x1c0c2d482f70c81 0x185c18385988e07) (w 0x6ba404c7030c46 0x1ae0e781cb00d6 0x10e2405c3db08c5 0x894125480d8622)))) (q (q (q (w 0x8dc3ba480f83e2 0xcdc27b85690d06 0x13e40228486846f 0xb8e17187468eeb) (w 0xfa192c0710649 0x1abc3f74747806a 0x1fbe1f088068d5f 0x1e82403c0fd101d)) (q (w 0xd743ab47a188d6 0x1bce23386f28eaf 0x137a407c3690e65 0x119c37744df88ca) (w 0xd7e1af87ec8ddf 0xfda28fc35b0a3d 0xdac38047ed879e 0x1a561b586948e03))) (q (q (w 0x1daa3c0c35d0f01 0x11943e7476b81c2 0x1fe623687f88f9f 0x4aa07bc47701ed) (w 0x3d4254412b87c2 0x12a6236869081eb 0x10aa348c4650e25 0x119429b442b88da)) (q (w 0x1c1e1b487068a6f 0xb62389c4730e41 0x11b428242d986b6 0x1416235877e86b7) (w 0x139a390c46b0fe9 0x125402444e788ea 0xc9c13b404988fe 0x9bc3f743278072))))) (q (q (q (q (w 0x1256198832a84df 0xe4a3bfc1590d19 0x1409447ef8712 0xe8433647f5835e) (w 0xd9436148118cb2 0x20561b586c29027 0x19a240bc24108ad 0x193240cc6550742)) (q (w 0x147c30b481b83da 0x189240ec63f0c4e 0x73240fc6210826 0xf641df48218126) (w 0x192c209864e9047 0x104c33148258c9a 0x54c0a348278cce 0x54e25584e0828f))) (q (q (w 0x10ca270c0830a3d 0xaec20548298742 0x2a405384869057 0x2a6082824a814f) (w 0x7320b2c3d502c9 0x1e760d2879d0032 0x59a416c17b09f1 0xbec28f482f8242)) (q (w 0x151e2a383929063 0x12521e0c3db0781 0x157c26f4495855a 0x6640df455f88ca) (w 0xb94191828c9067 0xb9621387de851b 0xff421c837f08a9 0xc8e22b82e50482)))) (q (q (q (w 0x46c40286e70379 0x49a373c1990712 0xb34297483587a2 0x99409883af04fa) (w 0xe5c1dd8409080a 0x50437381630726 0x14d429684bd0712 0x6f426386df0996)) (q (w 0x192a098c11b0332 0x4c41a982cd9056 0x9043f6864708aa 0x74c21383e30456) (w 0xc4432281ed0bc6 0x17d40f883230872 0x20d422b82e509c6 0xb9617281ed02b6))) (q (q (w 0x17340c183d507ed 0x11bc34442e585ca 0x165404185ee8623 0xebe021857a8647) (w 0x16021f1c0430b11 0x1f8422f44058086 0x132e021858c898f 0x2002297c0430b1d)) (q (w 0x119c2b6458d8552 0x1f8604681c08dcf 0xb60b1802d0fb5 0x20723edc1210d35) (w 0xd3c22c47ed8a16 0x207605587369003 0x15de37685770c1d 0x186241ac3c31009)))))))) (q (q (q (q (q (q (q (w 0x62c02a4837861a 0x20ee07585a09073 0x15fa3b3c1d90ecd 0x172e2e5883d8086) (w 0x3da347c68f0865 0xdc422840f783ca 0x1cb610d872c907f 0x13e23ccc29b0f31)) (q (w 0x1aa420c3430682 0x14941c5484387fe 0x58c006811e8717 0x76c0ea8488801b) (w 0x10cc22383ee823f 0x1204257800c83ab 0x12260f1877c888f 0x102a257c535076d))) (q (q (w 0x1e5438a452580e6 0x124c36c84930aba 0x84c235855a8db3 0x16ca3cac0f306b2) (w 0x1ee422f48458156 0xd64079855a8f73 0x211e1d383928ab7 0x21261b282a7070d)) (q (w 0x1b9a425c2c30821 0x22c23c484d891a 0x2c13384ee8117 0xa1401482d300b2) (w 0x3741bc837b08a2 0x1af42ae80cd0196 0x137426a849b091e 0x864055834503f6)))) (q (q (q (w 0x1e3a005c46906b2 0xcdc05040298302 0x16623483590172 0xcaa050c29b1059) (w 0xa841f840cb86c2 0xa160cc8736819b 0x6a2169c46d1051 0x14121acc40d0a4a)) (q (w 0x61c2c6449b82ee 0x2c40cb873889ab 0x137606d81c28163 0x137408c81130db9) (w 0x1ce40fc80b5042e 0x124426782150162 0x22404540b188be 0x22e0a086e88113))) (q (q (w 0x121205ac1730f7d 0x115a089c047008a 0x42c3d844dd841e 0x5cc089810e8b1b) (w 0x1ba635681fa8dbb 0x10223c5c78b047d 0x5dc2b2478f8712 0x1a5e1d08696909f)) (q (w 0xe242b485330775 0x170420985c490a3 0x215618c835e90a7 0x18a242bc0430b99) (w 0x11241bc4859866e 0x146c224c4350476 0x128424e867b09ca 0x13942a8844890b7))))) (q (q (q (q (w 0x112626684c50d7a 0x13da42ec2f50c99 0x32411d485f85ea 0x1af427284f306f2) (w 0x131626684c5091e 0xfac0b583fb0ccd 0x19ec2728437047e 0x1a04250849d0532)) (q (w 0xda431a43eb81ba 0x76404683eb015a 0xfe21f5c5eb0b8a 0x5ac0bb85e70552) (w 0x3d617a85ad01ea 0x2f623f84990179 0x464022805f09ee 0x148c3f081bf01ba))) (q (q (w 0x764046885b0892 0xbd41f582f501ea 0xda436a405f83ee 0x3d4274871481eb) (w 0xda42c040f585ea 0x5840b385cc8233 0x4620dfc16b0222 0x54c11141198086)) (q (w 0x88e19b845082a7 0x162a1f5c1ef0875 0x7c421d43f98086 0x1126021859087f7) (w 0x15c4228c0430ae9 0x15e41488119094a 0xac43c0447f8b9a 0x1286056870a8933)))) (q (q (q (w 0x1dda266c4670c79 0x18405e44e9866e 0x2f639285ac80c3 0x115a1a4c2cb0691) (w 0xda431444f38452 0x15c419c87088a47 0x15e60e9843a8ae3 0xb5e28982d70639)) (q (w 0x16b631b84770c11 0x9e402280890905 0x99c18e831f0592 0x15a43ac871509a2) (w 0x1a0605683390e46 0xb2413c80470ee9 0x99c18e831f056e 0x15a43ac871509a2))) (q (q (w 0x170a133c0ad0672 0x1c8c35480ad03b2 0x1b9438a42b7811a 0x197413385bc8593) (w 0x11840df87668dcb 0x13ac0df823e8e13 0xe7c16e41bf88c2 0x46c31581bf0a1a)) (q (w 0x76426287e10222 0x18142da808d05ea 0xe7e23086330bbe 0x17a4262c6810b85) (w 0x6cc0a9450d8b9a 0x156c15b817102da 0x76422287670d06 0xbd405e82f50ae2)))))) (q (q (q (q (q (w 0x17340fb850d017b 0x1a9c16b872282a7 0x2b605681718e2a 0xb6a15bc3390941) (w 0x1c54391850b0632 0x1a042d942d78d4e 0xd4e1a984548633 0x12862c883370b01)) (q (w 0x14362df82210ccd 0x16ba0b8c0b902e1 0x156e2ed85f10d02 0x17322b8c0ab0e45) (w 0x2b42d745db875e 0x1c2e2508170815b 0x1602392c0430232 0x57c3dc470b8e16))) (q (q (w 0x1dd605c82130a0a 0x16123bbc1a51095 0x21862e6885b8086 0x1a7a431c2290591) (w 0x159439184c7041e 0xd7a34fc0f308ee 0x15ac391850900c2 0x6c43e987d480c3)) (q (w 0x1a7c26781c30fc2 0x3cc23b845f0e46 0x178c023811b06bf 0x1a7c04685e28d3f) (w 0xd7c2bc81be8d3f 0x11c079847708be 0x49c2f241bf8b9a 0x148c34f8461037e)))) (q (q (q (w 0x118409341bf8b9a 0x173434f808d0bca 0x6fe30c8523037e 0x11dc31982f500c1) (w 0x31c1b481f701e6 0x142442a4061811a 0x2342b587230e2a 0x11c022806110ba)) (q (w 0x18607984770b9a 0x11dc27b88630bd5 0x1b1c1b485df01e6 0x702030c1bf00c2) (w 0x133c0b087d10112 0x1b6422f87670436 0x1140798477066e 0x117c38487ba82c3))) (q (q (w 0xc7a1afc0f308ee 0x15a43ac84d104f2 0x36c0448483066a 0x11dc18182fd06be) (w 0xda430a804501e6 0x58431282290592 0xda430a80f308ee 0x1842ee86230d8a)) (q (w 0xe7a030c1bf0b9a 0x173423b836902a6 0x17c262408981e6 0xda41cf84610112) (w 0x22607985cd08ee 0x2242f480bd00bd 0x11dc2e68461073e 0x17e1b481f701e6))))) (q (q (q (q (w 0x17c30a83190bb9 0x17341b481bf00c2 0x17e43080f308ee 0x8dc314406187d6) (w 0x2094327864d05ea 0x2261b4854308ee 0xa0c27887d50f15 0x86c10f830305fa)) (q (w 0x1c543ac872b09d6 0x207c19b845f09d2 0x22430a86230c4a 0xda407984770a86) (w 0x1432044c5cd09e6 0x13ac05ec23b0d46 0x186407a864c82a7 0x17c030808901e6))) (q (q (w 0xda4030808906a6 0x1cb4420405f80be 0x193c3ba862880c3 0x173407984770bea) (w 0x5c2044c36900be 0x11542fa86290662 0x1864079847706d2 0x17fa02fc05f0112)) (q (w 0x22630085f110be 0x18cc336833702e1 0x586370865e81eb 0x17a0dfc33108a9) (w 0x1eb202fc63706d6 0x1f2c1f9421b84d2 0x8de23a884e843f 0x193218cc1910f5d)))) (q (q (q (w 0x53a0ecc5e303b2 0xdac301431f88c2 0xb6c176809e866b 0x212c156806900da) (w 0x108a036c2d50822 0x98c1328377066e 0x11f42a584fb04b6 0xacc02380450226)) (q (w 0x1af42a882db055e 0x1a9c24985110a16 0x182204fc2f5011a 0x5043a1405f80be) (w 0x99607385b084b7 0x1fba157c1410ea9 0xbd434142b38236 0x196c414865e86bf))) (q (q (w 0x39c34043778ca2 0x39c0788574873f 0x11cc23486668847 0x17ec0a0865a88fb) (w 0x24c03c8820898b 0x13ce082851480f3 0x13ee230818707ed 0x5e42bd80ab0ae9)) (q (w 0x21142f745158fe2 0x177e11583528bbb 0x18c22f2c46107ed 0x66428580b900da) (w 0x22c35387b90322 0x191c04684690282 0x83c2f1864f0bea 0xda42e685df0c32))))))) (q (q (q (q (q (q (w 0x1794120824506d6 0x17940c386e300be 0x192a036c05f0b9a 0x191c04583590332) (w 0x91610785e30bea 0x179c2df839f0c5d 0xa84385857a8b7f 0x179e06f81050eb2)) (q (w 0xda42ef847d0489 0x2e423387b8848b 0x18f431386430282 0x177c122863b0be6) (w 0x17c2e6820f00da 0x27c318406d86d2 0x131c0cc811b06b2 0x11bc04681410d52))) (q (q (w 0x178c2fa864703a6 0x5ac17287310c9a 0x27c1b48352813f 0xda430c85cd0bca) (w 0x1b8a04fc36b00be 0x27c31b4245820a 0xbd434884ca813f 0x61c326864f06b2)) (q (w 0x1c7412681d303e2 0xbd407a45e581fa 0x37c14880890e2a 0xda4124824d03e2) (w 0x156a044c36b0c32 0x3d621183690e4a 0x61c07a84690891 0x18642f286d50112)))) (q (q (q (w 0x27c31b836906d6 0x226036805f0b9a 0xd7a04fc06d08ad 0x74c1ac864d104a) (w 0x11f438e80f583e2 0x179c07a824a83e3 0x11f40f886d50b7e 0x3d61b4836b0c32)) (q (w 0x6440cc840d0c7d 0x190c0a084670162 0x18ec2f085f30c7a 0x1b4044809f01ea) (w 0x1b618f805f0b9a 0x1b2044c3690bbd 0x185204fc05f09c6 0xe7c2dc40f5873e))) (q (q (w 0x23426441f18c52 0x1aa43b68824863f 0xd7e046864d06be 0x178c14881d30c32) (w 0x17a1cfc8070e5e 0x27c23f44c987f6 0x3d42d9447f8846 0x173438a86c708fe)) (q (w 0x108c1b4809f0daa 0x27c1cf84c906d6 0x17c03684fb06d6 0xe7e234864e81eb) (w 0x178a07ac09f01ea 0x1cbc0e9847d06be 0x27c07a806d100e 0x1b61b5861900be))))) (q (q (q (q (w 0x3d423e81f10bc5 0xda403685cd013e 0x5c4056406d8c6e 0x7ac3988352813f) (w 0x2b61b4805f00da 0x10ec2a7882509d1 0x1c74107864f0c52 0x39c27b40f583d6)) (q (w 0x186431485b90d7e 0xda41b580f50c9e 0x2b402f806d03d6 0x11f4279844881eb) (w 0x1b40f580f508d2 0x173431b80ad00be 0x3cc076859680bf 0x166c394859480db))) (q (q (w 0xbdc04182d6815b 0x165c036860301eb 0xdb40ad805f0c0a 0x4620f8c36b06d2) (w 0x4661b5883d01ea 0x46416bc0430ae5 0x17c0f6824b0202 0x466115836d02b6)) (q (w 0x17c08c88090591 0x8ac1b5836d02b6 0xb26076859e8233 0xdb40ad805f0232) (w 0x18cc15b85c28233 0x16d42b885f086bf 0x27a056c0ad01ea 0x20c2c9859b0672)))) (q (q (q (w 0x4641a9409f815a 0x164a056c36d06d2 0x7c208cc0ed01ce 0xc1c2ff40ad815a) (w 0xce61b5861883e3 0x11262d583070cd9 0x15ca0f8c1f10b29 0x202223fc0430e1a)) (q (w 0xcdc1bc82ed0ec6 0xdac314836d0c9e 0xdb40ad805f06d2 0x13ee0c386488993) (w 0x17c16486870991 0x192a264c36d02b6 0x3d4302455b8d22 0x1324036859706d2))) (q (q (w 0xdb40ad805f015a 0x2b605684c9066a 0x15ac39185090edd 0x15aa264c083066b) (w 0xcc426445718d56 0x3b438a80ed0993 0x1a2414c85708b2b 0x165442c457187a6)) (q (w 0x170e11587aa8b7f 0x18d22efc1ed0875 0x165407a87150b7e 0xbdc0768233015a) (w 0x2b417b85948b7f 0xb440c245958466 0xa7c140867b030b 0x1c542b583a10952)))))) (q (q (q (q (q (w 0xf3c0a745e18622 0x8cc05685708bcb 0x15c604182f701da 0xa0414f834905b5) (w 0x1a2431780c70a12 0x3d404f87150ad6 0x16fc22285950ae2 0x20c17b80ed0132)) (q (w 0x27c27185be813f 0x200c3de8208813f 0x1862063c0c3069e 0x15c604f83499056) (w 0x73c00e831505d1 0xc1c2874595812e 0x17d432683370172 0x143e07686290c9e))) (q (q (w 0x18c17f83050571 0x146c157831d06f2 0x127413c84d709a2 0x19e427a8059093e) (w 0x17d405c833701da 0x27c31486470c9e 0x2b4399857107fe 0x165202cc07b0466)) (q (w 0x73c34281290bbe 0xdb40ad861900b2 0x27c04c8233015a 0x8cc056868480b3) (w 0xabe0e2840c80c7 0xae611980ad0ded 0x15c428782ad0815 0x15ea02cc05903da)))) (q (q (q (w 0x37402185810172 0x1662a1805886f3 0x127e327855b0c99 0x1cca1bcc4a506f1) (w 0x198a252c233015a 0x16ea27ac6670d22 0x1982287c8530cfe 0x19922adc6010282)) (q (w 0x19fc32244f589ea 0x15c6324864d104a 0x18c24985510bbe 0x193202cc0590572) (w 0x1642cac3070bbe 0x10f4171840a80b3 0x16ec15b862a85c7 0x12a41d08184856f))) (q (q (w 0x1a942a8829b053e 0xadc38a84930d12 0xb8c1bc85c306be 0xffc22286191056) (w 0x27c07682af00f6 0x61603180590572 0x1852157c31505cd 0x1ccc2f7861d04b6)) (q (w 0x97c18a84fe84b7 0x96c21d81290006 0x7340e781910692 0x27c04c836d02b6) (w 0x6140318233015a 0xb8e1d0874884b7 0xc5630d861f0c46 0xaec1a9822b08ad))))) (q (q (q (q (w 0x74c0f68315055e 0xdb4031818504b6 0x2b415c809f0132 0x6162ca80590466) (w 0x1a12dc073035d 0x1c8c052832d04e2 0xc5603d8097012a 0x7340d783a900dd)) (q (w 0x16ba18ac31500df 0xb4427c87cd014e 0x1a9415b829f0952 0x1c8c2e1804706be) (w 0x1a2438a828106f2 0x73412d82ae814f 0xcc418a80a700f6 0x2b41b686190e2a))) (q (q (w 0x26421d815b0466 0x11c3e6425b81da 0xab4173807b0e46 0x13c427c854b084a) (w 0x1b7c40283bb04fa 0x197c2b483890a66 0x7c4338866902c2 0x1d8c157c7331012)) (q (w 0xbb417f8305060e 0x8cc056836d04b6 0x56c22280ed0132 0x3b40df871484b7) (w 0xc1418382ae856f 0x7b415b82ed05fe 0x56c0c2806304b6 0x26411980ad06da)))) (q (q (q (w 0x164222809f01da 0x16602c84e30572 0x161204fc08b0be9 0x87c1f840f181e2) (w 0x7b60b58246830b 0x73c00e80730f3d 0x24c41082e905ce 0x91e12f8128843f)) (q (w 0x1c4a12dc01d0251 0x134c2558251079a 0x1d2420e841f03ce 0xe843cc85510cfe) (w 0x1aa0f3c4930a72 0x167a128c7410fea 0x27c323425f80b2 0x27e0c8871d041e))) (q (q (w 0x16242c583c30ab1 0x27c3a042af8b22 0x7b42ac409f82b6 0x124c0458539041e) (w 0x17d432786450786 0x6443ef86490c8e 0x27a0f6c15b0e82 0x27e12f84a500c6)) (q (w 0x17d4327800b0b71 0x108c0ad87410322 0x7b204fc063013e 0x18c04f810509e6) (w 0x1faa04fc25f094a 0x7b6331865b104e 0x1fa215bc3c30ff9 0x195432882ff8826))))))))) (q (q (q (q (q (q (q (q (w 0x167a182c6530cb2 0x27e02c809f03d6 0x16411587850b3d 0x1ab439c4059813e) (w 0x1f7a1a4c1410e46 0xcd21a9c25f03d6 0x29e05387150662 0x1fc219ac2f5084e)) (q (w 0xf8a1afc6d30bc2 0x7ec0a0820f0152 0x117c248835f0e72 0x1ec0e681910153) (w 0x16422282f5066a 0x2b41ff825f03d6 0xae41a9809f0466 0xd2219ac4a500c6))) (q (q (w 0x16419a861d0bba 0xcd6252825f03d6 0x17821a4c1790779 0x17ec2fb85ef05ea) (w 0x27c1ff8445066a 0xcd603182b906a6 0x24c0e7824705d1 0xffc22280a8848f)) (q (w 0x17ec2f085f68153 0x64412382ed0152 0x18c25283351042 0x7ac02c844502b6) (w 0x8cc05683ff04be 0x2a615c8353013e 0x2a4123c0e70b71 0x19e42da40a980b2)))) (q (q (q (w 0x1b9431643358e22 0x1ec37881fe86bf 0x36e19a814101b6 0x16bc2fe82670be1) (w 0x1a9c247835f01b6 0x1ba06dc45f0922 0x1c54053833100f6 0x8cc056815b05ea)) (q (w 0xbb4393406f884e 0x1bc30c821f062a 0x2b40ad80db0572 0x7ac02c809f0466) (w 0xd4c03184a504be 0x16602c82470152 0x1e92037c3c30e55 0x18e0f5806302b6))) (q (q (w 0x97a04fc3450b71 0xd6a031c05900c6 0x193c3248647013e 0x1294249855d0c96) (w 0x97c0f5872f0dee 0x2b41a9806300b2 0x1cbc2dc40638466 0x163c0668664813f)) (q (w 0x18c2718058814f 0x16441a4866680b3 0x12a2031c6671022 0x8c05140a98826) (w 0x17e1aa805e8147 0x48a056c15b0aed 0xd942c640cd87be 0x48e23a86a281b7))))) (q (q (q (q (w 0x15620ffc4670f31 0x11cc1de421f88da 0x2e073800a8467 0x31a073c46909d1) (w 0x11940c240c78452 0x97e23a8796830b 0x1d9a111c4690445 0x119c2b7426788e2)) (q (w 0x39e1ab80e68573 0x7b633281ed0ca5 0x15ec0bc83a10465 0x8ce2fd85f70bfe) (w 0x11c02282b509f9 0x20c1d582db05ba 0x1c0c2ce84a90862 0x142424985510c82))) (q (q (w 0x104c12280458ad6 0x1b8a023c0590c82 0x13542c142dd8202 0x11c31e80590086) (w 0x16430b86430c7e 0xc5602187fe808f 0xc1423f80c906b5 0xfe4408850f0ca2)) (q (w 0x10c41fc84a90ef2 0x15442ae8699062a 0x1722064c49308be 0xc541fc84a90ea2) (w 0x14bc41e84cb0192 0x20f417d82d68193 0x32637b852f0192 0x11c081810b0212)))) (q (q (q (w 0xab4387404781be 0x142c05582db0be6 0xb742db86a70e46 0x37c404859d0106) (w 0x91402c80470c2e 0x1c3c2bd424580b2 0x142c16d8043055a 0x90c0e642d78d4e)) (q (w 0x1ec19181a50412 0x163c17d857285bb 0x2ac16e82d70086 0x1144247847f014a) (w 0x40c08581090d4e 0x20f406f8047048a 0x53a023c2450216 0xd2c2a7424587b2))) (q (q (w 0x2ac27185f285af 0x4042ce85b70e1a 0x123c0218583020a 0x37c02c86170d4e) (w 0xb762718046820b 0x11fc22880ab075d 0xb74353848f107a 0x414081810b0212)) (q (w 0x11e2ef804701be 0x87a082c3310e69 0xe1a16ec3c30a7e 0xbec34143158626) (w 0x167c412864d0c32 0x20c3f686a68647 0xcd630b88090b3a 0xd263a486911021)))))) (q (q (q (q (q (w 0x193430c80831061 0x1424314864b0b3e 0x3a42ba43538ad6 0xd5e0f5818c81d3) (w 0x192c32784990c31 0x15a4268809f0c52 0x6121a9c35303d6 0x74c19141858532)) (q (w 0xc8c0ad818c8647 0xa9c18a418d808e 0x16419a8047031a 0x6540c28384862b) (w 0x157c39b83310676 0x18a42fa864f0172 0x83c24985390c92 0x93c31b816b0c9a))) (q (q (w 0xc5402381eb0496 0x616325805906a6 0xc5602c80450c2d 0x113c1e1880f0c75) (w 0xc540f5824b041e 0x18f420984930aba 0x164320863f0c86 0xe0a18ac185008e)) (q (w 0xbec30c43138626 0x92c0e9849f0b3e 0x157c17d84c8866b 0x167c327861901c2) (w 0xcd410782250b72 0x192c0c280470c9a 0xd4e3a886448677 0xf0c17686470952)))) (q (q (q (w 0x1574198844f0706 0x193c41284930abe 0x92c107864d0c92 0xc5419d864b03d6) (w 0x104c0224315808e 0x190430b86430c7a 0xcc406d404580b2 0xcee327820f0abe)) (q (w 0xcd2191c323049d 0x11c0c680450676 0x6360708710808b 0xc4a022c0450c99) (w 0x20c0c685c1069a 0x18fc2d386210bfa 0x6140238059008a 0x11618a86a7091e))) (q (q (w 0x53a0c2c0590c6d 0x19fc323864507ae 0xe0c17684fb0786 0x104c26f844f0662) (w 0x193c107855d0aa2 0x124c0ad818506ae 0x7ac127824b062a 0x192c3268047008a)) (q (w 0x276048809c808b 0x32438f80e101d1 0x3a61a687708193 0x3a431488310c95) (w 0x32430c859f0106 0x14bc0228187008e 0x142402c8637030e 0x11c19180450ad6))))) (q (q (q (q (w 0x157c19887708193 0x83c325864f0c9a 0x7ac12580590c6e 0x177c02380450192) (w 0x3261a58454808b 0x18a415881bf0f81 0x16e42b484d10192 0x61430c85f50c96)) (q (w 0x11412582270456 0xd442dc40e9808e 0x123c3b5814f88b2 0x18642cf86290d4e) (w 0x7ac31b84590696 0x616022805901d2 0x1ee419e803109dd 0x1f04190807d010e))) (q (q (w 0x14241588831015e 0x1f62b484d10ad6 0x1f4043c0c90c51 0x1d2434183ab082a) (w 0x167c2fa85b905f6 0x186431b864b0c92 0x83c113822b0c9a 0x3a40e981eb030a)) (q (w 0x21a03ec04500b2 0x191c0a087b9015e 0x8ac2f285f50b72 0x18dc22b820f044e) (w 0x11402c815b00fa 0x9e425a40458bbe 0x50437983b9001a 0xd4c323400d8786)))) (q (q (q (w 0xeac20e800d00fb 0x12f429a83ad0742 0x1b9c3a48683091a 0x19242cf85f505f6) (w 0x6ec327864d0c32 0x87a006c1eb03a6 0x5ac00640878786 0x11c126824b0a86)) (q (w 0x1e2442d40af808a 0x17d2057c047015e 0x191a074c0450a86 0x3a422f87b70282) (w 0x2bc120816b041e 0x150c00641858e66 0x1140238185049e 0x7f4359819e801b))) (q (q (w 0x191c1e1808b0282 0x15a426b84930aba 0x7f40d9819e8627 0x156c2d586fb0116) (w 0x193418986250cc2 0xffc0dd817302de 0x15440f581d3041e 0x150c2b484d70926)) (q (w 0x1140578047049e 0x614074800d0c92 0x1db4045400d8e66 0x1d1410780478c8e) (w 0x2bc074800d008a 0x17d2057c457001b 0x2bc023c20f008e 0x1ccc022800d09c6))))))) (q (q (q (q (q (q (w 0x11616b8454801b 0x672057c1a3000d 0xd2440c40018002 0x4bc21940e98e92) (w 0x6761ed83be830b 0x1bba074c0e909e9 0x190a082c541020a 0xbd4312419f8bc2)) (q (w 0x1b0c2e641fd8c86 0x1962189c00d05af 0xb7431d43158bc2 0x18f431c86410c86) (w 0x172402182ae85bb 0x42c24985390a5e 0x72a157c05905ba 0xabc2e643238ebe))) (q (q (w 0xf0c323433582d6 0xcee2498539043e 0x193a19ec4fb07f1 0xc140b5833d0676) (w 0x124c2ae824b041e 0x82219dc3350c9a 0x1c041748325038a 0xe1c1c184630516)) (q (w 0xc4c19a80e905da 0x74c0b5805905ba 0x90619d864d0482 0x4b401881b5028d) (w 0xed41db844f0866 0x14c4364867b0726 0x14e429d853d0a4e 0xf0c1c4841307de)))) (q (q (q (w 0x173c2ea85d10742 0x9042e985d70bb2 0x18ea018c1f702d6 0x18fc31e864305fe) (w 0x1ffc3f48588828f 0x42c1fc81790b22 0x15741578059028e 0x5e42c741478926)) (q (w 0x51c32086650216 0x1641578249041e 0x104c337868e828f 0x90631f863d0c86) (w 0x10ca145c3a10b91 0x14e414583ef056e 0x962145c4930aa2 0xa743a683930022))) (q (q (w 0xe24184830107e6 0x19642d588110b22 0x14e4145866b0cc2 0x462b5852b0926) (w 0x5e42c387ff1051 0x3a42a883f90022 0xb54120810b0926 0x14ba008c1d300b2)) (q (w 0x51c00886410216 0x4602c80310626 0x193c32388250ac1 0x44126820f0c92) (w 0x150c39985cd0062 0x191c04386488023 0x14e4018c16b0c8a 0x20943f440878926))))) (q (q (q (q (w 0x92410786470c92 0x1934249855d010e 0xe8432240878c9e 0x154432488250866) (w 0x21c0a3c1d30926 0x4440585430c9a 0xe841c485468023 0x192c32488250c8a)) (q (w 0x4440c8864d0c8e 0x20840d28093039e 0x1ccc189801103d6 0x192442680308023) (w 0x204c32040318c9e 0x124c1e18539014e 0xc433686650cbe 0x44128816b0302))) (q (q (w 0x1cc06b8394810f 0x1ac0d78111038e 0x98c20e8258814f 0x1bbc2a0844f0502) (w 0xe54323800f0786 0xe8405381cb0222 0x14ac249855d05aa 0x211a007c20f0ad6)) (q (w 0x12cc0e582cb0222 0xf241c48191032a 0x17ec2af844f078e 0x198c413865b03da) (w 0x1b7c2958305001e 0x124c2b4856b0aba 0x29c191400f841e 0x20441c4856b0a56)))) (q (q (q (w 0x19ac33386610cb2 0xe941d1868c814f 0x4f403581110726 0xedc20d841904f6) (w 0x14b429a844f08a6 0x1b9c1e183890aba 0x195c2ff865f0926 0x29c00786690cca)) (q (w 0xc4c0088249041e 0x206c0a3800f810e 0x454346400f801e 0x29e15084a0810f) (w 0x29c06bc04d0b05 0x150411881010206 0x20ac10786ef0742 0x87c0b5824f0492))) (q (q (w 0x2072053c3130786 0x67a09ec8210322 0x1ba20a3c6430892 0x16ac0bcc18d0156) (w 0x117c2488699027a 0x3f40818146827b 0x37c107813d0b8a 0x1804018824f0492)) (q (w 0x1a640bc413d87fe 0x18ea0a3c45f0922 0x208408481910016 0x1c12005c1470b46) (w 0x168c2c4863b060e 0x16f407e81010206 0x92406f820f0016 0x29c2fc8031049e)))))) (q (q (q (q (q (w 0x146c29c855d027a 0x3c00883130926 0x5043db400b8c8a 0x2e0058648814f) (w 0x16da008c0110be9 0xa842b941098ff6 0x35e08080d7060e 0x35c36a87c90211)) (q (w 0x864026857481af 0x35c082810b0206 0x13617685410786 0x83c377836f0c6d) (w 0x20ac026824d070e 0x1574176829907de 0x124c1718541091a 0xc4c1e180110dce))) (q (q (w 0x2c0f581d3001e 0x193c32383a10062 0x2e32686490c8a 0x10cc1f980b507d9) (w 0x1ccc005400f8742 0x86405581fa8017 0x1bdc342800a8023 0x942018c4e30017)) (q (w 0x136018800b102e 0xc2403f83c504b1 0x634402874d0602 0x192c2dc838905c6) (w 0x191c322864d0b3e 0x1a9c24785f50c92 0x15ac29585690a66 0x7ac31b810300ff)))) (q (q (q (w 0xb5402c824903a6 0x13401885cd001a 0x18ec33787ee816b 0x35e31e863f0c72) (w 0x29c0a085150f71 0x35c08585db07c6 0x117c2b581110a56 0x83c121822b00d6)) (q (w 0x173402c800b016a 0x7ac03f406b8062 0x934127822b03a6 0xb54005804d00d6) (w 0x1ccc01885cd001a 0x17340238456801b 0x1ccc005800d0062 0xbd431b400b8d86))) (q (q (w 0x18f2006c6190c9a 0xc6332861f05ea 0xe5a023c417074d 0xab412984090df2) (w 0x2a026c2e705d2 0x132005c6850dee 0xe843f3404d8712 0x112433b85510b4e)) (q (w 0x3a424983070ce2 0xafc0d3840e80d7 0x29e0f284e680ff 0x2d630980a90c21) (w 0x16942d5849b0b2d 0x182c05a860e81af 0x168405485a6816b 0x2d40f285a50b56))))) (q (q (q (q (w 0x2c05ac0e90153 0x150c074c36d1012 0xc44150857c8203 0x18c05682330a0a) (w 0x126c30240638b9a 0x40e18a84f70be2 0x40c13887270659 0xdb4404800b07fe)) (q (w 0x7943ca41058b9a 0x183c33385fb0b4a 0x3a4080800b020a 0xa643eb828e820b) (w 0x40c060810d0622 0xffc1b6880900c6 0xce01c80330b9a 0xa041a0841f074d))) (q (q (w 0x1a0c3a4816d0622 0x16940f2850509da 0x183c33386530bf6 0xcc08240638b9a) (w 0x2024074810100c6 0xb02019c00b06da 0x40c0198007034e 0x2c1ff85cd00c6)) (q (w 0xdb440480e90202 0xce005806d0d86 0x2a61b680a900d5 0x2560d180950dfd) (w 0x1ac29b81b50911 0x169c2cb8413046e 0xc0c22486770ce6 0x1734054830705fa)))) (q (q (q (w 0x4ba074c36d0016 0x112433b85a30786 0x10bc216830705fa 0x1ac05485390aba) (w 0x3a2054c36d0926 0x2c054880b00da 0x84c41f40e98a86 0x1574216859701ae)) (q (w 0x1ac18381f10892 0xdb405a85cd0926 0x1ae00580a91016 0xcac1948039000d) (w 0x40c19882bb00fe 0xffc00580630e2a 0x3a42e6803300d6 0xce361800b00da))) (q (q (w 0xdc428287cf02f5 0x15740ff825f09f2 0x84c249848d09ca 0x19dc33985970dce) (w 0xbf418181f10892 0x2c0748033060e 0xec149403386da 0x124c2a885708073)) (q (w 0xb9c3cd86fe8077 0x180c20980638126 0xfba035c6130c22 0xa6c21781e30efe) (w 0x8dc3588123036a 0xbb4035817700ff 0x173418182fd05ea 0x1b7c249853909ca)))))))) (q (q (q (q (q (q (q (w 0x1cb427c40a98ad2 0x20441d683cb0abe 0x5dc1f983f11032 0xbd4176806a816b) (w 0xdc41ba80b480d7 0x173418182fd0152 0x1b7c03584930a72 0xc2035c00b0ad2)) (q (w 0x1ac413866300c6 0xcc1b685690dbe 0x612031c03b05da 0x18341d084130786) (w 0x1ae30586130c22 0x7fc32a882d043d 0xbf42148413056e 0xf0c29b40a98606))) (q (q (w 0x186c30e83a1016b 0x206405a865c81af 0x5ec420835a816b 0x20840e9823f06ee) (w 0xab405a84070322 0x2a406b809305ce 0xc0c17a82ed0f9e 0x15742a8853909ca)) (q (w 0x2a62b486df0926 0x7f433080930099 0x1ac05486590cd6 0xbb4005836d1016) (w 0x15742a8853905fa 0x14ac2b486df0926 0x6d43be404d8ad6 0xbf4079806a8153)))) (q (q (q (w 0x124c2ae85510a72 0x136005804d1016 0xb9c32d82ad0f45 0x198c018880b0126) (w 0x18c0268653104e 0xcc1b6803b05da 0x1fa026c5430077 0xbf4249853909ca)) (q (w 0x208a031c1770606 0xf0c0b1860d026e 0x12f435a811502e6 0x184c37381e7091a) (w 0x1fe42fb406b8c16 0x14e418a849b0896 0xffc24982370e2a 0x6ec005809900d6))) (q (q (w 0x2c04c806b01e6 0x13401d85cd0376 0x1ae32486c30066 0x120c08e80bb08f1) (w 0x144c0ff86cf063a 0xcdc353848d0a5a 0x18141d086e7004e 0x182c30985ed000e)) (q (w 0x9c0798062804f 0xb3c18182fd0b9a 0xaec1748253055a 0xbd430c809305ce) (w 0x13401d806b05da 0x9e361800b0066 0x13040ab827d010d 0x10b420f8453072a))))) (q (q (q (q (w 0x13942ae852b0852 0xc6c249856b01ce 0x194c18182fd0b9a 0x18e19b85fb0426) (w 0x10a422983b10721 0x15ac073855d0a56 0x202c32d831b0926 0x18bc109833700c6)) (q (w 0x183c33386530bf6 0xab415d8253004e 0x186404982e705d2 0xec03582ed05ea) (w 0x9e0058033009a 0x8da019c00b0c11 0x115c013403b841e 0x3cc2e680330076))) (q (q (w 0x167a013c6490066 0x77c3bf403383ca 0x3cc304403b83c6 0x9e3618026809b) (w 0x182a031c0f304c9 0x9c326406b81e6 0x21e1d281e880ff 0x1e3a03fc6f700fd)) (q (w 0x1cc3a740b58562 0x2ee185843880e7 0x35e09283dd0ea5 0xe241e1815d0aad) (w 0x193c41283a10cfe 0x1914323864b0c92 0x3a617685cd0c9a 0xcba080c35d0c51)))) (q (q (q (w 0xab439d4103858a 0x1d34201843104a6 0x158c29385450cf6 0xe2422e83550aba) (w 0xa2419441058742 0x1934082835a8213 0x192c323864f104a 0x4763228649022b)) (q (w 0x209432681050899 0x193c1e1864b08ba 0x1b5c290868a820b 0x192c32388250712) (w 0x20941e1867c824b 0xe8422e86470c9e 0xf0c2b38402825f 0x794091413d88ba))) (q (q (w 0x19140978648828f 0x19341f08124825f 0x3a432286490c9e 0x1cfc3d382ed06aa) (w 0x3a622a87b30da2 0x3a438382e10d25 0x1b2c1aa86d10702 0x203c3d3812e81d3)) (q (w 0x1b44176830b0c9a 0xd5414c8109024b 0x42636880e9054a 0x191c32283a10279) (w 0x193c325864d104a 0x1e9c08482ad0c92 0x1b4407482a50532 0xa6415281250872)))))) (q (q (q (q (q (w 0x115436880e9101e 0x1b2c41581010d96 0x41432240e98202 0xcc408e41058c8e) (w 0x1b4418580e90696 0x4263d987a7101e 0x4761ee825d0519 0x203c32484390209)) (q (w 0xd2c19887b3023a 0x1b441aa80e90212 0x203c08a41059056 0xcc432484390fca) (w 0x1b44152837f0696 0x1b2c415810501d2 0x10402840e98202 0x40611086ee80a3))) (q (q (w 0x1892082c1f30875 0x16cc30e861f0202 0x1de03480768213 0x15d208ac0e90925) (w 0x167a08ec0ef01ca 0x4962f180818102 0x1bba097c0e90d4d 0x3a4282413d8ee6)) (q (w 0x16c4070859682af 0x576075859281c3 0x1c520b6c0eb0b3d 0x4f4379417381d2) (w 0x5e60748758827b 0x126a0aec0e502b9 0x3942db418581d2 0x8e2031c0630c0e)))) (q (q (q (w 0x11bc326418d82ee 0x18ea0cfc637032b 0x17340a0816108de 0x3a42b241a383ee) (w 0x3860ae80e0834b 0x190a0d3c30d070d 0x15aa0e3c47d099a 0x3a413341e781d2)) (q (w 0x39607285b883d3 0x1c5a0f8c0f30c81 0x3a428e41f381d2 0x37607480dc83f7) (w 0xb7a0fec0e906f5 0x3a416d41ff81d2 0x8c607483208433 0x1a42119c0e90ce9))) (q (q (w 0x3a4354424181d2 0x92607486828487 0x15a212cc0e908bd 0x3a42b6425d81d2) (w 0x98e074873884bf 0x1a22132c0e90e45 0x3a4390426781d2 0x9ee07484b284e3)) (q (w 0x1caa144c0e90951 0x3a42af428b81d2 0xa760748736851b 0x1b9a152c0e90621) (w 0x3a404542af81d2 0xae607482b88117 0x2142058c0e90161 0x3a426342bb81d2))))) (q (q (q (q (w 0x5c60748170857f 0x3d2160c0e90f71 0x3a411b40f581d2 0xa160748284846f) (w 0xb8a02cc0e900b1 0x3a403742cb81d2 0x2e074800a80df 0x9a03fc0e900fd)) (q (w 0x3a41be402781d2 0x3a60748696859f 0x193a16dc3d30d71 0xfc216ec64908ce) (w 0x146c29c81fd050e 0x25c3e241fd8536 0xcc4377428786d6 0x111c09681628537))) (q (q (w 0xb7e08a855c82c7 0x45427242e188a6 0xbfe0a0826285c7 0xa6a180c277052d) (w 0x484057429b841e 0xc9a057c1cf039a 0xc1614a828f07b2 0x8c2183c2b103e5)) (q (w 0xd942d642318562 0x5a2184c3d308c6 0x11d432440398072 0x17320b4c3090c12) (w 0x4543c843098236 0x8ea188c1d30617 0x45429c42e385c6 0x3ac386431387e6)))) (q (q (q (w 0x95c0bf8048862b 0x48c11f80b70166 0x20c075831503fe 0x2de16f844e8093) (w 0xc2a12bc169025d 0x12b412e42df82ee 0xa611280288637 0x37218ec1230c3d)) (q (w 0x119c05b40dd814a 0x11d416f40b78786 0x18941a2810885bf 0x9e413641098b66) (w 0xbbc17984f884f3 0xb8610982e085df 0x181a179c4130515 0x664131432180da))) (q (q (w 0x113c168842084c7 0x4542ae821305c2 0x8a611488008647 0xba617487c700bd) (w 0x1b42ce80eb0641 0xc86251863880db 0x8620e2c1c50875 0x79c2848173092a)) (q (w 0xc9640985cc8433 0x8f2193c34b04ed 0x18da11ec60f0a1a 0x7bc4064329809a) (w 0x52c0ce432f8876 0x7ee23781fa8297 0x108a044c08908ad 0x37c0f5824f0302))))))) (q (q (q (q (q (q (w 0x9cc2a741198232 0x1e1410780e7104a 0xc5c23080ed0b3e 0x39e2e681190c9e) (w 0xcdc0b982f50671 0xa4432680e70c9e 0x177c31480898112 0x39e31b815b06ce)) (q (w 0x18dc0ad80890a45 0xa72044c0e7065e 0x39e03d81cd0322 0x177c31b819500b1) (w 0x17ca02cc0890b9a 0x2260b081a308de 0x73a08cc1ef0885 0x177c00541618aaa))) (q (q (w 0x1924236864c8017 0x1bdc00585df0303 0x39e07382648017 0x2e005836500b1) (w 0x19fa02cc1c5039d 0xbd42a9419585ea 0x16602c81ca8347 0x15402980210219)) (q (w 0x16c4071857c80ab 0x1404a40e3823a 0x1fe237807e812b 0x3d20e2c47303f9) (w 0x119c03740f581da 0x3a623680e880df 0x9a0f5c1690479 0x11dc167402788e6)))) (q (q (q (w 0x75623681d483fb 0x1fa007c465001d 0x11b4165407f884e 0x93e23282f2847b) (w 0x9a132c46b05c1 0xbd40fd4027884e 0xb2e10b87d883f7 0x88a167c22f01a5)) (q (w 0x2a617e83030152 0xac416c809b03fd 0x88e1e187f28137 0x192a0c7c3f5031d) (w 0x3bc2c04045808a 0x5dc1f842e18c0a 0x4d4096839285e7 0xa2e234828a85eb))) (q (q (w 0xcd630780ef0b15 0xcee30480ef0b09 0x1822036c00b00d9 0x6c0e4433d8016) (w 0x150c0818297040a 0x81609086f506d2 0xee415d83c30cb1 0xc2c0e98204852f)) (q (w 0x191c15d80ef04d6 0x5a42c2864b0c8a 0x5ac37a81370016 0x35c1f0812102ce) (w 0x9b2102c5430fb6 0x9f613e8159094e 0xe240b1821d0b75 0xbc096827d076e))))) (q (q (q (q (w 0x14d412c84bf057e 0x13a017c1b504be 0x9e4136858704fe 0x4ec28082f50266) (w 0x64420482b5090e 0x4dc1d98143040e 0x1b7c12f852d005e 0x83c18581b504ba)) (q (w 0xbe08e84cb034a 0x4ec10382b50985 0xe2415d82f5026e 0x97436f825f0a5a) (w 0x132c0218587009f 0x83c18581b5107a 0x20f408e802f034a 0x82a017c3170186))) (q (q (w 0x69408ec20f02a2 0xcaa096c00b02d2 0x1abc071834d058a 0x5a40dd802f025a) (w 0x35c12b84970012 0x2c19e82050b9a 0xfda017c3690a86 0xbc0b586ed0dd6)) (q (w 0xf8c19e82050b9a 0x203c19e82050b9a 0x18f401882a4805f 0x6fc0bc40318cca) (w 0x2c0b4863701e6 0x1e4a071c2a70532 0x3cc0bc871b0662 0x192431b864f0712)))) (q (q (q (w 0x14d432586450c8e 0xaa415380e304be 0x35c00581690532 0x38e1b48543101e) (w 0x1f0a026c00b0099 0x4b631e863b0642 0x4ce1a682c50195 0x4ee2a180c30c6e)) (q (w 0x4ec070802100a1 0x38c00580df009a 0x54a026c33d005e 0x73c12c85cd03a6) (w 0x4c14a83e107a6 0x5a401080170d6e 0xc542d040e18016 0xc542d1413b8c36))) (q (q (w 0xc542d341438c3a 0x1c6c32741538c42 0x4ec0a181530712 0x8dc107820b014a) (w 0x14d4097848f01ae 0x150c005816904be 0x4ee0e9816104d6 0x194c32d815f0575)) (q (w 0x9ac09d81eb0cc6 0x13ac05e81d302c2 0x5a42a180d704b2 0x374105413b8016) (w 0x7b411b820f01bb 0x6402c81cb0322 0x1b7c097848f00f6 0x2c0b480d704ba)))))) (q (q (q (q (q (w 0x74c0a8813b0a86 0x14408385cd017a 0x5a412c84eb01c2 0x79432640198016) (w 0xc2c0e980590b3e 0xf84090816702d6 0x41c00581690032 0x4ca00cc0e100a2)) (q (w 0x203c37b80190186 0xbc07183690a86 0x193a00cc04d067a 0x1914323864b0dae) (w 0x6440f6800d0c9a 0x5ac18581d30392 0x7400b801b00ae 0x2c0b4825d0dbe))) (q (q (w 0x16608e8236802f 0x1734106819103da 0x5c14a811d87c2 0x5a406b825d0dbe) (w 0x5e19785430016 0x35c12e86df0239 0x173208ec00b02d2 0xa5c325405980b2)) (q (w 0x16437a81370c8e 0x14d419e819103da 0x35c12e86df04be 0x722099c00b02d2) (w 0x7400d813303ea 0x3ec197811d052a 0x150c19e800b002e 0x30c081826b0dee)))) (q (q (q (w 0x38c1b48543101e 0x64026833d005e 0x196411085ba802f 0x65415b87f8803b) (w 0x424027865f0cc2 0x15742a88539025a 0x13e12f8535022a 0x18fc33583450201)) (q (w 0x582080c65d0b82 0x7200dc28f0036 0x1cf200ec1b5009e 0xc9c22a404f83a6) (w 0x2440098051021a 0x4e001800b039e 0x115418280590c91 0x4c00a805101be))) (q (q (w 0xf4c1f0801b0006 0x150c0638369052a 0xda40e9804f101e 0x14017833d01c6) (w 0x80c00e40138006 0x7b402c82370202 0x2440e6843b0322 0x5c0708051021a)) (q (w 0x1b7c009804d0032 0x45412e85cd0aba 0x13c14a83e107a6 0x5a40e9801b04d6) (w 0x150c40780090016 0xbc19e80e304c2 0x4e1b48003000a 0x2f42e683e1105d))))) (w 0x96418584eb02d6 0x5a402680170d82 0xc19e80130016 0x15800a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(5,1581239),(6,136354475982937),(7,62481180038146773838011431084240601135),(8,1414199006430904349),(9,8080637777421660119097),(10,9298145419128303181959),(18,13355909257),(19,594280740282788974263375110241),(20,869297544165040273),(22,6125438744705404038538038238920710),(23,542282421638252465639857930375),(24,74962256262186361208569888),(25,83571004416057),(27,1053945679448522926),(28,8781704143458973384875),(29,299614435835041842712264810553),(34,139103322161266),(35,299616854830509825973505589292),(36,3813863037900892635981432890296048629529903129),(42,554660008826812767482416300167),(47,123160269013145),(48,37782510950181813489213480),(49,123158188490785),(50,8117414157133615923340),(53,1035933474257379361),(54,123157584478241),(55,563013732679901276),(57,116010826260627),(59,14161215637),(60,65289927187904617761677448),(62,14899036262),(63,8486502173637977514081),(64,10200997911),(67,2434168958625181997713866424156184),(68,74962034901242087692312619),(69,4722848401019082522671),(71,842274297670213779),(74,8486470650642897944723),(77,103367400738063147178860569),(78,55617339931263982684405895),(79,869297544768987164),(80,279803768429039432424491483185),(81,65288783381669163635441798),(83,299615645461891771488432029721),(84,517249969361719402061986086023539039084584),(86,1080969473349263407),(87,6899911046515867697290),(88,38690238179429178918953002),(90,111829881547431942942285874),(91,563013732679901244),(93,16711950551),(98,8191345281055680061587),(100,16980386011),(101,1013430877135978650),(102,15503646895),(107,15503646855),(109,123709823656081),(110,10552384389707555143702),(113,542282422449927239622619881537),(114,10469515297),(115,55617339787097661344317466),(116,544997684231667760),(120,9664471073),(122,576514084724989977),(123,11806461196059701379097),(130,136902084051096),(135,222104838832168),(137,27179474962),(138,3383424),(140,136904298651801),(143,1842038771873669164),(145,11806425149669892284448),(146,12215058455),(147,130857387344046),(149,1035927981598785670),(151,3506304),(152,2434173912501107104681488659439663),(158,7708226831593123118503808989888592),(163,96718530190178666863132697),(165,15772115119),(167,139103321948188),(171,562985691509030944),(174,85772108046369),(178,132502896590993),(180,1572993),(182,10201079841),(184,38689205310399632579715104),(185,576514084792107040),(188,576514084792041504),(189,1842034374364004401),(192,16644964481),(194,4612194960923368480800),(198,96718788444595699669467183),(199,1071971073409818768),(205,14352084835742194417670),(206,15772016810),(207,16644833409),(208,34456525915544702910005266),(209,106390195037559124084260896),(210,576496490458251296),(211,8302034750498034417817),(220,63140926257734053179022696360545189960),(226,15200626076826045120544),(227,138554573062273),(234,7627097172625338603273428251639856),(236,136351656190009),(243,3440768),(244,544971292731113504),(248,1117015860943790113),(249,576511335945879578),(253,36574286124867380379582496),(254,36574175444400737622622240),(255,1540278906820018198),(266,11585118260682304167978),(268,4503237196296244689220336678600726),(269,297140974715045566830726447156),(271,13577348635934797389872),(273,13577366650333239771216),(276,139102919286941),(280,12765664862997775466522),(281,562985690770702365),(283,508942496047685664),(286,544997684231733304),(288,563016481593032760),(289,576491542320398358),(290,15772106926),(291,10469777441),(292,576527280542253112),(295,563016481593196636),(296,8929260061856649109678),(299,3506368),(300,3539072),(301,126457193283751),(302,3408000),(303,3473536),(305,4722884429266077171738),(306,563009333223759931),(307,576514084523606048),(311,1058469622188466321),(312,562985691509047338),(313,1949911),(314,8670969634721742692491),(317,576524531696156754),(322,4722884429816101527578),(323,118761685704839),(324,544999334170386520),(325,563013732344275036),(326,563016481593065532),(328,138555109933185),(333,14020520895449146466411),(334,576493741612089370),(343,28455182449),(345,108203104088588605979025455),(348,563012083009585200),(351,576487143736950822),(352,576493741612023834),(356,10201341985),(357,114852675792886373519155245),(358,14698602610),(359,623988277804297944960393756820),(361,13872496542763753201720),(363,1818670),(364,12618090910408166268998),(365,1974497),(366,16913399937),(367,508942495779250208),(368,981890281547448353),(369,576496490458316832),(370,139104932995265),(372,7969961822625740300438),(375,1837521980254511180),(377,111225898279994890608189487),(383,4722848400468722704410),(384,8634076145473402822794),(387,4722884447410435317786),(388,95664424280103),(389,576496490189815840),(392,833236304170188832),(393,576522881690370096),(394,1288077326546059289),(396,1396217601323360294),(397,576524531696025650),(398,792354168587414062539450212384),(399,1396214296614469687),(401,7545373322991838050063339166851124),(402,1843246),(404,15033958433),(407,136904231796919),(410,1080969473349779489),(412,1826902),(413,12886081569),(414,1499200),(428,16308977846),(429,114852565094406983399596124),(453,222109000056931),(463,16912490593),(468,1035943925054292115),(480,129206173687978),(501,16711606425),(509,16711688345),(514,119856431841327),(533,1020120928945452853645913292880),(544,16711614553),(573,2941243),(576,213308745809960),(578,222652312666118),(581,3449143),(582,3481969),(583,3514655),(584,3547451),(590,3383583),(599,1914089222441812010),(600,1949921),(603,218258695880776),(605,2941231),(606,3481903),(607,3547439),(608,11806479192865622130736),(610,8855491099955487432747),(613,133050571571247),(615,3547447),(616,3416411),(618,16174817425),(619,3416379),(622,2072637),(624,12618090910408166268953),(625,16980123835),(627,299615645461891771489036132384),(629,3547457),(636,224306009833544),(643,3383639),(644,3449175),(645,3514711),(648,576509136654090295),(652,563003285842821152),(655,12618090910408166268950),(657,1826906),(658,16308920467),(660,13651153631026661179442),(661,3449191),(665,3416427),(666,3481963),(673,16308986039),(676,3449203),(679,16309240022),(681,12987084341976047943712),(685,9298212957725321977899),(700,2039865),(739,15772475562),(741,117659422294102),(823,9150621011627119288416),(828,1288079525166710806),(829,3449209),(831,13872496542763753201752),(842,130856313766023),(845,129205167055014),(846,11142297321521979711530),(848,828762948495417479),(855,123158188392481),(858,13577348635934796931113),(861,3542153209056254820368),(862,3514721),(864,1974491),(870,120960977617035),(871,13208413754460270542886),(877,1094477526070509718),(878,4169198374780171288594),(879,3416435),(887,14020088508102268911676),(890,11745444006),(891,1974494),(894,8855509117656760631440),(895,8486326530506415587462),(905,13577312604388663763017),(908,106113609965617),(909,13356005721448725102666),(918,1842040971433844776),(919,869297544769020057),(921,1925342),(926,109413756493959),(930,16175161566),(931,13624279181),(933,1925335),(934,13208413754460270772294),(936,15772475614),(939,1558296054712582203),(941,1396163716999209010),(942,869297544366366874),(944,101167352135815),(946,1925345),(948,264944558653512676857186967592),(955,8966099522201903882386),(957,106115489857593),(960,1558314196654506013),(961,103366643630131),(963,8929224050653963935942),(966,15973802055),(974,1094477526137757831),(976,11806479192865622065184),(979,1892567),(980,1892571),(984,1013431976714305681),(985,1974480),(986,130857387352199),(991,37783396502006285545832488),(995,1013428126947156118),(1005,1058448729051619463),(1006,8634085135073625366571),(1007,1507448),(1008,1396163716999208998),(1009,11437499272096421175334),(1010,1761382),(1014,1062225701984066208323351543830),(1015,13208386729564038815782),(1019,824256600088977543),(1020,111225640025577860217970735),(1025,8191345281055680061597),(1027,1121502422637977753),(1028,1117015867252736089),(1029,15772401839),(1030,136904231796888),(1031,1925339),(1033,1843375),(1034,1761455),(1040,968375087236792473),(1042,138555110080629),(1049,11437499272096421175318),(1050,109412398870107956040917039),(1051,123709622001750),(1052,72543223887199210361200780),(1053,1035911484024561697),(1056,1837537373954220104),(1057,837770698042949747),(1060,123709554950289),(1067,1425425),(1069,1179695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1777329,get4 s1777329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1777329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc2c0b5804100a9 0xcf4071801300c6 0x8a400581690006 0xbc00a80c9002a) (w 0x7ea009c0050006 0x193441280f9066e 0x161431486370c9e 0x5e00586ae802b)) (q (w 0x161c2c883a103a9 0x167a00cc0ef0b1e 0x5a40f7883b0092 0x6200dc1d30016) (w 0xb84158801b08ae 0x192c11c820f066a 0x13ac29c85510c32 0x454185848f0a16))) (q (q (w 0x5a4056812f04b2 0x4c2a1833d0016 0x1bf200cc1d301ae 0x642e683e10242) (w 0x1cf418040198016 0x6400980030fb6 0x162200ec5cb0037 0x10140218587016a)) (q (w 0x97436f85cd003a 0x35c00581690036 0x6c2e684cb0026 0x6443b0401b8a86) (w 0x6639980190036 0x6e09782670fd9 0x18e200cc6f70031 0x7630d86570346)))) (q (q (q (w 0x16042b980f50b05 0x2c0b488570afe 0xd94197402f80be 0xd9401740498032) (w 0x63a017c0130032 0x2c0b4801b0532 0x1ec40484610f3a 0x5ac00581690622)) (q (w 0x6c0fa80ae8037 0x4840b380030016 0x115c00a401b88c2 0x1b6c10081d30c32) (w 0x6c04887f70d42 0xbc09086f50242 0x5c009833d0092 0x18f200ac01906ca))) (q (q (w 0x167200bc64109ce 0xc431c8641014e 0xa9c036880904ce 0x2c0b482990552) (w 0x662e68015067a 0x19042ce81e5002d 0x5541688046802f 0x3dc18584350cc6)) (q (w 0x13ac0f28437014e 0xa0408a855104b2 0x18ca00dc26702e6 0xcf400d862301ea) (w 0x6e009800b02d2 0x1fe40fe829f0075 0x16a42d28333046e 0x5cc140801b0b36))))) (q (q (q (q (w 0x14e419e801704ce 0x4c0058169022a 0x7f200bc80900da 0x194c31c85a103ca) (w 0x1b440480170cae 0x51c2d04017867a 0x192200dc6570ca6 0x964275801b014e)) (q (w 0xbe19e800b02d2 0x19a431984e10b51 0x105435d403b8c46 0x1fe433f82550506) (w 0x11e16c817701d2 0x166c2cc85a70b4a 0x142c025803b005e 0x4542a8853904ae))) (q (q (w 0x6c00a801706da 0x5a4009825909d6 0x1aea017c33d0016 0x5dc07487f90506) (w 0x16642d282f905e2 0xbec0f2831c8093 0xe3c204404d8092 0xac059802d0002)) (q (w 0xc540da81e10136 0xac40bb82370246 0x19a431985a90cca 0x6c017804d0c46) (w 0x7dc19e80090376 0x95c285848f0096 0x14e412c84bf09d6 0x5a412e86df022a)))) (q (q (q (w 0x5c1b680130016 0x3ac2d44001802a 0x169402480468037 0x20ec00d80eb0b36) (w 0xdb400086190c96 0x142c29c8551002e 0x2c0b48257022a 0x173400a804b067a)) (q (w 0x643d980130a86 0xf4c15483f48003 0x62c02b4017802a 0x6e15381070033) (w 0x6600580210031 0xae00580170315 0xac02980030081 0x8400b801901f6))) (q (q (w 0x21a001c001002a 0x48c0748313036a 0x740188177046e 0x13ac12b86bd0376) (w 0x66005816904b2 0xc4c074806b0cdd 0x760f8816902ee 0x7600e80f30c79)) (q (w 0x6411b815905e5 0xc14c801d0062 0x5c08a85390036 0x5a400080990042) (w 0x173400a833d0016 0x83c24780dc8003 0x2001c23704ae 0xcc01d400181ae)))))) (q (q (q (q (q (w 0xcf403688090616 0x4bc285816702d6 0x4841f0800b02d2 0xe200bc0130002) (w 0x1bd400cc2a706ca 0x6e1f081210d36 0x1400d8777002d 0x1600080150026)) (q (w 0xb6200bc3e10031 0x18643258629001a 0x1b6c00f8253002e 0x142c00280910042) (w 0x48437a869b025e 0x4c00581690002 0x161f58001802a 0x142c21c82ed09c1))) (q (q (w 0x167c2a1864b04ae 0x4c00586190c52 0xba2002c0050002 0x1fc31b401384b6) (w 0x28c03c836b01fe 0x5240b2864d0046 0x24c0e78121015e 0x5604981cf0026)) (q (w 0x99200bc0e50c11 0x660ab817907ce 0xf343df811f0491 0x1a74089838a8037) (w 0x5bc36e401d8282 0xc8a00ec835003a 0x9c40bd84010a9a 0x14d41e18215076e)))) (q (q (q (w 0x2dc12c8491055e 0x86c1f7401f8426 0xedc138801f0802 0xabc29a848d042a) (w 0x2dc16882590922 0xf0c13282810426 0x7c1348768803f 0xae41f781d70502)) (q (w 0x13ac157848d0982 0x84c05b82d104b2 0x1d7200fc3c304ca 0x83c3bd40238186) (w 0x2dc0db82e28057 0x82a016c17b0e5a 0x9ac09b832d0536 0xbe1e1871b076e))) (q (q (w 0x1732018c413016d 0x504058403987aa 0x64c0cb801c8077 0xec25f85350332) (w 0x192a00ec25904be 0x11cc3ee403b8822 0x173404482e5098a 0x163c172858a808f)) (q (w 0x10c2c1846f08e6 0x17cc234855a8093 0x5040ad8169008e 0x5042fa40478c8e) (w 0x12e0b484e30c8e 0x12e02582db05b9 0x1362c884670b15 0xb94027c39f0c6d))))) (q (q (q (q (w 0x138c148405182d2 0x71a02ac16900a2 0x12c023805509c6 0x10c026404782d2) (w 0x164423485828097 0x1a7425d82b2809b 0x15e139861880ab 0x13c0c3804902d1)) (q (w 0x115c16e82db02d2 0x42c16d804a809f 0x1354026404b82d2 0x71c026c1690086) (w 0x5a4027824d0096 0x14940d5404b88ae 0xb74027c2270352 0xb6c02581690016))) (q (q (w 0x5a4172819e80b3 0x13602c804d00b2 0x5a4005804f038d 0x12e0258059009a) (w 0x122c34e87190fc5 0x7e426d84d9097a 0x13608d81690332 0x192a027c0510521)) (q (w 0xb6c0274051881a 0xb6c0b48049009f 0x7e2024c16909aa 0x1660cc87ef08f6) (w 0x13c17282db033d 0x11cc31b404f82d2 0x42c42d40638c92 0x83c026406b82d2)))) (q (q (q (w 0x192c1ee864508ae 0x138c2fa85e3081a 0x12c02381690016 0x18c02482dd00d6) (w 0x15e4098404d8092 0x12e429983b707ca 0x109c34e838900aa 0x5a400585e280ab)) (q (w 0x1b6024806280d7 0x46c02a83e900b1 0x191c32485f50c8a 0x89c1078049008e) (w 0x49c035816908ae 0x1340ad81690016 0x1240c0804b00a2 0x119c32440478c9e))) (q (q (w 0x1b43b28049008e 0x192a023c063064a 0x13c023404986b2 0x133c025c259008f) (w 0x13e04981f4809b 0x9ea02ac0470319 0x16602382b10826 0x8fa031c3ff035d)) (q (w 0x11c11c406b808e 0x1e61ff81ac80db 0x154a03fc3ff058d 0x11c21b4087808e) (w 0x24602384308113 0xb1204cc0470865 0x11c1f8409b87fe 0x29e02383ee8147))))))) (q (q (q (q (q (q (w 0x5ca056c0470475 0x11c12140af808e 0x2ce02385108163 0x45205ac3ff0f0d) (w 0x11c0f340bd808e 0x35e023825c818f 0x97a06ec047025d 0x11c0dc40e1808e)) (q (w 0x3962a7864a81c7 0x9ea079c04704cd 0x150c32540f5808e 0x3e6023817881ef) (w 0xa72080c3ff1049 0x11c0454103808e 0x42602381a48117 0x5c2086c047057d))) (q (q (w 0x11c1604113808e 0x4760238284822b 0x7ca090c3ff04a1 0x11c1834123808e) (w 0x4be023830a825b 0x862098c04704c5 0x11c0734133808e 0x4ee023831a81cf)) (q (w 0xb8a0a0c0470595 0x11c17f4143808e 0x660238018828f 0xbca00fc047003d) (w 0x11c00d4149808e 0xb6023802c8037 0x157200ec0470039 0xe242574047817a)))) (q (q (q (w 0x2f4272415181c2 0x5561d087ee82a7 0x51a050c29f0141 0x142406341478332) (w 0x54c03641578a3e 0xa7c21680e282a7 0x157407c828b015e 0x4d403040e3817a)) (q (w 0x38c051826900c3 0x42409781c5014e 0x4ea071c0bd0a72 0x6cc0d040f98562) (w 0x16e0de81c100b6 0x51a09ac2470c6d 0x51e2fa86470172 0x824069806700f1))) (q (q (w 0x1e6018864e80cf 0x18a2023c0470ddd 0xf0c0a8415982ae 0x8440a7864e82a3) (w 0x8b20a7c20f0426 0x57e22b845506a2 0x192427281d300a9 0xf5c05e85cd0242)) (q (w 0x15630483db079e 0x16120a9c1d302a5 0x5ac0ba83fd0556 0x17d20b0c1770c92) (w 0x141c33c851f01ee 0x56407b4163893a 0x1394056814f0bea 0x1864075808302c6))))) (q (q (q (q (w 0x2ec2cf82ed03a6 0x182408c84390876 0xe3404440ad8c52 0x6440e7840903a6) (w 0x1ec16c86ff0252 0xac4326800102ae 0x142433d861901ee 0x632280c70a92)) (q (w 0x12dc28180430545 0x192410f80e90506 0x4a61b686470e8a 0x10b422b820f00d9) (w 0xe2402c80f50c9e 0x417882f90252 0x139440985cd02c2 0xac407080bd091a))) (q (q (w 0x18a430480f706ca 0x186432280ad0c9a 0x1b40e981208003 0x2f4272815b02c2) (w 0x1b630485f5029e 0xe2402c84550c9d 0x1b42e683c10c8e 0x4dc198823104d6)) (q (w 0x35c08a812d09a2 0x2e4304814f0c8a 0xb3a02cc6190bea 0x1c42dc833101fe) (w 0xb0c03487810246 0xec327859f055a 0x123c0c88045062a 0x374081805909a2)))) (q (q (q (w 0x17d40a780b901ae 0x18a430486190002 0x142000c0ad0c9a 0xee05c81030322) (w 0x1540af80790c8d 0x15630485f5029e 0x444421804f03a1 0x1541df864702aa)) (q (w 0x31c29582db0c92 0x193401d81030322 0x53c3228115026e 0xee2fa80b90c12) (w 0x18a2027c0310c8d 0xee00080ad0076 0xc3412d81f5039d 0x1561b182e705d6))) (q (q (w 0x167c0a680eb0005 0x1ec04b8093000e 0x173404a807f00aa 0x405686090296) (w 0x222001c03b01ee 0x2d4176830d0066 0x191c1c4874d04a6 0x193430483a10006)) (q (w 0x19ec0008363015a 0xec07b80c70a56 0xe41fb40038c8a 0xce304816b02c2) (w 0xcec2cf82ab034d 0xd8c30480df01d6 0x167c18680148073 0xe403581d303ca)))))) (q (q (q (q (q (w 0x13ac00186490066 0x1934000803b0096 0x622000c609015a 0xf441fa83f70556) (w 0x1734153885a8007 0x41c0124015819a 0x960c5883900a6 0x9401a85c704ed)) (q (w 0x4dc02182930b0a 0xe6c1cc8111021a 0xc00a836507ba 0x406685cd02c2) (w 0xf7409340018c12 0x74c21f81d8802b 0x2cc24582ed0fc2 0x18642f18609018e))) (q (q (w 0xe6c08880010f4e 0x1e34000801507be 0x96000801507be 0x70403d87c70249) (w 0x178c30480bb03b2 0x74c21d81d8806b 0x41418784388077 0x96012864480a7)) (q (w 0x1824019803903d1 0xe6029864d0bc6 0xe432486cf0049 0xd412980c70a56) (w 0xec02687e10c32 0x178c029864d0c12 0x46c16b40258002 0x7fc129839d0c8a)))) (q (q (q (w 0x142408883650562 0x1864046862901ca 0x9400085e3018e 0x1f9440a8308806b) (w 0xd401280010bc6 0x17d40a781428003 0x208415e8062804b 0x794198859f0196)) (q (w 0x19340a1828d03a6 0x17d40a782cd0176 0x4064864f0c12 0x2940e980e6806b) (w 0x17d40a780350286 0x52c02740358c12 0x58401985cd0c92 0x2ec32686090212))) (q (q (w 0xb3401a80c90c9e 0x64409d404d8002 0x30c4018209055a 0x83c11085b9069a) (w 0x3243278101009a 0x2ec1b08609006a 0x1f9201ac001059a 0x31c324867b05a6)) (q (w 0x182401d864d0072 0xd406480bb0202 0x9201ac001059a 0x9630481bb0076) (w 0x2c201cc1430c11 0x16e4061808d0f06 0x193c01c820f0442 0x6ec01d80250192))))) (q (q (q (q (w 0xd430c80010c12 0x1924061802e804b 0x88401985330b72 0x50c09780d70aba) (w 0x19143238389017a 0xd8430480cd0296 0x3dc00080c90c9e 0x4ba017c0250bc6)) (q (w 0x182401785cd02c2 0xe6039809a805f 0x1361b0834d1005 0x3143668005000d) (w 0x8ca002c0f70072 0x324327860902c2 0x74c01c804d0b72 0x942f180f7005e))) (q (q (w 0x1922027c001006a 0x191c02381090066 0xcc402785cd0296 0x1342dc8221000a) (w 0x193c01781d30072 0xd8430480f70192 0x942f180350002 0x5541378646800b)) (q (w 0x4440bf85850fbe 0x14ac01988430c92 0x50c063810903a6 0x178c00080cd0c8a) (w 0x18242fa814f004a 0x584084402f800a 0x17d40a7802f0b9a 0x422017c609000a)))) (q (q (q (w 0x1430485f5029e 0xa0420e83468073 0x88c02380b70a2e 0xe84323801102f6) (w 0x4dc3ef819d03be 0x9c40e984d7091a 0x19140a180d701c2 0xcc2e68649019a)) (q (w 0x193c0c8803902c2 0x53c017804500a2 0x942f180050bea 0xc5c1b68609006a) (w 0x3640e040058002 0x122c00a86450236 0x142f1803b018e 0x4630488130b9a))) (q (q (w 0xc34049801303a1 0xea4294809b0322 0x1d1a009c2ad01ee 0xcb400280df0f62) (w 0x342012c00106c2 0xbe06f815d00ee 0x5c009822f01a9 0x182401781190c9a)) (q (w 0x324327800501be 0x406580250002 0x31c2a480111026 0x74c010809c8027) (w 0x1c07584c10b3e 0xfc06180bf0bea 0x8606f8041019e 0x4e4240819b00a1)))))))) (q (q (q (q (q (q (w 0x6c40f18191027e 0x130408181150012 0x2fc2fa8007029e 0x584064864f0186) (w 0x18243268017014a 0x204c2e680050002 0x8ba004c0bd09ca 0x4640ae80650186)) (q (w 0x1406f80210012 0x58400080c90c9e 0x4430488130b9a 0x5a004c0bd09ca) (w 0x400980090182 0x5c0024009800a 0x4c1a680088027 0xa6415c40098002))) (q (q (w 0x1ed41eb83850c8e 0x54c04740178c92 0x1d406982cf041e 0x167c00b8007017e) (w 0x1406f836101d6 0x17340b080c90c9e 0x44009834d0c12 0x204c00480030002)) (q (w 0x8bc01880f6800f 0x161401e80d5041e 0x191c08c864d01de 0x1824060827502da) (w 0x193c00280df06c2 0x4009834d0192 0x240018649000e 0x8b2000c8130022)))) (q (q (q (w 0xca428c4003869e 0x431b83f50532 0x193c360862907a6 0x18241948108800b) (w 0xfdc0b580078002 0x1600284dd07a6 0xe22b800308a9 0x44a004c0010651)) (q (w 0x15c22a83310652 0x431b80030c52 0x5dc00340038bea 0x192430480078b9a) (w 0xf8422b820f000a 0x1c4c42040038006 0x431b83c3005a 0x14324860902fa))) (q (q (w 0x4440786468023 0x643d083370c52 0x17d400086370c12 0xc32780050c92) (w 0x139429c80118652 0x4e0008645017a 0x42e683290309 0x193c0028649002f)) (q (w 0x662fa86090006 0x12c267803b0379 0xf5c1cd81110c12 0x3342f181990bc6) (w 0x6600985f50032 0x2840e98441010d 0x66400f81bd0012 0x3341cd85e30222))))) (q (q (q (q (w 0x37435e801307be 0x106c1a080310c9a 0x11c02584cf016e 0x182410980190c8e) (w 0x18dc00286490bea 0x1c001864f0002 0x193c10980050c92 0x1e2fa86090006)) (q (w 0x173406680110c89 0x12402881910116 0x405e84e50a72 0x1824001864f0426) (w 0x5a008c0070bea 0x9c409b83bf07b6 0x4432380510322 0x193c0028649000e))) (q (q (w 0xe2fa86090006 0x19340ec8287004d 0xbb419c843f0f4e 0xb540008637015e) (w 0x2430482df03a6 0x1432488150b9a 0x29c14f8060800f 0x431b844b0292)) (q (w 0x182416f823702ee 0x173405e85390012 0x1c0028649102a 0x4422d864e8023) (w 0x8dc10780070662 0x182400488150b9a 0x3ca003c0050c92 0x6dc050817b05de)))) (q (q (q (w 0x192430481430212 0xd0c1a080070c32 0x1400086370c9e 0x2dc194833108aa) (w 0x14324814b0c8e 0xcc422a864f0006 0xca411b40118002 0x192430480110b9a)) (q (w 0x28a008c001000a 0x4ca009c2a102fe 0x186417b808306d2 0x16e400480c3000e) (w 0x193c19b8629068a 0xcc4000863708aa 0xcdc29140178006 0x115400086370c9e))) (q (q (w 0x8d418f40198662 0x3dc07180510bc6 0x1d400c88030136 0x5c2cf80fb01a6) (w 0x112c00480130b0a 0x14e42678011041e 0x16e406180bd0096 0x193c19b83450c52)) (q (w 0x18dc304833108aa 0xc00286490002 0x32001c0070c32 0x1c00082ed0872) (w 0xc0008637015e 0x472000c0010652 0x2c2f180490156 0x16e410784e30bea)))))) (q (q (q (q (q (w 0xe00084570456 0x1024087805d0909 0xe2420d8217028a 0x664037804702a2) (w 0x1524000800b0bc6 0x5bc02d4005818e 0x1ad408d842d043e 0x173403783c306b6)) (q (w 0x118c39983e10c8e 0x193400687e506d6 0x178c05782ed0872 0xc327836d0016) (w 0x157429c800103ee 0x1e02584cf017a 0xdd409e80e900f9 0x37c001864f0002))) (q (q (w 0x1f9407240098c9a 0x19340048241047a 0x17c40381d302d6 0xa42cf824b049a) (w 0xdb409a80ed044a 0x2f42ae85390002 0xcdc00380df062e 0x1c07880030c9e)) (q (w 0x26001864f066e 0x191427c811f001d 0x1d441e583cd0b9a 0xd9c323824f1016) (w 0xbf4181813d059a 0x2c2f18375001a 0xc327836d0002 0x11a007c64d01be)))) (q (q (q (w 0x1914323823d0056 0x3c1b487a90e66 0x4001864f0c9a 0x2f42ae85510a72) (w 0x3e06f80090c52 0x28a008c3fb0001 0x934420816b0036 0x10ac11283ad0756)) (q (w 0xd141b883730b72 0xb24008864d001e 0x193c00585e301be 0x2f429c80010006) (w 0xb343ad8618801f 0x3f4397806703a6 0x644061800b0bc6 0x4e00082250046))) (q (q (w 0x2c40e981dd0fbd 0x644009859f024a 0xcc41a285b90046 0x24314800f000e) (w 0x2c2f1804b099e 0x1924001864f0002 0x21408b8004800f 0x167c3f288330fc6)) (q (w 0x10ec008880d03a6 0x178c19b806f0202 0x1242fa864f06da 0x1924001804b099e) (w 0x16000800b000e 0x1f941c4883505ad 0x193c15785350092 0x1c32480030bea))))) (q (q (q (q (w 0x18a41b480010016 0x444064005800a 0x47c1d588408013 0x9041ad81410122) (w 0x24326800d0202 0xc327836d0bc6 0x17d405e855d0aa2 0x2c00380490c92)) (q (w 0x22002c0050002 0x14323836d0e96 0x2640ed80a88013 0xa2412785510aba) (w 0x178c3f280bd0742 0x24080864d0c92 0x400580070092 0x191c4078629066e))) (q (q (w 0x36001864f000a 0x18a400680f90c31 0x17d42f18199101e 0x2408080050c8e) (w 0x2c00380490006 0x60c42b40038002 0xf4c26a83f70b0a 0x18da001c0010006)) (q (w 0x92a002c0030962 0x11c10780370632 0x161406d810b0662 0x7426785f50086) (w 0xf74322811b0096 0x2c2f1815b000a 0xb6c40786470c92 0xb5c00186370002)))) (q (q (q (w 0x16001863706ca 0x93c2cf833f013d 0x178c0e987df03ba 0x18da003c0010016) (w 0x52004c0031026 0x142006c0010016 0x70c0e08191000e 0x1e000800b0bc6)) (q (w 0x1c040808d106d 0x10c2c2810b1092 0x17d400686450236 0x12c2e684cf003a) (w 0x2c2f183c30012 0x18dc00082db0c92 0x1600286290006 0x191c00187650c6d))) (q (q (w 0x202c1224005800a 0xc31b84e306ca 0x2c02440078002 0x1a52004c00109c6) (w 0x18643d3812b07c2 0xcc43ab812d04d6 0x1734107813708b6 0x240a3811d0262)) (q (w 0x2e400380d709a2 0x138c06485f50c52 0x2c2f180050c9e 0x186370002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h95 h103 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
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
  have u39 := (R u103 Z1958 103)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u114 (R Z3974 u79 79) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u97 := (R u114 Z4090 114)
  have good : Claims4 f s1777329 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1478,Z2921,Z4064⟩,⟨(R u15 Z518 15),(R u34 Z1916 34),Z3323,(R u15 Z518 15)⟩,⟨Z817,Z2239,Z3670,Z817⟩,⟨Z1216,(R Z2482 u128 128),Z3908,Z1216⟩⟩,⟨⟨Z172,Z1516,(R Z2989 u50 50),Z4121⟩,⟨Z615,Z2031,Z3463,Z615⟩,⟨Z960,(R Z2302 u61 61),Z3763,Z960⟩,⟨(R Z1260 u17 17),Z2652,Z3934,(R Z1260 u17 17)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z1643,(R (R (R Z3122 u116 116) u123 123) u128 128),Z4139⟩,⟨Z653,Z2109,Z3553,Z653⟩,⟨Z1038,Z2341,Z3830,Z1038⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2752 u113 113) u125 125),Z3958,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u103 Z1791 103),(R u127 Z3260 127),Z4161⟩,⟨(R u15 Z778 15),Z2198,Z3602,(R u15 Z778 15)⟩,⟨(R u7 Z1135 7),(R u127 Z2411 127),Z3875,(R u7 Z1135 7)⟩,⟨Z1411,(R u127 (R u103 Z2852 103) 127),Z4041,Z1411⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1496 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R u114 Z4072 114)⟩,⟨(R u15 Z524 15),(R u103 Z1985 103),Z3328,(R u15 Z524 15)⟩,⟨Z822,Z2243,Z3719,Z822⟩,⟨(R (R Z1229 u84 84) u86 86),Z2499,Z3913,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1536,Z3085,(R u114 Z4126 114)⟩,⟨(R u15 Z620 15),(R u103 Z2047 103),Z3489,(R u15 Z620 15)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2323 u125 125),Z3786,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2656,Z3938,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R (R Z1654 u95 95) u128 128),Z3196,(R u114 Z4146 114)⟩,⟨Z681,(R u34 Z2119 34),Z3575,Z681⟩,⟨Z1063,Z2354,Z3837,Z1063⟩,⟨(R Z1388 u95 95),Z2762,Z4019,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1811 34),(R u63 Z3267 63),Z4165⟩,⟨(R u15 Z782 15),(R Z2221 u123 123),Z3618,(R u15 Z782 15)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u127 (R u103 Z2422 103) 127),Z3882,(R (R Z1181 u71 71) u95 95)⟩,⟨Z1418,Z2877,Z4048,Z1418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1503,(R (R (R Z2964 u113 113) u123 123) u125 125),Z4076⟩,⟨Z546,(R u103 (R Z2007 u71 71) 103),Z3339,Z546⟩,⟨Z917,(R (R Z2271 u100 100) u106 106),Z3735,Z917⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z3917,Z1235⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1551 u86 86) u90 90),(R Z3092 u59 59),Z4130⟩,⟨(R u15 Z630 15),Z2076,Z3496,(R u15 Z630 15)⟩,⟨(R u18 Z983 18),Z2329,Z3801,(R u18 Z983 18)⟩,⟨(R u18 Z1290 18),Z2706,Z3946,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z401 u71 71),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3200 u61 61),Z4153⟩,⟨Z719,(R u34 Z2134 34),Z3582,Z719⟩,⟨(R (R Z1072 u81 81) u86 86),Z2371,Z3858,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z2837 127),Z4029,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u103 Z1893 103),(R u63 Z3271 63),(R u65 Z450 65)⟩,⟨(R u15 Z786 15),Z2226,Z3633,(R u15 Z786 15)⟩,⟨Z1187,Z2448,Z3886,Z1187⟩,⟨Z1439,(R Z2883 u55 55),Z4055,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1510,Z2971,(R u114 Z4117 114)⟩,⟨Z565,Z2011,Z3445,Z565⟩,⟨Z934,Z2283,Z3756,Z934⟩,⟨Z1248,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3929,Z1248⟩⟩,⟨⟨(R u65 Z238 65),(R Z1628 u31 31),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z4135⟩,⟨(R u15 Z634 15),(R Z2088 u33 33),Z3538,(R u15 Z634 15)⟩,⟨Z1025,Z2333,Z3826,Z1025⟩,⟨(R u18 Z1306 18),(R (R Z2724 u55 55) u61 61),(R u114 Z3954 114),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1768 u33 33) u39 39),(R (R (R Z3226 u122 122) u125 125) u128 128),Z4157⟩,⟨(R u15 (R u7 Z729 7) 15),(R Z2191 u59 59),Z3593,(R u15 (R u7 Z729 7) 15)⟩,⟨(R u18 Z1094 18),(R u63 (R u15 Z2392 15) 63),Z3866,(R u18 Z1094 18)⟩,⟨Z1401,(R u127 (R u103 Z2846 103) 127),Z4033,Z1401⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R u34 Z1906 34),Z3317,(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z797,Z2231,Z3641,Z797⟩,⟨Z1192,Z2458,Z3901,Z1192⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2909 u118 118) u128 128),Z4060,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1479,(R (R Z2933 u59 59) u61 61),Z4068⟩,⟨(R u15 Z519 15),(R u34 Z1917 34),Z3324,(R u15 Z519 15)⟩,⟨Z819,Z2240,Z3691,Z819⟩,⟨Z1217,(R Z2484 u128 128),Z3909,Z1217⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z1525,(R Z2990 u50 50),Z4122⟩,⟨Z616,(R Z2033 u39 39),Z3465,Z616⟩,⟨Z961,Z2307,Z3764,Z961⟩,⟨Z1273,Z2653,Z3935,Z1273⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1644,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4140⟩,⟨Z654,(R (R Z2112 u97 97) u106 106),Z3559,Z654⟩,⟨Z1039,Z2343,Z3831,Z1039⟩,⟨(R (R Z1367 u31 31) u59 59),Z2755,Z3959,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1800 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4162⟩,⟨(R u15 Z779 15),Z2200,Z3613,(R u15 Z779 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u127 Z2414 127),Z3876,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1412,Z2859,(R u114 Z4043 114),Z1412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1497 u95 95) u125 125),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125),Z4073⟩,⟨(R u15 Z529 15),(R u103 Z1990 103),Z3333,(R u15 Z529 15)⟩,⟨Z823,Z2255,Z3722,Z823⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3914,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1542,Z3086,Z4127⟩,⟨(R u15 Z621 15),Z2057,Z3491,(R u15 Z621 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2325 u125 125),Z3787,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2664,Z3939,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z353,(R (R Z1655 u95 95) u128 128),Z3197,(R u114 Z4148 114)⟩,⟨Z694,(R u34 Z2122 34),Z3577,Z694⟩,⟨Z1064,Z2358,Z3848,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z2767,Z4023,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1852,(R u63 Z3268 63),Z4166⟩,⟨(R u15 Z783 15),(R Z2222 u123 123),Z3619,(R u15 Z783 15)⟩,⟨Z1182,(R u127 (R u103 Z2425 103) 127),Z3883,Z1182⟩,⟨Z1426,Z2878,Z4049,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1504,Z2966,Z4078⟩,⟨Z548,(R u103 (R Z2008 u71 71) 103),Z3341,Z548⟩,⟨Z922,(R (R Z2273 u100 100) u106 106),Z3739,Z922⟩,⟨Z1236,(R (R Z2616 u55 55) u59 59),Z3918,Z1236⟩⟩,⟨⟨(R u65 Z225 65),Z1606,(R Z3093 u59 59),Z4131⟩,⟨(R u15 Z631 15),Z2077,Z3498,(R u15 Z631 15)⟩,⟨(R u18 Z984 18),Z2330,Z3803,(R u18 Z984 18)⟩,⟨(R u18 Z1297 18),Z2719,Z3950,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z402 u71 71),Z1746,(R Z3201 u61 61),Z4154⟩,⟨Z720,(R u34 Z2137 34),Z3585,Z720⟩,⟨(R u18 Z1081 18),(R (R Z2377 u102 102) u106 106),Z3860,(R u18 Z1081 18)⟩,⟨Z1394,(R u127 (R u103 Z2840 103) 127),Z4030,Z1394⟩⟩,⟨⟨(R u65 Z452 65),(R u103 Z1894 103),(R u63 Z3272 63),(R u65 Z452 65)⟩,⟨(R u15 Z787 15),Z2228,Z3635,(R u15 Z787 15)⟩,⟨Z1189,Z2450,Z3895,Z1189⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z2884 u55 55),Z4056,(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1513,Z2972,Z4118⟩,⟨Z575,Z2025,Z3456,Z575⟩,⟨Z935,(R Z2297 u61 61),Z3758,Z935⟩,⟨Z1254,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3930,Z1254⟩⟩,⟨⟨(R u65 Z239 65),(R Z1629 u31 31),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z4136⟩,⟨Z637,Z2102,Z3539,Z637⟩,⟨Z1027,Z2335,Z3827,Z1027⟩,⟨Z1341,(R (R Z2726 u55 55) u61 61),Z3955,Z1341⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1769 u33 33) u39 39),(R (R (R Z3229 u118 118) u122 122) u128 128),Z4158⟩,⟨(R u15 (R u7 Z735 7) 15),(R Z2193 u59 59),Z3594,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1129,(R u63 Z2394 63),Z3868,Z1129⟩,⟨Z1403,(R u127 Z2847 127),Z4034,Z1403⟩⟩,⟨⟨Z512,(R u34 Z1910 34),Z3318,Z512⟩,⟨Z814,Z2233,Z3644,Z814⟩,⟨Z1197,Z2459,Z3902,Z1197⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2910 u116 116) u128 128),Z4061,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1490,(R (R Z2934 u59 59) u61 61),Z4069⟩,⟨Z520,(R u34 Z1918 34),Z3325,Z520⟩,⟨Z820,Z2241,Z3697,Z820⟩,⟨Z1218,(R Z2485 u128 128),(R u114 Z3911 114),Z1218⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z1529,(R Z2991 u50 50),Z4123⟩,⟨Z618,(R u103 Z2045 103),Z3467,Z618⟩,⟨Z963,Z2309,Z3773,Z963⟩,⟨Z1274,Z2654,Z3936,Z1274⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1646,Z3177,(R u114 Z4142 114)⟩,⟨Z663,(R (R Z2114 u97 97) u106 106),Z3572,Z663⟩,⟨Z1043,Z2345,Z3833,Z1043⟩,⟨Z1370,Z2756,Z3960,Z1370⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1802 34),(R u63 Z3265 63),Z4163⟩,⟨(R u15 Z780 15),(R Z2217 u123 123),Z3614,(R u15 Z780 15)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u127 (R u103 Z2416 103) 127),Z3880,(R (R Z1179 u71 71) u95 95)⟩,⟨Z1413,Z2870,Z4044,Z1413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125),Z4074⟩,⟨(R u15 Z531 15),(R u103 Z2005 103),Z3335,(R u15 Z531 15)⟩,⟨(R Z826 u79 79),Z2256,Z3724,(R Z826 u79 79)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2597,Z3915,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1547 u86 86) u90 90),Z3087,Z4128⟩,⟨(R u15 Z622 15),Z2064,Z3493,(R u15 Z622 15)⟩,⟨(R u18 Z972 18),(R Z2326 u125 125),Z3789,(R u18 Z972 18)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2665,Z3944,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u7 Z363 7),(R (R Z1656 u95 95) u128 128),(R Z3198 u61 61),(R u114 Z4150 114)⟩,⟨Z695,(R u34 Z2125 34),Z3578,Z695⟩,⟨Z1069,Z2359,Z3849,Z1069⟩,⟨(R (R Z1390 u95 95) u123 123),Z2768,(R u114 Z4027 114),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1874 u33 33) u39 39),(R u63 Z3269 63),Z4167⟩,⟨(R u15 Z784 15),Z2223,Z3620,(R u15 Z784 15)⟩,⟨Z1184,Z2435,Z3884,Z1184⟩,⟨Z1427,(R Z2880 u55 55),Z4050,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1507,Z2968,Z4114⟩,⟨Z554,(R u103 (R Z2009 u71 71) 103),Z3385,Z554⟩,⟨Z924,(R (R Z2275 u100 100) u106 106),Z3745,Z924⟩,⟨Z1242,(R (R Z2619 u55 55) u59 59),Z3924,Z1242⟩⟩,⟨⟨(R u65 Z227 65),Z1617,(R Z3094 u59 59),Z4132⟩,⟨(R u15 Z632 15),Z2080,Z3506,(R u15 Z632 15)⟩,⟨(R u18 Z985 18),Z2331,Z3806,(R u18 Z985 18)⟩,⟨(R u18 Z1299 18),(R (R Z2721 u55 55) u61 61),Z3951,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z403 u71 71),Z1754,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z4155⟩,⟨Z721,Z2170,Z3589,Z721⟩,⟨(R u18 Z1087 18),Z2382,Z3861,(R u18 Z1087 18)⟩,⟨Z1398,(R u127 Z2841 127),Z4031,Z1398⟩⟩,⟨⟨Z486,Z1898,(R u63 Z3273 63),Z486⟩,⟨Z793,Z2229,Z3637,Z793⟩,⟨Z1190,Z2453,Z3896,Z1190⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z2906 u116 116) u118 118) u128 128),(R u114 Z4058 114),(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1514,Z2977,Z4119⟩,⟨Z612,Z2027,Z3460,Z612⟩,⟨Z936,(R Z2299 u61 61),Z3760,Z936⟩,⟨(R Z1256 u17 17),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3931,(R Z1256 u17 17)⟩⟩,⟨⟨Z275,(R Z1630 u31 31),(R (R (R Z3120 u122 122) u123 123) u128 128),Z4137⟩,⟨Z643,Z2103,Z3540,Z643⟩,⟨Z1032,Z2338,Z3828,Z1032⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3956,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u103 Z1789 103),(R u63 Z3235 63),Z4159⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2195 u59 59),Z3595,(R (R u15 Z747 15) u31 31)⟩,⟨Z1130,(R u63 (R u15 Z2398 15) 63),Z3873,Z1130⟩,⟨Z1404,(R u127 (R u103 Z2849 103) 127),Z4039,Z1404⟩⟩,⟨⟨Z516,(R u34 Z1911 34),Z3319,Z516⟩,⟨Z815,Z2235,Z3651,Z815⟩,⟨Z1200,Z2460,Z3903,Z1200⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R (R Z2911 u116 116) u118 118) u128 128),Z4062,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1495 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4070⟩,⟨Z521,(R u34 Z1922 34),Z3327,Z521⟩,⟨Z821,Z2242,Z3716,Z821⟩,⟨Z1228,(R Z2486 u128 128),Z3912,Z1228⟩⟩,⟨⟨Z194,Z1530,Z3071,Z4124⟩,⟨(R u15 Z619 15),(R u103 Z2046 103),Z3488,(R u15 Z619 15)⟩,⟨(R (R Z964 u81 81) u84 84),Z2311,Z3784,(R (R Z964 u81 81) u84 84)⟩,⟨Z1277,Z2655,Z3937,Z1277⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R Z1653 u95 95),Z3195,(R u114 Z4144 114)⟩,⟨Z671,(R (R Z2115 u97 97) u106 106),Z3574,Z671⟩,⟨(R Z1044 u17 17),Z2351,Z3835,(R Z1044 u17 17)⟩,⟨Z1381,Z2761,Z4017,Z1381⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1810 34),(R u63 Z3266 63),Z4164⟩,⟨(R u15 Z781 15),(R Z2219 u123 123),Z3616,(R u15 Z781 15)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u127 Z2420 127),Z3881,(R (R Z1180 u71 71) u95 95)⟩,⟨Z1415,Z2875,Z4046,Z1415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1500,(R (R (R Z2961 u122 122) u123 123) u125 125),Z4075⟩,⟨Z541,(R u103 (R Z2006 u71 71) 103),Z3337,Z541⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2268,Z3733,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2610,Z3916,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1548 u86 86) u90 90),Z3091,Z4129⟩,⟨Z628,Z2065,Z3495,Z628⟩,⟨(R u18 Z981 18),(R Z2328 u125 125),Z3799,(R u18 Z981 18)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2673 u50 50),Z3945,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z379,(R (R Z1657 u95 95) u128 128),(R Z3199 u61 61),(R u114 Z4152 114)⟩,⟨Z702,(R u34 Z2131 34),Z3579,Z702⟩,⟨(R (R Z1070 u81 81) u86 86),Z2365,Z3854,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 Z2834 127),Z4028,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u103 Z1892 103),(R u63 Z3270 63),(R u65 Z449 65)⟩,⟨(R u15 Z785 15),Z2224,Z3632,(R u15 Z785 15)⟩,⟨Z1186,Z2446,Z3885,Z1186⟩,⟨Z1430,(R Z2881 u55 55),Z4054,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1509,Z2969,Z4115⟩,⟨Z558,(R u103 (R Z2010 u71 71) 103),Z3397,Z558⟩,⟨Z926,Z2276,Z3749,Z926⟩,⟨Z1247,(R (R Z2620 u55 55) u59 59),Z3925,Z1247⟩⟩,⟨⟨(R u65 Z237 65),Z1618,(R Z3096 u59 59),(R u114 Z4134 114)⟩,⟨(R u15 Z633 15),Z2083,Z3517,(R u15 Z633 15)⟩,⟨Z1023,Z2332,Z3823,Z1023⟩,⟨(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),Z3952,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z404 u71 71),Z1766,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),Z4156⟩,⟨Z723,Z2174,Z3591,Z723⟩,⟨(R u18 Z1089 18),(R u63 Z2385 63),Z3862,(R u18 Z1089 18)⟩,⟨Z1399,(R u127 Z2843 127),Z4032,Z1399⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R Z1903 u97 97) u102 102),(R u63 Z3274 63),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z796,Z2230,Z3639,Z796⟩,⟨Z1191,Z2456,Z3900,Z1191⟩,⟨Z1447,(R (R (R Z2907 u116 116) u118 118) u128 128),Z4059,Z1447⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1515,Z2978,Z4120⟩,⟨Z614,Z2028,Z3462,Z614⟩,⟨(R Z941 u17 17),(R Z2300 u61 61),Z3762,(R Z941 u17 17)⟩,⟨(R Z1259 u17 17),(R (R Z2646 u113 113) u123 123),(R u114 Z3933 114),(R Z1259 u17 17)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R Z1631 u31 31),(R (R (R Z3121 u116 116) u122 122) u123 123),Z4138⟩,⟨Z651,Z2106,Z3543,Z651⟩,⟨Z1037,Z2339,Z3829,Z1037⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3957,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u103 Z1790 103),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4160⟩,⟨Z777,(R Z2196 u59 59),Z3596,Z777⟩,⟨(R u7 Z1132 7),(R u63 (R u15 Z2401 15) 63),Z3874,(R u7 Z1132 7)⟩,⟨Z1407,(R u127 Z2850 127),Z4040,Z1407⟩⟩,⟨⟨(R u15 Z517 15),(R u34 Z1912 34),Z3321,(R u15 Z517 15)⟩,⟨Z816,Z2236,Z3665,Z816⟩,⟨Z1202,Z2472,Z3907,Z1202⟩,⟨(R (R Z1473 u31 31) u61 61),Z2912,Z4063,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
