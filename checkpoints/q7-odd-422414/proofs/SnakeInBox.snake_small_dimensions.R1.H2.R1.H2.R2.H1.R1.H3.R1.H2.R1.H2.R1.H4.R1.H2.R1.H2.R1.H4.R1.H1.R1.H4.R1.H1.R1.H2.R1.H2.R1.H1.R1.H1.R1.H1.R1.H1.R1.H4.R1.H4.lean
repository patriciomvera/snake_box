import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2073540 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044954) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 131955422757064) (lf 3309867)) (node (lf 9731956875) (lf 133602945163411) (lf 1585337443753328720) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 130307900334283) (lf 9664380944)) (node (lf 1859747) (lf 47834057990151) (lf 16443416757) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 26941189349415) (lf 14564368595) (lf 3211577)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 860261) (lf 3391851)) (node (lf 50031738707987) (lf 103366643761306) (lf 15906726061) (lf 10201251864)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 136905573990584) (lf 12214550582))) (node (node (lf 900812294652502150) (lf 26941189365777) (lf 5973401673) (lf 3162439)) (node (lf 14161240211) (lf 101717107957911) (lf 1044962122311188646) (lf 3391859)) (node (lf 8117414157133615890572) (lf 1548461) (lf 132506990739664) (lf 10469720092)) (node (lf 7046897705) (lf 6241787981) (lf 8658034801) (lf 131953878499386))) (node (node (lf 13624500363) (lf 16174686377) (lf 1558296054712647706) (lf 3408215)) (node (lf 47832446984211) (lf 11511308765289616048152) (lf 132506789404873) (lf 3416479)) (node (lf 10805813401) (lf 581699) (lf 1099011914909499570) (lf 1335382)) (node (lf 58827831894059) (lf 1504246261309063238) (lf 3326223) (lf 15704342606)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 63228026200147) (lf 3457327)) (node (lf 11745222791) (lf 8929043885775664726162) (lf 1585337443484827680) (lf 3309923)) (node (lf 101715094462601) (lf 32439015923739) (lf 129758144512170) (lf 128652524994576)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 66528306077753) (lf 11677679662))) (node (node (node (lf 13356032135) (lf 133057014022256) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899641358) (lf 16443449557) (lf 3473723)) (node (lf 1812127763) (lf 16443187381) (lf 1908965) (lf 3178861)) (node (lf 12550643867) (lf 33539064438813) (lf 15906480301) (lf 126454038577176)) (node (lf 100616656707719) (lf 1663051) (lf 16443613405) (lf 128655075131446))) (node (node (lf 1812062219) (lf 11879702701) (lf 8120901717) (lf 3424585)) (node (lf 46731190542357) (lf 101167352135846) (lf 66528037642343) (lf 3539315)) (node (lf 10805764239) (lf 4228341815) (lf 1990771) (lf 131951865233436)) (node (lf 11342766217) (lf 14027432139) (lf 3187075) (lf 704579))) (node (node (lf 42333143965709) (lf 1466419) (lf 6241869909) (lf 3539287)) (node (lf 10268893331) (lf 12416639129) (lf 136905372803273) (lf 3441023)) (node (lf 1319057) (lf 11953940565911115726914) (lf 66528306159701) (lf 1876131)) (node (lf 96218878664843) (lf 1712209) (lf 3277079) (lf 737366)))) (node (node (node (node (lf 1105927) (lf 16108003440) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 63228026183699) (lf 3244337)) (node (lf 82209907429036952849072140) (lf 7852171315) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 62129722712141) (lf 85772107743256)) (node (lf 1876149) (lf 7047028807) (lf 13872528070710125199416) (lf 128654538260526))) (node (node (lf 22541666230281) (lf 97318524477583) (lf 48934106587207) (lf 3350935)) (node (lf 5570256915) (lf 1499191) (lf 1612345848116297798) (lf 3285391)) (node (lf 85835946946058649289785356) (lf 12685107357) (lf 62129722695729) (lf 136349643374616)) (node (lf 127005338427527) (lf 50033081278475) (lf 16376496348) (lf 12482797626))) (node (node (lf 5033385995) (lf 97318524493969) (lf 8120901657) (lf 3359055)) (node (lf 954848893111279762) (lf 1515577) (lf 66527500754985) (lf 3342709)) (node (lf 1269903) (lf 12685090977) (lf 1666395641519816754) (lf 11678277678)) (node (lf 15637815465) (lf 15906513101) (lf 3326211) (lf 15704342595))) (node (node (lf 918828891648401546) (lf 63225878470707) (lf 6241755165) (lf 3490139)) (node (lf 12282159239) (lf 12416622745) (lf 9150634525732254580904) (lf 83572547584016)) (node (lf 10805780625) (lf 1745101) (lf 16712114419) (lf 15704809578)) (node (lf 102816082649227) (lf 5436465169) (lf 3522845) (lf 15704342614)))) (node (node (node (node (lf 2617434119) (lf 16644874360) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 7852433491) (lf 3424567)) (node (lf 97317584773261) (lf 7852236853) (lf 1089997568963535010) (lf 3211625)) (node (lf 32437539397651) (lf 102816351084699) (lf 16175177963) (lf 100065759117336)) (node (lf 56628540153895) (lf 99135754527527676485877768) (lf 136905641238713) (lf 102266795671606))) (node (node (lf 92919001325703) (lf 96768768688270) (lf 1540279456911376406) (lf 3227973)) (node (lf 10403111059) (lf 11437260579666835947542) (lf 128108608643239) (lf 3482023)) (node (lf 121506840682637) (lf 12685107357) (lf 13577380161131920359472) (lf 102265050841116)) (node (lf 8486322021408760414342) (lf 13691871370) (lf 134156258083004) (lf 12483076154))) (node (node (lf 11476787339) (lf 132503030849681) (lf 51133398278219) (lf 3490127)) (node (lf 47830433718291) (lf 66524279136281) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 18143888220177) (lf 12617973936) (lf 134706483716275) (lf 12483584058)) (node (lf 1400875) (lf 44535523139655) (lf 3514795) (lf 704590))) (node (node (lf 43431850270727) (lf 102816485367955) (lf 6241853521) (lf 3408225)) (node (lf 48929945346057) (lf 16711622825) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 811043) (lf 1630279) (lf 16443662517) (lf 16241680498)) (node (lf 6862972516324592599178) (lf 5436416017) (lf 3260709) (lf 827482))))) (node (node (node (node (node (lf 1138823) (lf 16241279066) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 114912656949392) (lf 3359023)) (node (lf 9731956871) (lf 133603213598867) (lf 1585317652275527712) (lf 3539297)) (node (lf 84628054252200188107194376) (lf 34638710399003) (lf 130307900334251) (lf 9664413712)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 9150688575524852891828) (lf 11677491246))) (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 34637770711055) (lf 14832804051) (lf 3277113)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 893029) (lf 3457387)) (node (lf 50031738707979) (lf 102816283967642) (lf 130307900154029) (lf 10201284632)) (node (lf 100617059377319) (lf 15638077641) (lf 1121530463204868280) (lf 12214640694))) (node (node (lf 900812294652559497) (lf 62125695688721) (lf 8120901719) (lf 3211591)) (node (lf 14161436819) (lf 101717107859607) (lf 127558852591782) (lf 3424627)) (node (lf 10805797015) (lf 1548445) (lf 132506990739632) (lf 15369207836)) (node (lf 7046766601) (lf 7315628109) (lf 1056889) (lf 133053390143546))) (node (node (lf 7453250302387237781643) (lf 132503030800529) (lf 1558296054712582170) (lf 3424599)) (node (lf 47832446984199) (lf 12416639157) (lf 132506789404841) (lf 3359103)) (node (lf 1319069) (lf 614467) (lf 1099011914909499570) (lf 737315)) (node (lf 58827831861259) (lf 1504246261309063182) (lf 3490065) (lf 16107044942)))) (node (node (node (node (lf 1335435) (lf 15704342629) (lf 1335435) (lf 1335435)) (lf 7315234829) (lf 63228026216531) (lf 3506479)) (node (lf 26939175854093) (lf 8929061900174174208146) (lf 1859683) (lf 3342691)) (node (lf 101715631349897) (lf 11584834534455804051498) (lf 129758144315562) (lf 131951059927056)) (node (lf 1876137) (lf 13423403142) (lf 70926621024313) (lf 11677769774))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112669538808283150) (lf 14564368533) (lf 3506491)) (node (lf 3422740499) (lf 12685058197) (lf 1941733) (lf 3244397)) (node (lf 12550627475) (lf 1423171020843745308) (lf 8855504637150434525356) (lf 128653061865496)) (node (lf 127005875314855) (lf 50033081294923) (lf 16443613373) (lf 131953610063926))) (node (node (lf 2885804043) (lf 97318524526737) (lf 5973385241) (lf 3490121)) (node (lf 86321931657363) (lf 101167352135830) (lf 62129454243913) (lf 3178869)) (node (lf 1319063) (lf 4228341807) (lf 64329148555347) (lf 133051376877596)) (node (lf 15637749927) (lf 14832738507) (lf 3195139) (lf 737347))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 6241869901) (lf 3359067)) (node (lf 10268893319) (lf 16711622839) (lf 136905372803241) (lf 3473791)) (node (lf 88521223381137) (lf 1679561) (lf 66528306159669) (lf 15435874339)) (node (lf 129204361732267) (lf 5436465229) (lf 3293463) (lf 827478)))) (node (node (node (node (lf 1543577607) (lf 16241279077) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 102157552558725185994768402) (lf 3506485)) (node (lf 82209907429036952849072136) (lf 4094107701) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 62129722712109) (lf 10200834072)) (node (lf 1026919682631073954) (lf 4899528713) (lf 13872528070710125068344) (lf 131953073193006))) (node (node (lf 40133852274697) (lf 96218744414351) (lf 47834326425623) (lf 3547567)) (node (lf 10134659219) (lf 31339772796967) (lf 1612345848116297766) (lf 3375473)) (node (lf 85837127537679366701088780) (lf 1548475) (lf 13577380161132188991568) (lf 10940022812)) (node (lf 127005875298439) (lf 58829174300683) (lf 16376496316) (lf 12482887738))) (node (node (lf 10403029131) (lf 132503030849705) (lf 136903762026649) (lf 3408207)) (node (lf 954862087519248530) (lf 31339772813337) (lf 57731273269289) (lf 3252619)) (node (lf 1237135) (lf 12685025441) (lf 1666395641519685682) (lf 12214255651)) (node (lf 12416524425) (lf 15906611405) (lf 3350935) (lf 16107044931))) (node (node (lf 1171471) (lf 102816619602099) (lf 14832803997) (lf 3539291)) (node (lf 819738705199775878) (lf 16711622837) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 319523) (lf 1876173) (lf 136905641320661) (lf 16107044899)) (node (lf 129205167055019) (lf 62127843434513) (lf 3178789) (lf 16107044950)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 6241853525) (lf 3473719)) (node (lf 114910844559497) (lf 93091568025198314593337364) (lf 1089999767986790562) (lf 3309929)) (node (lf 32437539397643) (lf 846779546229620890) (lf 132507057873101) (lf 102264782405656)) (node (lf 30239724199943) (lf 14027399367) (lf 136904835801273) (lf 12214362166))) (node (node (lf 92919001391241) (lf 96768768655502) (lf 1540278906820018198) (lf 3260741)) (node (lf 12013723795) (lf 11437260579666835849238) (lf 127558852821190) (lf 3506545)) (node (lf 6936696433977169445004) (lf 12685058205) (lf 132507057856721) (lf 10469531676)) (node (lf 1384489) (lf 1679437) (lf 134156258083004) (lf 15369453626))) (node (node (lf 13624270987) (lf 11879686289) (lf 51133398278171) (lf 3293523)) (node (lf 30238247673863) (lf 66524279119897) (lf 108807751456828358694338600) (lf 3506553)) (node (lf 2214830105) (lf 12617973920) (lf 134156727894226) (lf 1335363)) (node (lf 32438747504683) (lf 44535523139599) (lf 3547567) (lf 737358))) (node (node (lf 43433863553039) (lf 133603213615283) (lf 6241853473) (lf 3440993)) (node (lf 48932092911641) (lf 16711622809) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1368227) (lf 47834058006599) (lf 134706483601589) (lf 16643981347)) (node (lf 8633859947400709554314) (lf 7583965201) (lf 3309861) (lf 1876058))))) (node (node (node (node (node (lf 1204359) (lf 16643981402) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 1728595) (lf 3408175)) (node (lf 11745239183) (lf 6863008549520194945170) (lf 1585337443753328672) (lf 3162467)) (node (lf 101715094462613) (lf 33539064487979) (lf 129207851638955) (lf 15369109520)) (node (lf 1482915) (lf 56630687883271) (lf 2039929) (lf 11677581358))) (node (node (node (lf 11208417415) (lf 133056611369066) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674150) (lf 16443416787) (lf 3391803)) (node (lf 1204243) (lf 12685090997) (lf 958565) (lf 3506539)) (node (lf 10537361555) (lf 1548349) (lf 16175177933) (lf 10201374744)) (node (lf 96218610196615) (lf 15638143177) (lf 136904768684216) (lf 15369420854))) (node (node (lf 1138699) (lf 11215841098488869093392) (lf 5973401625) (lf 3342663)) (node (lf 15944596496403) (lf 100617327796375) (lf 127008761233574) (lf 3473779)) (node (lf 10805797007) (lf 12685058205) (lf 132506990543024) (lf 126454307012636)) (node (lf 11879653543) (lf 7315496973) (lf 1056881) (lf 136351925076026))) (node (node (lf 15944059559947) (lf 16174686353) (lf 1558295504352788506) (lf 3473751)) (node (lf 10256632912558071889926) (lf 136901614297269) (lf 136904835915977) (lf 3383707)) (node (lf 10805780625) (lf 680003) (lf 133605831098546) (lf 1335386)) (node (lf 90067113590792198824411146) (lf 1504246261309030414) (lf 3522833) (lf 16241279054)))) (node (node (node (node (lf 1335443) (lf 15705350250) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 50033618214931) (lf 3522863)) (node (lf 18143082831881) (lf 1482805) (lf 63229100089443) (lf 3359079)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 129207784521898) (lf 133050571571216)) (node (lf 1482925) (lf 1646665) (lf 66527500640313) (lf 15369355310))) (node (node (node (lf 1122313) (lf 136355683172466) (lf 1122313) (lf 1122313)) (lf 97318524510375) (lf 16443482325) (lf 3522875)) (node (lf 5570224147) (lf 16443220149) (lf 2007269) (lf 3309933)) (node (lf 12550627467) (lf 12685107381) (lf 1974385) (lf 131951596797976)) (node (lf 100617059360903) (lf 43435877294091) (lf 16443482301) (lf 133053121708086))) (node (node (lf 5033287691) (lf 132503030849709) (lf 8120901705) (lf 3342667)) (node (lf 99516339658901) (lf 101167352037526) (lf 62129454243881) (lf 3277173)) (node (lf 1319055) (lf 4228309039) (lf 64329148424243) (lf 136349911810076)) (node (lf 12416589993) (lf 15906480331) (lf 3260675) (lf 1876035))) (node (node (lf 95118293082253) (lf 63225878454323) (lf 6241869853) (lf 3391835)) (node (lf 12282175639) (lf 101717107875993) (lf 136904835670185) (lf 3506559)) (node (lf 10805813401) (lf 1745097) (lf 13724904574675183108148) (lf 15436374118)) (node (lf 102815948431499) (lf 5436465225) (lf 3375385) (lf 1876054)))) (node (node (node (node (lf 1543626759) (lf 16242221170) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 14228807826) (lf 3359031)) (node (lf 82209907429036952849055752) (lf 3825639445) (lf 133606435250403) (lf 3506535)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 13429720636300764741676) (lf 10939990040)) (node (lf 1368103) (lf 7047094345) (lf 13872528070709319761976) (lf 133052584837166))) (node (node (lf 9740205152083657170950) (lf 792729753094504590) (lf 1540279456911474758) (lf 3178821)) (node (lf 10403094675) (lf 34638307581975) (lf 1612345848116068390) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 12685107381) (lf 13577380161132188991536) (lf 95667980976156)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 16376365244) (lf 12482953274))) (node (node (lf 11476770955) (lf 11879702673) (lf 136903761928345) (lf 3440975)) (node (lf 1237015) (lf 66524279136309) (lf 66528037642313) (lf 3375481)) (node (lf 87971266216078) (lf 12416589985) (lf 1666395090623021106) (lf 12215148598)) (node (lf 15637881001) (lf 14832738445) (lf 3449251) (lf 16241279043))) (node (node (lf 25839664226315) (lf 100617462112403) (lf 14832738461) (lf 3318163)) (node (lf 1253401) (lf 136901614280857) (lf 1925227) (lf 10939924496)) (node (lf 352291) (lf 1876181) (lf 136905641320629) (lf 16107462768)) (node (lf 129204361715851) (lf 7583965261) (lf 3195173) (lf 16241279062)))) (node (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488486540) (lf 7852499029) (lf 3506487)) (node (lf 6493974569610265067656) (lf 12416622771) (lf 1876069) (lf 3342697)) (node (lf 50029725442059) (lf 103366643826858) (lf 132507057873069) (lf 10201096216)) (node (lf 56628540203047) (lf 14564270279) (lf 136905574121688) (lf 12214452278))) (node (node (lf 900803498022609030) (lf 96218677297294) (lf 1777753) (lf 3293509)) (node (lf 14161207443) (lf 11437260579116744491030) (lf 127558852821158) (lf 3539313)) (node (lf 8117414157133615939732) (lf 1548469) (lf 132507057856689) (lf 10469621788)) (node (lf 3825606697) (lf 5436448843) (lf 1056831) (lf 126456320278586))) (node (node (lf 11476885643) (lf 16174686381) (lf 50033349713947) (lf 3424597)) (node (lf 47830433718279) (lf 66524279021593) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 2214830097) (lf 12617908384) (lf 134156727894194) (lf 1335374)) (node (lf 58827831877675) (lf 44535523106831) (lf 3383707) (lf 1876046))) (node (node (lf 43433863536651) (lf 102816619585683) (lf 6241787937) (lf 3473761)) (node (lf 84628054144109948558278664) (lf 136901614182553) (lf 1630362445917274154) (lf 9664225296)) (node (lf 1400995) (lf 56630151028807) (lf 16712114389) (lf 16644333688)) (node (lf 8633913990596238000266) (lf 132505178579089) (lf 3326245) (lf 15435874394))))) (node (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 50033618231379) (lf 3440943)) (node (lf 11745222795) (lf 8929061901273753084066) (lf 1585337443753263136) (lf 3260771)) (node (lf 119307817394327) (lf 33539064487963) (lf 129758144512202) (lf 126453501706256)) (node (lf 1417385) (lf 98530627489893313900199942) (lf 70926621122617) (lf 11677646894))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674126) (lf 14832836821) (lf 3440955)) (node (lf 5570207763) (lf 12416622741) (lf 1876195) (lf 3539307)) (node (lf 10537361547) (lf 33539064504349) (lf 16175177901) (lf 15369175064)) (node (lf 127005338443943) (lf 15638012041) (lf 1121530463204868280) (lf 126456051843126))) (node (node (lf 5033271307) (lf 11216124826914660876304) (lf 66526426882073) (lf 3375433)) (node (lf 29139004497941) (lf 828762948696850582) (lf 1908841) (lf 3506547)) (node (lf 1319067) (lf 12684992669) (lf 132506722107568) (lf 128653330300956)) (node (lf 12416524455) (lf 100344827939109294114947084) (lf 3162371) (lf 639043))) (node (node (lf 24740957921293) (lf 8855234388183685070992) (lf 1810525) (lf 3490135)) (node (lf 10256777027746147745798) (lf 12416639145) (lf 136904835915945) (lf 3408255)) (node (lf 1319065) (lf 811075) (lf 2007157) (lf 1335397)) (node (lf 102816082665643) (lf 1504245711217672206) (lf 3162391) (lf 16643981390)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 63227757748243) (lf 3211569)) (node (lf 44532435656719) (lf 3825639475) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 1941613) (lf 136349106503696)) (node (lf 1876141) (lf 5973286983) (lf 13872528070710125199448) (lf 126455514972206))) (node (node (lf 13745036271623) (lf 97318524510351) (lf 14832803989) (lf 3277117)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 1892455) (lf 3342701)) (node (lf 1286173) (lf 12685107373) (lf 70926084186217) (lf 133051108442136)) (node (lf 127005875364007) (lf 58829979639883) (lf 15906611389) (lf 136351656640566))) (node (node (lf 2885902347) (lf 11879702697) (lf 5973286937) (lf 3391821)) (node (lf 117108525703317) (lf 100617260679318) (lf 66527500755017) (lf 3309941)) (node (lf 1269911) (lf 12685090993) (lf 1666395641519816786) (lf 11677319203)) (node (lf 11879653513) (lf 14832771277) (lf 3293443) (lf 15435874371))) (node (node (lf 918820095555379338) (lf 32439284424723) (lf 6241820701) (lf 3473755)) (node (lf 12282159251) (lf 136901614297257) (lf 8855486620552901755048) (lf 3539327)) (node (lf 10805813393) (lf 1876169) (lf 13724918087123332661300) (lf 15704342563)) (node (lf 129205167038635) (lf 7583965263) (lf 3522841) (lf 15435874390)))) (node (node (node (node (lf 4764852231) (lf 16643981413) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 1744981) (lf 3408183)) (node (lf 88520417992845) (lf 7852204085) (lf 1053968771944571042) (lf 3539303)) (node (lf 1269787) (lf 103916399583387) (lf 13429734148748914294828) (lf 95667712540696)) (node (lf 30239724216359) (lf 7047028745) (lf 136905641238745) (lf 136351119769646))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 1540279456911474710) (lf 3195205)) (node (lf 12013707411) (lf 11437260579666835947558) (lf 1612345298024710182) (lf 3457393)) (node (lf 121506572230805) (lf 12685107373) (lf 13577380161132188794928) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 15839494332) (lf 12482986042))) (node (node (lf 10403045515) (lf 16174686383) (lf 119311240331416) (lf 3457359)) (node (lf 30238247673875) (lf 66524279136297) (lf 66528037642281) (lf 3424633)) (node (lf 1318945) (lf 103366442483872) (lf 134706483716307) (lf 12482723875)) (node (lf 15637749897) (lf 15906480269) (lf 3482023) (lf 16643981379))) (node (node (lf 43431850270731) (lf 133602945179827) (lf 121510263619740) (lf 3375457)) (node (lf 31338296188951) (lf 12416524441) (lf 59930565173323) (lf 95667175669776)) (node (lf 417827) (lf 125358554317000) (lf 16443662549) (lf 16241279011)) (node (lf 129205167022219) (lf 7583965257) (lf 3227941) (lf 16643981398)))) (node (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 102762974726248130400632852) (lf 3522871)) (node (lf 7674566190327676371080) (lf 12685058227) (lf 827491) (lf 3359083)) (node (lf 50031738724379) (lf 103366643826842) (lf 15906726093) (lf 10201186328)) (node (lf 56628540137479) (lf 15638012103) (lf 136905574121656) (lf 12214517814))) (node (node (lf 900812294115631238) (lf 1450033) (lf 5973401685) (lf 3342661)) (node (lf 12013756563) (lf 101717107957927) (lf 1044962122311188646) (lf 3359091)) (node (lf 8117414155484147122316) (lf 12684992669) (lf 132507057660081) (lf 10469687324)) (node (lf 7046832169) (lf 7315497035) (lf 25636634686) (lf 128655343566906))) (node (node (lf 13624369291) (lf 11879653521) (lf 1558296054712647754) (lf 3359063)) (node (lf 47832447000599) (lf 11511025036863824265240) (lf 136905372803303) (lf 3219847)) (node (lf 2214797329) (lf 12349472928) (lf 134156727763122) (lf 704547)) (node (lf 32438747488267) (lf 43435743043599) (lf 3326217) (lf 15435874382))) (node (node (lf 9961593089371192508422) (lf 133603213631667) (lf 8657772625) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 1630361895557480490) (lf 9664315408)) (node (lf 1466531) (lf 56630687948871) (lf 16712114357) (lf 100067235512366)) (node (lf 1417261) (lf 132505178546321) (lf 3211559) (lf 15704342618))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf82417c4a30a29 0xd9c258483187de 0x5e4259483386c2 0xe841bb483582e6) (w 0x20e6372868c906f 0x1a4441dc6d90c0d 0x20ac228872c907b 0x2e605c831e907f)) (q (w 0x1ad2420c6d90dad 0x12ea421c6d70db2 0x1b943014845892a 0x211e36c867a8c07) (w 0x212e24488498dae 0x13242c7484d8b26 0x177437185be909f 0x214637286768bbb))) (q (q (w 0x19dc429c6e50dc5 0x215e24488558b7e 0x213c25888390da9 0x19d42fd48598992) (w 0x216e1b481830c7a 0x12dc42ec5d70d25 0x214e42986d490bf 0x218e42788618b7e)) (q (w 0x1aca432c1cb09e5 0x1b4c35548678dca 0x21a61b485150c72 0x8f22f1c6810bc5) (w 0x674112486b83e6 0x21be13f831c90db 0x21c6400846d0e91 0x1bba439c6ed0b7d)))) (q (q (q (w 0x122243ac5bf0bb6 0x89a43bc3fb02be 0x58439f487983c2 0x11443f4872108da) (w 0x55c24484870886 0x16362c6853890f7 0x21f60bf8283001d 0x21fe2ca88430a69)) (q (w 0x220611c805b0a15 0x220e0f5824d0a3a 0x16ca442c29d0509 0x1502443c20f0422) (w 0x15c42af48898a32 0x223628c85069117 0x3a447c2f10325 0x1a0433f48918ec2))) (q (q (w 0x225635c86569127 0x196244bc26106bd 0x226630586598d02 0x186244dc33d0325) (w 0x1b9433545d58baa 0x18aa44fc677113b 0x1b8431248a18bb2 0x228645086709147)) (q (w 0x3a3b2c765001d 0x1ba42df48a58eb2 0x21d643a861e914f 0x16dc454c21706b9) (w 0xbdc44748ab8682 0x22b62eb8608911f 0x18523b4c769001d 0x176430e46158dca))))) (q (q (q (q (w 0x12ac25685b08bb3 0x22c636c8662915f 0x1b54459c6e50cbd 0x14e42ed86bc916b) (w 0x1d563aa800e916f 0x16fc30486b90dd5 0x22e62ed860c8c13 0xd7245dc8b10ca9)) (q (w 0x22fe1a088bd8492 0x1eba460c1af059d 0x19da461c79f0886 0x1b7c2fa48c59166) (w 0x64a463c1830c42 0x1d843c3832d049e 0x232610987b50fda 0x1e02465c2490325))) (q (q (w 0x1e64447834d0492 0x64a466c7590f76 0xda23b0c7ed0ec2 0x5fc18e48cf8c6a) (w 0x12b42d948d182fa 0x234444788d38956 0x64c1a0835c91a3 0xbdc3ac87bb119a)) (q (w 0x4b443e475985e2 0x60c2e985fc91ab 0x17f602b823c8ba7 0x232a46bc5710b41) (w 0x83418e48cb849e 0xc7a46cc32f06b2 0x17418e48db8666 0xccc1ad48dd863e)))) (q (q (q (w 0x2386043878491bf 0x238e096812b0ec9 0x2396096812b001d 0x185a473c25706b1) (w 0xaf418688e99146 0x23b62b8855c91d7 0x1942477c4950a11 0x23ce33b88f18dca)) (q (w 0x1b8433648f587ca 0x1eba47cc66111ef 0x20ec30c48fb8b86 0x20ee12e835c8c33) (w 0x5fc16448fd8682 0xa7c16448ff82f6 0x232e47f81af1196 0x23fe40f840b0ff9))) (q (q (w 0xc82480c4c90969 0x3a2fec1f10bfa 0x4dc06949038ea2 0x3a09bc0b5085e) (w 0x170c410475d8eba 0x129c256855a920b 0x6de0bd81b6920f 0x15142a183a309e1)) (q (w 0x68c127823a9213 0x243634086ec9217 0x243e2e285c31055 0x244625484ad0b3d) (w 0x1e5a2ebc5d70d6d 0x142a35bc7870886 0x1a7a489c20f0436 0x210c2ca469f8dca)))))) (q (q (q (q (q (w 0x245e0f0830e922b 0x24660c3818d05fd 0x189c361c6d90d85 0x1afa48ec5511237) (w 0x1b8430b46bf8dca 0x248636a8594923f 0x248e14e82a5063d 0x17cc492c6dd0b8d)) (q (w 0x1642493c1830002 0x11442c94929898e 0x24b637086c09257 0x12dc36086e10d1d) (w 0x10ac069492f8aaa 0x17242e380008857 0x3c4077800e8b8f 0x24c611f82248b93))) (q (q (w 0x1894499c6e10c09 0x1f140f087968c4b 0x176e2ed862c926b 0x12da316c2d91255) (w 0x129c24c492b833a 0x17c28644998302 0xe8c201493780ba 0x143249cc5430a8a)) (q (w 0x142249dc05900b6 0x219c328493d8a32 0x24fe216847690cf 0x25062b383250b69) (w 0xada48ac9150a71 0x14642d848e991d2 0x251613885549287 0x1b024a3c2a30b69)))) (q (q (q (w 0x159c2da46c19266 0x1ae4351494988ce 0x16c24a6c6291297 0x8e24a7c5b7055a) (w 0xc324a8c20f0426 0x78427e495384e2 0x255e37086a092ab 0x59c39049598c2e)) (q (w 0x143c2db495b85b2 0xc2a4afc32512bb 0x13842a049618bb6 0x1a8649986a092c7) (w 0x16da499c50f0a81 0x131c2584965885a 0x25a6263859492cf 0x14da4b5c3330b69))) (q (q (w 0x22cc359496d847e 0x25c636c869092df 0x13c24b9c42706ed 0x25d62a0854503a2) (w 0x19b230cc6190449 0x131c2d2466d923e 0x16840ea84ee923f 0x7442d249778b3a)) (q (w 0x25ee0fa823c92f3 0x3a306c8b70c19 0xa941ae47158e2a 0x1ad429c48b786be) (w 0x97c020809e92fb 0x18d24bfc0810142 0x18d61b48001124a 0x3240628033005e))))) (q (q (q (q (w 0x24960ac80ff0202 0x2606135826f124d 0xd741ad81cd05fd 0x261613f82ce9307) (w 0xc824c3c4c70b3d 0x84c1ad4989865e 0x47c39f498b86be 0x186415e498d8fd2)) (q (w 0x125e25384968c33 0x12224c7c39d0715 0x1a0435d499187f6 0x2656216855a9327) (w 0x265e2ce81d50b41 0xb2a4ccc20b10b5 0x214c2c9499b84ea 0x215424248538b7e))) (q (q (w 0x267e47b86e6933b 0x4024d0c5bf08be 0xae2018c03105ba 0x102c13884610cda) (w 0xec431a466d8692 0xe6c26149a38756 0x12542ad49a58746 0xa9410d8192934f)) (q (w 0x26a62d089970b62 0x26ae3d0840b0f3d 0x12024d6c2610a85 0xfbc1f189af91e6) (w 0x26ce26f85469363 0x26d621c88c50911 0x18d24dbc16d06b5 0x151a4dcc40d080e)))) (q (q (q (w 0x1ae433749bb898e 0xab418e46a38d46 0x212c2ca49bd8546 0x26fe264884b88a2) (w 0x2706230889f0909 0x19c42a786810d8d 0x1744318864c9387 0x19fa1dac001076a)) (q (w 0xfdc299464d9326 0x16ac19049938996 0x64a4e2c2a3050a 0x27140d589c78a42) (w 0x12f42ad85650546 0xe2c1b6839f082a 0x13ca4e2c4950a12 0x15cc0c989c98a3a))) (q (q (w 0x16844e449cb8af6 0x108413b82bf0326 0xddc4e5855b0aba 0xa8c4e349c98396) (w 0xdb420a855b0aca 0x13140e581b51392 0x12543c687510976 0x14241db805f138a)) (q (w 0x12543c687510a1a 0x15ec142405f8012 0x17c2ad856503ee 0x17e0048751092a) (w 0x7de1ad89131135 0x7da2bdc8750571 0x17b408048758076 0x55432f81570dca))))))) (q (q (q (q (q (q (w 0xb6406f80810872 0x2438b80f3007a 0xf63c3802d0efe 0x17b6040816502a9) (w 0x226e24488f307c1 0x1bdc01d816503ed 0x1e343a8889b07e2 0x1e1c1bf85850d6e)) (q (w 0x1764333403b8f1e 0x1d4443a45d98572 0x73c1af49c58f1a 0xec0ab89c5007e) (w 0x1e1c35b837f007a 0x16143c2805f0f1e 0x223c48988a88077 0x74c020810b007b))) (q (q (w 0xee3c687510076 0x151c281809900c5 0x1e4c2ad81550dee 0x131c03983e907e2) (w 0xf9c1f088310ace 0x1b5432a862d0b2a 0x197c33186e50db2 0xdfc22380df0872)) (q (w 0x1c5c16c878701e6 0x1dfc02f878f0012 0x27c29f840080c7 0x33c0864099813a) (w 0x55c0ae8735007a 0x17b437b83f11136 0x1e4a04ec78d0ea2 0x1954418809f8a32)))) (q (q (q (w 0x35421c86630db2 0x1e1c1bf86b7013a 0x17c3c7803b00c6 0x27a01dc5850f0a) (w 0x1b542ca80638992 0x37c21c865f0dca 0xb643c3837f088e 0x1dfc02f878f0e2e)) (q (w 0x1a0435d8992813b 0xe642a3864b0f26 0x133c1f681d7039e 0x17b44d18403007e) (w 0x1e0c06a80e101c6 0x105c1b8878b0e9e 0xb6016878506fe 0x5942f681091389))) (q (q (w 0x73c43d835e81e7 0x1bdc01f83f103a6 0x197c372867701e6 0x1dfc287802d0872) (w 0xdfc3c4809d0076 0x17c3c787850f0e 0x28a016c5850d6e 0x13241f4879304ca)) (q (w 0x19dc34a84b10902 0x1b94340848b08da 0x197c333850d0e6a 0x26421c805500d6) (w 0x5942f6808101aa 0xf9201fc78506fe 0x19541cc8489011a 0x1b9436c86470cee))))) (q (q (q (q (w 0x124c258868d0d22 0x173c26786750d12 0x38407180011346 0xd6a02ac3f106fe) (w 0x57439a803d0686 0xfc402a89b502ae 0x1adc016803f0dee 0xec04e878706fe)) (q (w 0x1d443a787830b0a 0x13d42a4878d0f16 0x1dfc022841706e2 0x1e2402f87850f1e) (w 0xa7428e8192805b 0xee2d0899712ee 0xc8448982f90325 0x131c2cf829d110a))) (q (q (w 0x199c34086950962 0xfe3c687510872 0xfc22980df0e2d 0xec21e878706fe) (w 0x156c2af848b0a06 0x1dfc3c687510ae6 0x170404f403f8f1e 0x198c423848480ab)) (q (w 0x1e5c02a802c811b 0x17c0048785007e 0x75c0e9859e805b 0x171404f409d8082) (w 0x4261f7853281e7 0xf604c803d10e9 0x131c2cf88d51109 0x199c34086950962)))) (q (q (q (w 0x114c38b80df0872 0x15cc2af803b087a 0x1dfc3c7878d0ea2 0xd24236899c8217) (w 0x49c3c487810e6a 0x1bda0ebc75111ca 0x49c39a815d007a 0x1e343a880df0e2e)) (q (w 0xf60ab805700a6 0x10060ad81270e69 0x23943c083490b7d 0x10e433386810dda) (w 0x1d4435b81d7007a 0x18c258403d8f0e 0x42c01e40638d2a 0x241b8878706fe))) (q (q (w 0x174286848b0efe 0x17c3c78785005a 0x1e1c1bf810a807b 0x1e1401e80550f2e) (w 0xb402e850d0916 0xb6004805f0f1e 0x125401ec5770ab5 0x42e228848480bf)) (q (w 0xd7a0ebc5770abd 0x7de0fb85ed84be 0x146424483ef0f25 0x1b8c37286770c8f) (w 0x3744dc464b8b7e 0x10e421a846b07da 0x19dc33284850912 0x1a3434986e50d72)))))) (q (q (q (q (q (w 0xbac2cf84c70962 0xdfc3c5874f0f06 0x20403580988ddb 0x57c0ad86f70e6a) (w 0x2743c486ed02ae 0xec21e84530e2e 0x15cc2ad855f0916 0x1141b8878d0ea2)) (q (w 0x17c3c287870f1e 0x5a40aa409d805a 0x133c25840818102 0x19d434484931346) (w 0x37406c80010b9e 0x59c0aa40dd86fe 0x3741f2871700e6 0x1a0437286950ca2))) (q (q (w 0x122444d867f0cee 0x35404086f707e2 0x1143c5874f0f06 0xfbc04f40dd86fe) (w 0xdfc27a80dd136a 0x1adc3c487870f0a 0x3762a48797082e 0xd7c16681c5036d)) (q (w 0x1bdc0af871705d2 0xd7a423c1570102 0x25fc02081d30136 0x1bdc39a806b0132) (w 0x54c38b815f02b6 0xdc40ab884701da 0x1a2424984b08083 0x27402080dc80d7)))) (q (q (q (w 0x106016805f0f1e 0x1c5c20086ed0f11 0x157c01d843d08a6 0x1143c687510ae6) (w 0x268a04dc05f0f1e 0x10e42318019099e 0x197c33584b70962 0x103434086e50d2a)) (q (w 0x12144e0867f0cee 0x49c3c4873508da 0x1e2c3a787830d6e 0x1e1c3c2837f022e) (w 0x143424584170f2e 0x27602f878f00ba 0x1bdc04c82e910e9 0x1c5c093873502ba))) (q (q (w 0x14c3c687510802 0x26c04e815700ae 0x174286848b0f0a 0xb41b887870082) (w 0x140401e402d81e6 0x199a016c02d007b 0x10e4020c5bf121a 0x37c3c2809986fe)) (q (w 0x10f422983490e2e 0x21f401d878f0f02 0x156c2af8787092a 0x1d44016878d0ae6) (w 0x159428183228137 0xfb44d1409d90fa 0x55403983e507ce 0x195c21c80d501c6))))) (q (q (q (q (w 0x1bac36c86b90cc6 0x1e241a485bf0dd2 0x1e0c35b864b02ae 0x1e1c20b878b0e9e) (w 0x1e141bf87850692 0x3c052809d0f02 0x2763c3878f0ea2 0x75a06ec6e70b7d)) (q (w 0xb4007809d017e 0x7e204dc09b0ea2 0x1594286887d0422 0x1dfc14081d6813b) (w 0x27424a80f30136 0xf43a8802d001e 0x11b419c8734805b 0x28a04ec5b50137))) (q (q (w 0x8400e853d02d2 0xb342cf87930dee 0xbac1f483ef07e2 0xdfc37683b11136) (w 0x763a880030b92 0x57c37b82eb03ed 0x54e3c6875102ae 0x1e243c2801d0f0d)) (q (w 0x762ad848b02a6 0xbe40a388a90325 0x167c14e8885062a 0x1a0434a84b1098e) (w 0xfc06f84390cce 0x1e141bf801d0efe 0xec21e84530e2e 0x156c2af87870916)))) (q (q (q (w 0x143c687510ae6 0xb3200ec78f005a 0x27201dc1a905da 0x18fc1b4403f88ce) (w 0x14741738192813b 0x13240ca8793059a 0x1e343a884b1096e 0xf8423e846282a7)) (q (w 0x133c0aa89a3022e 0x3dc37b85950106 0x1e2c3a7878302be 0xd6a07bc1570022) (w 0xec17481931226 0x191c0ab80f70e2e 0x195421a8439081a 0x19dc36a86650cde))) (q (q (w 0x1a4437286b90db2 0x9dc0a9868d0d26 0x15dc2ad855f0916 0x1e343a887890b92) (w 0x1e1c1bf8003082e 0x64a01dc77f0f0a 0x20c01b80a304c6 0x1c5c3c986f70a3a)) (q (w 0x37c1f483ef07e2 0x199c33f84390902 0x192c03181570d02 0x18e1bf878d0ea2) (w 0x197c25b82b50871 0x19dc34086e50d2a 0x74c1af40f78cfe 0x99404181930146)))))))) (q (q (q (q (q (q (q (w 0xfc43c986f70a3a 0x12040ab83e907de 0x9ec03180f70c8e 0x15dc3c68751007e) (w 0x55c1ad406386fe 0x22141a4829f0c96 0x122c0318781050a 0x1e242bb855b0abe)) (q (w 0x1e143c380050ea2 0xd0c4db40638562 0x1adc031803a8107 0x1e3c016801d0f2e) (w 0x7602f80f3007a 0xb637188510901 0x1bba01dc6810ccd 0x16fc188803d8bb6))) (q (q (w 0x213c421853280c7 0x28e3c787930992 0x15ea079c6330c3d 0x28a07bc0df05b2) (w 0xd7a051c79307de 0x9841ac415385a2 0x7428f83768353 0x10f4240401d8f1a)) (q (w 0x75e44f848683a7 0xdfc299896f0869 0x13243c285c507de 0x10944bb87970d6e) (w 0x1e1c28f83770842 0x74202850f0f1a 0xb320fbc7930f1e 0x22c421b4263839a)))) (q (q (q (w 0x14640fb42b58cf6 0x12f40e385a483ef 0x9dc2ae42ed89ce 0x26a42da44018aea) (w 0x15c41bb84210846 0x1e3400e85c98a3e 0x18e41b4461f8ea2 0x12f4014838a8c73)) (q (w 0x1222323c4bb0c7f 0x2194262464b82ae 0x131c29946578976 0x1acc3c2864707de) (w 0x1adc21a865f0dca 0x74202850f0f0e 0x187c32b83790f26 0x7de3c681f7092a))) (q (q (w 0x7da30fc4df0b39 0x17243cb41f78a32 0x1e343a881f700aa 0x15c42ad401d803a) (w 0x7de2b885b080ab 0x17260ec83a90a15 0x1aa32bc677090d 0x26e42e784cb0cea)) (q (w 0xec420680150002 0x20c41f284350872 0x1b9434a86510cbe 0x120433f86770d02) (w 0x13ba035c3ef06fe 0x231424044cb8396 0x1ac3c246638872 0x25dc233843d0f12))))) (q (q (q (q (w 0x17143c3857103ee 0x15243c5874f0f06 0xeec3c7801d09ea 0x1ae3c9878d06ee) (w 0x156a31ec63d06d1 0x81c4be46678916 0x1aa436b85150db2 0x159c36e858f0146)) (q (w 0x122c249855b0d0a 0x15243c5874f0f06 0x1e3c26485c109ea 0x16c2051c79307de) (w 0x19ae240851588ce 0x1a342b386e50cee 0x13242e084b110b2 0x19be3c983ef0f1e))) (q (q (w 0x28e3c2837f0146 0x163a346c20710d1 0x1adc05146919092 0x1e1c3cb83bb0f1e) (w 0x743c6837700d6 0xb601685be80d7 0x244c2a084eb0325 0x16cc1e583cf053e)) (q (w 0x28e2b881f70abe 0x1a4e1f188f3090d 0xddc00e87510145 0x268a051c06b0f1a) (w 0x133c00c840d080e 0x12c425b83e1086a 0x1b9434a86510cbe 0x198c33f86770d02)))) (q (q (q (w 0x19461bf85c30902 0x1cd432fc3430b6d 0x1adc328867f88da 0x1e14283848b0f0e) (w 0x25d41f483c9079e 0x1d3c3c180a30f2e 0xddc3c7801d0f16 0x1222035c06b0f1a)) (q (w 0x1ac3c440a391ea 0x19c6340867080d7 0x64a01ec03d0b7d 0x109c14f89970682) (w 0x1e343a881f70b66 0x1ac2b9855f003a 0x1e3c43187928ae7 0x141c03083b88d03))) (q (q (w 0xf418646b98a12 0x156c245866e807b 0x1942337c78f06fe 0x1e2c3a787830a2a) (w 0x25d41f487890ca3 0x1e343c286b70cde 0x122c3c387970f1e 0x15dc00e85730ab6)) (q (w 0x2154243406b80d6 0x16fc4cf84608ae7 0x4a4198831e8cdf 0x1b8e23384808daf) (w 0x20c2372c37f07c1 0x83c0fc46e786fe 0x131c2c746e98626 0x1bb63cb86470d6e)))))) (q (q (q (q (q (w 0x16da02fc05f00d5 0x23bc2b280610dd2 0x17c1bb83cb0ea2 0x7424a85070f1a) (w 0xf2c2db405f80d6 0x1d4626f854080d7 0xb22421c2eb0efd 0x1e02423c2cb004a)) (q (w 0xbac2d04851861e 0x125e0c0849690b3 0x6d2145c17f0515 0x12b42c141b582f6) (w 0x126e0c0849a8b07 0x7e2144c17f0511 0x5f40fe41f982fa 0x7ee0be81fa83fb))) (q (q (w 0xa1a0dcc17b0371 0x5fc142428782fe 0x14ae255852a850b 0x13ca277c4a909dd) (w 0x12a427844f38952 0x218e0bf888489e3 0x213a374c17f0dd1 0x128426c484f8b82)) (q (w 0x15b6252856c89b3 0x136a1c4c3610711 0x128426e44db8942 0x15be252856e89bb) (w 0x145a0d0c1730341 0xd9420945178946 0x7960ba81e48827 0x12421c3c361070d)))) (q (q (q (w 0x5e4247449182f2 0x124e0bc8492891f 0x25ea316c5c30c59 0x171443b4865810e) (w 0x21d619988d090d3 0x1fda43bc2e91199 0x17144c8488592b6 0x227e1a788ca911f)) (q (w 0xed2454c5c51361 0xba43ac43b586c6 0x232e1a488ea8eb3 0x26e2466c3631345) (w 0x170c4df48d186ca 0x173e2e7800091ab 0x22e8c5d10001 0x173400045cb8b96))) (q (q (w 0x17362f981828003 0x60a2f9c5f50305 0x17e40c145f58bee 0x60e2fd81828bef) (w 0xda214dc6130535 0x18ec1b445f98c6e 0xe66324839886d3 0x107a1e3c64f078d)) (q (w 0x1bbc2df441f8cba 0x16fe37585be8bf7 0xe621e3c6e1078d 0x1b6420f43998db2) (w 0x179631985e4883f 0x17c22f7c6330bdd 0x1b7434245f18c66 0x18ce36e86408c27))))) (q (q (q (q (w 0x172a2f3c6dd0bcd 0x1b7c2f945cb8dbe 0x17e636f85f88be7 0x18e22fac6d30be9) (w 0x1ac434346378da6 0x635880008c73 0xda22fbc6b10bed 0x19d42f543698d62)) (q (w 0x18ee33a865a8bd7 0x18f22e7c6750b9d 0x18c42ef463d8cea 0x178631885e08bbf) (w 0x3a2e8c6310ba1 0x614007417b82f6 0x6060c0800e830b 0x3a0bec17d001d))) (q (q (w 0x1d6c007417f82fe 0x19063b3800e8c63 0x3a324c76d001d 0x1dd4007464f8ef2) (w 0x1976399800e8cb7 0x3a33ac77d001d 0x1bd400746858ee2 0x1e0038192801f)) (q (w 0x64a005c00b0325 0xd9c248400d801a 0x123e1b3848e8327 0x64a248c3670925) (w 0x127c2474193893e 0x124624f8490891f 0x21ea249c4a70935 0xebc372449b8b86)))) (q (q (q (w 0x194e47b86528d0f 0x5fa358c3491085 0x1512369c00b000e 0x1740fd46d987a6) (w 0x164c45a84368dbb 0x1b8621189948dbf 0x10962ae84250ac9 0x18042e3812103c9)) (q (w 0x80c1e1863d119e 0x1194025838106f6 0xf8427c84ff08be 0x22544a5867107c6) (w 0x1e0c3c585bf10e6 0x14aa0f2c3af0e9e 0x1b962da86018436 0x1bae1c0837b0c69))) (q (q (w 0x1052377c33f06b9 0x122c2b246f58186 0x1d6e2e8868a8e67 0x1c48147678326) (w 0x9743b6c00b001a 0xd6c1ae82f705e2 0x101439947718f1a 0xa0407782ca8e67)) (q (w 0x1de619985b68eeb 0xe0e03c838307c9 0x10da3bec37907c1 0x1b7a43dc46111f2) (w 0xb441ad46df81be 0xbcc17c876c916b 0x8fc0a948e58f1a 0x1ac6358878082a7))))))) (q (q (q (q (q (q (w 0x25b2475c87506b5 0xb441ac48f58a1e 0x244e06f8436921b 0x11924adc02102f5) (w 0x1b7a4b6c3e30092 0x159c2a746df85b2 0x25ee31e869a92df 0x123a4bec5190d71)) (q (w 0x8fc29c475b8eb6 0x1626168858906be 0xd7c1ad821304cd 0x1b542c4859492ff) (w 0x162636a858f0d66 0x264612e832f06b9 0x15f4372c6e50b61 0x265628e85429327))) (q (q (w 0x160a4cfc2ad0b6d 0x270c22f49a3855a 0x26c611f835c9353 0x268e2d889a30b6d) (w 0x14542da801d0c01 0x1e341bb857708ce 0x1e4c1f78795005a 0xe0402588d08c03)) (q (w 0x79427f883107c6 0xfbc3a7878b075e 0x21cc32c80dd12ae 0x1e4424a86ec83cb) (w 0x18f4344819303ca 0x163c24084d508d2 0x229c43988411126 0x1e5c3c1878b0f0e)))) (q (q (q (w 0x12bc3c283ef0f2a 0xeec3c987970d02 0x18063c287890c02 0x11b42da83430e69) (w 0x224c240868188ce 0x26e63c983ef10e6 0x26e24dfc3cb0a0d 0x1e243c286010ace)) (q (w 0x19fe233867e8c03 0x15024dcc5250f12 0x14944dc848107d2 0x13624dcc8731126) (w 0x156c34c8497095e 0xe541f584050bf2 0x15dc340848108be 0x7044dc8377082e))) (q (q (w 0x23dc449858f098e 0x37443988531082 0x1e343c883af114e 0x1e243c287830f16) (w 0x1422340c52d0f2a 0x155c04d834703f2 0x11b428a85b70e6a 0xea44d049b988ce)) (q (w 0x25d41f486509387 0x122c24a85570f1e 0x17c00e87970f1a 0xedc4dc89c28aaf) (w 0x10142ab86b90a0e 0x1e5c340801d00be 0x1e1c3ca87890f0a 0x10d409086ea876f))))) (q (q (q (q (w 0x156c1348405061a 0xddc0f1848b084a 0x1e0419284fd09f2 0xfc2da850f0a4a) (w 0x119c235841d0a2a 0x1d3c3c1878b0f1a 0x145a01fc3af0ace 0x145627f84f90406)) (q (w 0x156c31b848b0d56 0x101420383ed07d6 0x224c01f845f0902 0x176c45888f712ae) (w 0x17ec45380dd10e6 0x14b43c1878b075e 0x26fc35c403f8ace 0x1e4400e85571286))) (q (q (w 0x1e1c1db8567007e 0xede3ca87890f0a 0xcf42abc78d0ed9 0xede1db86008ca3) (w 0x26e233809b0b6d 0x119402780a90ba1 0x1742300c3af09fa 0x155405588cd12da)) (q (w 0x197c2878601091e 0x18f404e87350d12 0x119c235846908da 0x12041bf837b0702) (w 0x19644498435086e 0x22c436188f712ae 0xfbc45380dd10e6 0x1d3c3c1878b0f26)))) (q (q (q (w 0x2ae3c3840b0f0a 0xe0423586010139 0x10d421b845f06f6 0x37445888f712ae) (w 0x1e4420b83af114e 0x143c292851906ee 0x1d3c3c1878b0f1a 0x105e3c2840b0cfe)) (q (w 0x1202340c3af1341 0x224c21a845f07b2 0x37443988b111ee 0x2ac20b876d914e) (w 0x2ae3c287870816 0x20c41c4c0170711 0xb220bc3ef07c6 0x70426c496d87de))) (q (q (w 0x12342a588530b1e 0x1aac28a88a71082 0x10242fc86370d32 0x3744ab83af0d02) (w 0xebc24684f88813 0x136628785190f22 0xeda28ac40b0ed9 0x1912055c7890156)) (q (w 0x104402480170ba2 0x118c41883e3082e 0xdda1dbc3ef08be 0x1bda20bc47308ea) (w 0xfa41f8854504ca 0x2ae35b80aa88e7 0x1e1a31bc5d30d5d 0x1202322c6810816)))))) (q (q (q (q (q (w 0x11ce439889308e6 0x3744ab866709f1 0x190c1c44667875e 0x11e42fc83e307c2) (w 0xfac2044389889a 0x1c5a204c48107da 0x11b4228873502da 0x11360ab84870912)) (q (w 0xd722fcc6b712d9 0x14dc11f86438686 0x175c2a489a30a1e 0x1134055836d0b7e) (w 0x119c1f788731126 0x1e5c2fc846d0e6a 0x11ce28c8472889b 0x1adc23984090f21))) (q (q (w 0x1e0c3c588731126 0x102622687930f2e 0xe22239c26506b9 0x146426c8791075e) (w 0x11a423587830f16 0x19644ab867f0886 0x10243cb887301ba 0x268a1c4c44d0f26)) (q (w 0x18043c844d986da 0x1d3c3c1850f0a32 0x180426c80aa8c03 0x10d41c0837b013a) (w 0x255c3c3840b086e 0x21cc06e803b0ce2 0x119c2a487830f16 0x1e4c204846908d6)))) (q (q (q (w 0x150a055c389089a 0xf9a1c4c5450746 0x23342e384630092 0x124421c84b70032) (w 0xfac31e88cf0d12 0x23dc32c88930902 0x37443988b112e2 0x1db4203840d114e)) (q (w 0x11363c7840986fe 0xf9a04fc5f9013d 0x13661c08439002a 0x13c1f683eb11a2) (w 0x224c23184fd0902 0x22c447b89570cb2 0xebc45380dd10e6 0x1e2c287809f0f22))) (q (q (w 0x1adc3c3876d0e9e 0x102424a878e813f 0x17c1b5838d0d72 0x1d3c3c1878b09ea) (w 0x10263b684050f2a 0xf9c27f837f0325 0x13642e38049009e 0xfac31e88cf0d12)) (q (w 0x224c231848107da 0x22c447b89570cb2 0xebc45380dd10e6 0x101c04f84090f22) (w 0x1e2c3c3876d081a 0x1adc055874f0f06 0x27e4228790809f 0x15b2204c4950a0d))))) (q (q (q (q (w 0x17e62c78595052e 0x180621a84591061 0x1e3c0c981e5013d 0x1e2c31e86890f2a) (w 0x17e4263837f0f06 0xde41bd83690d9a 0x22c442086590c02 0x1e0c3c588a710e6)) (q (w 0x1bb204fc46908d6 0x1a2431e838d007e 0xebc27c848b0326 0x1e2c28785190f22) (w 0x1e54234846b0f06 0x1e1c04f87930f1e 0x1e5c055804f0d6e 0x3744ab88a71082))) (q (q (w 0x11b439a84670cbe 0x13f43c8403f809e 0x21420f2c50f0a32 0x7942db809b064a) (w 0xf9c1f688d10096 0x116422d84d907c2 0x22c44ab8659086a 0x229c06e88730bb6)) (q (w 0x1e4c01f837f0bf6 0x1d3c3c58787013e 0x13c23584670f2e 0x157201fc6b70156) (w 0x58c1ad404f8af2 0x2ae0d084b6813f 0xf8402680150ba1 0xcec2ab41a187ca)))) (q (q (q (w 0xda61a1809e83cb 0xf0c346445b85a2 0x1a7233fc5330a72 0xfc3c4468d8ba6) (w 0x1bb62b3896a807f 0xe7e262839f0979 0x1212428c3330641 0x259c44442b5856a)) (q (w 0x10241e586b892cf 0x15642d94975892a 0xc8414f82889343 0x22243c949a38646) (w 0x2fc16549b987de 0x271629885909387 0x10d24e3c37f0869 0x83436e49c9880a))) (q (q (w 0x184c0c949cb863e 0xcbc0f78320939b 0x45405980d2939f 0x6fc26d40b38226) (w 0x2746132835e81a7 0xd624e9c97b09b5 0xa40da49d585d6 0x191a014c4bd0976)) (q (w 0xd7a4ebc4bb073a 0xf3c41b49d985f6 0x7342ab4837884e 0x150c2bf85a50426) (w 0x14644a184df0b6e 0x15fc17e855693b7 0x19fc263859d0b4a 0x106c22284410e2e))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c3c584870912 0x277e17d85a493bb 0x167a4f0c1bf13a5 0x16da4f1c57f05ca) (w 0x16d24f2c521066e 0xa224f3c57f066a 0xc744f4c321017e 0x229c361854e93d7)) (q (w 0x27be26384ba93db 0xe041f781a10875 0x2bc30f88cd0f26 0x123c2a785550ace) (w 0x274205874f095e 0x1e2c1d5863d0d12 0xbb42ab40af8f06 0x14841a385b685db))) (q (q (w 0x142c1d489a88a9f 0x155c35c820d0916 0x159c2bf81cd079e 0x150c23385a51112) (w 0x14644ed84df0c3e 0x123c4b7461f8816 0x18f426386890b3a 0x11ec300837b0cfe)) (q (w 0x11b439a854f13ba 0x1e2c233846b08d2 0x102c25784f50f06 0x11ee30f879307de) (w 0x117c220843f015d 0x1b0c23d851508c2 0x1acc32c803b0ce2 0x177443988a70cee)))) (q (q (q (w 0x1e543c4803f0816 0x265c0f240af89ea 0x2bc3c341e58b6a 0x11ee17785a4815f) (w 0x13ac2a181cd0b49 0xbe42d2461f8a32 0x143c29984c70cff 0xfbc32f861f0f26)) (q (w 0x15fc2ab861f0f26 0x11b439a854f03ca 0x1774359803f08ce 0x131c44441e58f12) (w 0xfbc25a87930c3f 0x23340d0801907d2 0x10fc05483ab013a 0x118422f843b0882))) (q (q (w 0x1e2c205837f0a2a 0xec32c874f0f06 0x229c4b888730ce2 0x155a4b7c7950f12) (w 0x25bc3c349a98afe 0x2be057878f03ca 0x79638b80df0efd 0x25be1a283470aad)) (q (w 0x119c23687350b6e 0x102c1c783b693b7 0x143c4ed868112da 0x1e4c1f788310a66) (w 0x1e0c25784df09ce 0x131c1d7803f0e9e 0x19c432c85dd0d66 0x1e24057879110e6))))) (q (q (q (q (w 0xdfc3c3438f8f2a 0xe3c3c7848d0962 0x1e443ca88a712e2 0xbb21c7c4c7015e) (w 0xe444f042ed8a4e 0xfbc41885370a66 0x1e2c28782ed0f26 0xbb625785850f06)) (q (w 0x150425d83e90ef9 0x276c0e384c0876f 0xedc3c9883106f2 0x16742d2857f05da) (w 0x210a176c46908d6 0x16942b3855104e2 0x143c04d87810b3a 0xbb43c7848d09f2))) (q (q (w 0x1acc32c86c312ae 0x177443988a701ba 0x1e441d784930f2a 0xe3c01f8789015e) (w 0xe3e29485b685db 0x2bc3c886450f29 0x16d2057c2ed0f12 0x119c236873512de)) (q (w 0x11b42a7873485db 0x25bc2dd43b788ce 0x119c236850f0e6a 0x1acc1f7896d0a66) (w 0x137c27385dd0f26 0x10f43c484c70b2e 0x26e2294c03f015e 0x9c4c7464587d2)))) (q (q (q (w 0xbbc0d584c3059a 0x1e1c28a83b70aae 0x2bc21e87950f12 0xede01f852913c6) (w 0xedc3bec49313ad 0x5521dbc529015e 0x1cc06a8843822e 0xf8c21b846502ae)) (q (w 0x196401d86710912 0x25be2ee88730cee 0x1cd423385190cbd 0x384466465f88da) (w 0x180421b838106f6 0x21cc4b786590076 0x1454234865f0f26 0x1e2c32287870816))) (q (q (w 0x10f43ca87890e9e 0xedc3bf8529015e 0xede05785290efa 0x1e1c28ac40b138d) (w 0xedc3c788730076 0x2bc3ca8789087a 0x1060208514815f 0x15121dbc49513ad)) (q (w 0x25d40fb452987d2 0x16d200ec4e5003a 0x193424344e58436 0x197e28785b28c8b) (w 0x1df615283410aad 0xdda4b7c8930d49 0xe342264975879e 0x1e2c27a805f076e)))))) (q (q (q (q (q (w 0x2bc2a4874f0f06 0x113621e876d080a 0x125c1bf89c90ab5 0x56c4ce476d8f1e) (w 0x122c42e84b09373 0x30c21a855d0cca 0x1014210841506fe 0xe9400e805f0f1e)) (q (w 0x1e1c2b8843d098e 0x196401d8600803b 0xdfc21e8873089a 0xfc00e83b70f1e) (w 0x1e4a1dbc787015e 0x11341db84671286 0x2bc01f8571003a 0x25b200ec7890f0e))) (q (q (w 0x137c273879305da 0x2bc01f8571087a 0xbb617c82ec876f 0xfa43c989330ccd) (w 0x1a04240896d080a 0x2bc01f8571087a 0x743c885dd0cee 0xedc2cf82ed076e)) (q (w 0x1db4057803f0ae2 0x10f4439803b0f0e 0x74057803f0ae2 0xbb6472859e803b) (w 0x197a00ec01d0f11 0x177435985330efa 0x131c2d0899707de 0x2bc00e85710b3a)))) (q (q (q (w 0x149c2d943b7807e 0x1e4c472877d089b 0x15c42d08997076e 0x7601f80af003a) (w 0xfe2ad86f50ab9 0x13ba057c32f06b1 0x159c2cf43b783a2 0x199e2be83768c03)) (q (w 0x244a37ac5210b65 0x264c1bb476d888a 0x244e32685368efb 0x1212499c15d0ded) (w 0xd0432848499092 0x264e1b684768ca3 0x66626881990965 0xae24e4c3330639))) (q (q (w 0xfa430f49db8a9a 0x277632885b48c3f 0x26da4f0c2eb06b5 0x108422b49f185f6) (w 0x27d6130855693e7 0xd724fbc29f0509 0x27e612e85450436 0xb2a4fdc16306b9)) (q (w 0x138c4d649fd81da 0x2186430859493ff 0x12221dac3bd0769 0x12221dec5330c9a) (w 0x78c27f4a018886 0x1a4634884889407 0x14aa502c03b0d8d 0x193429c4a0786e2))))) (q (q (q (q (w 0x10da326c3fb111e 0x102c21a4a098816 0x7600e87849417 0xd6a450c8a1061d) (w 0x15fc2d04a0d8ca2 0x13ac2cb89dc941f 0x28462bf85b493bb 0x149c13085570ca2)) (q (w 0x27764ee85410a8e 0xddc32883d30b65 0x1e341d284eb0b2e 0x149c1764597884e) (w 0x27742cb85410b52 0x17143c985c30f2e 0x16d4292866685db 0x13a427586510b6e))) (q (q (w 0x15fc2d345978f1a 0x149c13088e50aae 0x26a2333c5410a8e 0x19442a285b304ba) (w 0x14f447283589353 0x13ac32889a90a4e 0x1e5c17686678cce 0xbb62e287930b86)) (q (w 0x26a62db89ad0ca1 0xddc47284290b3d 0x165c4d485250a4e 0x1e5c3c683a1106e) (w 0xbb42e287930b86 0x16cc216837685db 0x13ac2cb8651079e 0xe863c683a30a76)))) (q (q (q (w 0x155c2cbc57f0b65 0x150c4d6825d0ca2 0x20de2d583588f1b 0x23942ab857f0b3d) (w 0x167a4d4c25d04c2 0x26a429388e5106e 0x27762bc85b4906f 0x1a92509c5790b65)) (q (w 0x9744fa4a158cb2 0x285e2ed830e93eb 0x16d42d382f90ca1 0x37c3364a198742) (w 0x286e2e187968cdb 0x723c6c8370f19 0x85c2d942ed85da 0x28762e2801c906f))) (q (q (w 0x1e4c33383a10f19 0x16ca176c2ed143a 0xbb450d43a18552 0x8fc1ac401d803a) (w 0xfec489888e85db 0x135c16e85948f1b 0x47c2304a1b8b7a 0x287e0f88320943b)) (q (w 0x1432510c15d0e6d 0xc642b24a23892a 0x340058754944b 0xfc437c4a278f4a) (w 0x28ae12b82369453 0x289a516c46d1381 0x10842ad4a2f800e 0x7cc19044218852))))))) (q (q (q (q (q (q (w 0x28ce12682389463 0x16d251ac1fd046d 0x96411d4345868a 0x28e6420858e946f) (w 0x10d2490c8b31241 0xc7251dc46511f2 0x1d5251ec33504f6 0xee251fc12d0256)) (q (w 0x29062868509079a 0x19ea479c8f307c5 0xcc0af84890732 0x1e963d28a2e9487) (w 0x97c517c2f706bd 0xcfc19d8a26948b 0x291e178835a944f 0x96c3774a498676))) (q (q (w 0x292e141831e8ddf 0x1e92526c33b06b5 0x1572527c33f0676 0xd7a528c27b0aea) (w 0x69c11b4a5382d2 0xcbc19687a494ab 0xc8405f831c94af 0x1e740428a2894b3)) (q (w 0xfcc37c4a5b8efe 0xbdc3d24a5d8f56 0xd041af8a5f85e2 0x9c42a84a6186ba) (w 0x2996151828894c7 0x5fa533c50f0a6d 0x8e2534c0bb003e 0x18341144a6b8422)))) (q (q (q (w 0x29b61e484028c1b 0xa12537c0bb02fd 0x29c62b2855b0546 0x268a100c201124d) (w 0x6bc16649a383e2 0x5f40bd823c94e7 0x13140e581b494eb 0x23a41864a778976)) (q (w 0x1896312830a91d3 0x11da53cc28b0595 0x16d42d98a7b87a6 0x29fe138855294fb) (w 0x154a540c9111031 0x22e41124a83925a 0x2a1e13882b6950b 0x127e1b3849f124d))) (q (q (w 0x251a544c9570d1d 0x14ac2d94947853e 0x1896312822a9517 0x2a3601080230989) (w 0x1c02547c4c70a69 0x3c45374a9182d2 0x26ea549c2cd0592 0x19c49349bb87d2)) (q (w 0x12342a8406780ca 0x10842b8803e952b 0x148419b85b2952f 0xa7425486d31533) (w 0x16844cb859d10c6 0x15742ad80c3152e 0xf342864a978ae2 0xdfc1f243cd8a12))))) (q (q (q (q (w 0x2a761f985389537 0xef62e283ef0779 0xf8a54fc51d0a11 0x17140844aa187de) (w 0x25864b085fa8213 0x16f423681d708c5 0x2a9612a870c9547 0x205400580070c9d)) (q (w 0x93c1248006954f 0x93c12486d29553 0x2c00388a49557 0xd244524aad8f76) (w 0xd243d047558eaa 0x194c1f14aaf8f6e 0x5ec11b465388c6 0x2ac6005800702fa))) (q (q (w 0x2ace0f880870471 0xd740aa83170471 0x2ad60b3808901d6 0x2ad455987691561) (w 0x110c1d788a8956b 0x1fec236880d1022 0x1ae42a187610fba 0x55419880730e86)) (q (w 0x59c074812b06ba 0xdcc25484ab1032 0x22a655a800d094e 0x256a55ac8930d8d) (w 0x15e11c823700ae 0xd724adc40b1381 0xbc4454832f02ce 0x155a454c2f705f6)))) (q (q (q (w 0xd7452b832f069a 0xbc417488a902ce 0x59c53048a985ee 0x345564a6185d2) (w 0x29841a48758956f 0x1dfa3acc8a902ce 0xd241a58a5f0492 0xdd401f48a985d2)) (q (w 0xa24530c4a7095a 0x21d255cc31f0da6 0x1d6445488770492 0x210435b85929577) (w 0x16cc24385670cf6 0x1cd404d83fb02ba 0x16f419081290f12 0x1bdc3b887930f2e))) (q (q (w 0x155c106821704b6 0x1ade23385b68137 0xea41d7850b0f51 0xfcc1a6807b0ca6) (w 0x45c3d086b70f3a 0x96c3d586f90642 0x297c10682171322 0x21dc55d809b069a)) (q (w 0x1d641aa834f1152 0xbec17882e905a2 0x296402b409b85ee 0x1d660068ab08ca7) (w 0x79c329c6530641 0x16cc21685828ee3 0x2a8a454c5b710ef 0x612558c3af07e2)))))) (q (q (q (q (q (w 0x5f20c2c0870112 0x47c5584abb8112 0x21264248592957b 0x1a4a55fc15d1561) (w 0x1a4e2de83f1075e 0x1312560c39f0715 0x125425e4ac3892a 0x2b1e152831c958b)) (q (w 0x8da564c0c10abd 0x2792565c1cd038e 0x21de19b852110ee 0x27aa4f2c3790989) (w 0x108c20a4acd866e 0x25964b28582959f 0x16c2272c4e50b61 0xdcc1ba84ab08ee))) (q (q (w 0x14842844ad1895a 0xc8256ac1eb15a7 0x2b1a56bc1e712a2 0xfec3f14ac7853a) (w 0x2ac43db4ad987e2 0x1efc3d986fb0e72 0x2b7608b812d15b7 0x2b6e08b812b15b5)) (q (w 0x19744528ab111c5 0x2b6c00786850eba 0xb3a56dc11715ba 0x56c38b4add82f6) (w 0x16f45164adf8e6a 0x1d342288710945b 0x2014228872295c3 0x1bdc558879095c7)))) (q (q (q (w 0x2b963c487350f0a 0x28e2de83f10145 0x57c573c3fb11a9 0x1bdc3c7879315d3) (w 0x1d52575c7970e2e 0x1e923aac089010e 0x1ce2556caad0692 0xd243dd4aed88da)) (q (w 0xf8a577c00d0f4a 0x14642a14af191e2 0x2240e381b895e7 0x64a57ac239046e) (w 0xebc1f04af78d16 0x2bee1d783e295f3 0x2240428087001d 0x12144b784fe95fb))) (q (q (w 0x25be2de846d075e 0x1a57fcab10e85 0x226a580c2f305f2 0x16f41f88ab115c2) (w 0x2ad42a9489b875e 0x1e941a688e4956b 0x2b8617c82f305d6 0x2c0e4918289063d)) (q (w 0x2c163c4834d0f41 0x1d344138ab10e1d 0x16f44244b078fce 0x1eac1a687929613) (w 0x1e7c1a687869617 0x2c3e2b88836961b 0xd740e6820d0aad 0x2c4e2b885b29623))))) (q (q (q (q (w 0xc82046c08d1411 0x2b8452b835d041a 0xccc1ae4a5785f2 0x248c52b82ff039a) (w 0x28942864a578136 0x88c25b87a7092a 0xdec34583e50922 0x23343d485d107da)) (q (w 0x118c1d483af0762 0x1eb4478889d1072 0x1034203840b0cee 0x11b45168485080a) (w 0x4a4008873702b6 0x111452b8117147e 0x1d4c3d187a10f3a 0x16f438c877f0f36))) (q (q (w 0x1e12111cb0d0136 0x10e42318393119a 0x17bc459889d0202 0x103420386830cee) (w 0x111456f887b090a 0x1d3c3c582d10b7a 0x2c3404d871701be 0x445828129022e)) (q (w 0x88c1a6812d1206 0x2c1439a846d0256 0xe4e111834d0252 0x248c1998b1110a1) (w 0x88e1c98223069a 0x1be215ac5bd0569 0x4321c9c6f7069a 0x3ac01c81130856)))) (q (q (q (w 0x43611188de8073 0x88e1ae83170469 0x8d61d883ab11a1 0xd6c488832d1551) (w 0x26c3938b008857 0x14aa215c2490856 0x16cc0f9887b87a6 0xaa45638a258b6a)) (q (w 0x1c7c55f872a947f 0x26c37887230e22 0xc5c1ae835b04aa 0xbfa52bc11703e6) (w 0x10ac18e809b053a 0x694086833306b6 0x22452b8239047a 0xa7418f442b821a))) (q (q (w 0x1c9c199835b1552 0x55401280eb0476 0x10ae08680890856 0xa7c0e28a610da5) (w 0xc8c56b8239047a 0x4b40f889a30642 0x3a40aa49a3821a 0x26c46f40e98256)) (q (w 0x2986117885094af 0x3419682790635 0x9e61178249049e 0x236a18dc15d0d25) (w 0x295457a46938256 0xd741978313001a 0x9e41af8693053a 0x43404387150256)))))))) (q (q (q (q (q (q (q (w 0x1a4e2158a570e4e 0x4ac0aa80bb11b5 0x295c4d1871495c3 0x1a4c57086930856) (w 0x93c05d8ab88857 0xd7418f8ad71246 0x1a4e086815506b6 0x21c38a827906b9)) (q (w 0x4a419886930112 0x9e6215810d0e4e 0xd5a55cc37f0145 0x4340948a610662) (w 0x298613c809b0856 0x5544d180eb14e9 0x9e4530812901d2 0xc82074c10d0856))) (q (q (w 0x1a4c13cc35d045e 0x10ae08681290662 0xc6c34281f31481 0x1d740c0876508da) (w 0x2240438afd0cba 0xc6e215810d00e6 0xc6e18d83330d25 0xd6a349c8951061)) (q (w 0x2a9a4d1c32d158e 0x9244d18aa9120e 0x8b41ae490780ae 0x6960d28907062e) (w 0x2aa41ad82a90abd 0x203441283170632 0x694111886b047a 0x88e0f9850c834b)))) (q (q (q (w 0xea40d281810d0a 0x102c33b889d08c6 0x11144e08485080a 0x2aa20d2c11702b6) (w 0x241e0f980571346 0x29863a1865d0e8e 0x1fb43f889071121 0x129c520880c920f)) (q (w 0x2bd602b89a31552 0x2bd20d2c46d0349 0x69447187ff03e6 0x4b40a88a61120e) (w 0x10ac074810d0b7a 0x56c55841518636 0x19c1ef8090834b 0x10e421b84fd014e))) (q (q (w 0x22cc34f80ff0062 0x1af435985e50bde 0xfcc223865f0a6e 0x20143f487db02b2) (w 0x1f2c3fc87031002 0x2c1a018c7410ec6 0xdac545406788a2 0x13d407a802b0086)) (q (w 0x93c12b824904aa 0x10e06f89b48057 0x226c033879d0fb2 0x3d42de8ad902be) (w 0xfbc021406789ea 0x1c2c380815b088e 0x1bcc37c870f0dfe 0x1fa406f80308087))))) (q (q (q (q (w 0x19c02140318f42 0xac1bc80310b7a 0x53c4d181d9045a 0xd6c1688b010552) (w 0x16f4554828d065a 0xc6c08b842b01d2 0x8fc044801102a2 0x43412b824904aa)) (q (w 0x1c1457f87dc8057 0x1d0c38287fb02b2 0x10ac07482550056 0x4340a8831b022e) (w 0xc618b835c8057 0x43418d802b00ae 0x3c0ac8ada8057 0x3a4086830104aa))) (q (q (w 0x10ac32e815109ea 0x10e18d812d0056 0xcbc1968acb0eb1 0x2bf40d2875c80cf) (w 0x29e0968765022e 0x10c05380310471 0x4b40a8802b0cba 0x3a4086842b0636)) (q (w 0xdbc25486468057 0x10e570802a8063 0x4ac086833304f1 0xd7a015c0430056) (w 0x2b24525404385f2 0x16cc43d85b4814f 0xd6a07fc2a901d3 0x1e32086c32d147e)))) (q (q (q (w 0x8ea0a8c45102be 0xb24537801f004a 0x10b44ba41a5859a 0x16841d284ca84f3) (w 0xdc4201431b8b3e 0x10ae1f7848687bf 0x132e11d805903f9 0x7340e381871596)) (q (w 0x1af62ac84988d3f 0x1d8e21a88bb07c1 0x250a3fcc33306b1 0x11da43dc519133e) (w 0x9e42db489b879e 0x1b7449142798b66 0x241e17c87f891c7 0x167a4bac5190b65))) (q (q (w 0xebc231499f85f2 0xffe1ff83769347 0x166c0ea83a509e5 0x292e0f084fa947f) (w 0x8a2530c4e70979 0x111c36f48999132 0x29be17582c88dbf 0x217e246885f0b7d)) (q (w 0x1c62088c09b0221 0x1e7a545c7af088e 0xd2438c8349088a 0x2b2617585a49563) (w 0x2c006817b1525 0xd7c15682131552 0xbac48885a106b6 0x2b862218a8095b7)))))) (q (q (q (q (q (w 0x2bd622184450e61 0x1fdc57fc4510e41 0x10f456d8af595ea 0xb9c1af4b079562) (w 0x2c1e5588b07049e 0x2872588c2eb15e9 0x1d3423683fb03ae 0x11143ec41d78b7a)) (q (w 0x11143954b158e3e 0x2c66222872e962f 0x2c6e124834106b1 0xa8c2b8828b001a) (w 0x5340a5890b0596 0x2c4457a891110b2 0x2c1c5588301087a 0x16602c823690b3))) (q (q (w 0xb3416480bb0515 0x1c5c22287869563 0x155a42cc34b10b2 0xd7c10982ab039e) (w 0x3b4088811306b6 0x26c21e877f02ce 0x1d845708aaa8557 0x44416582a1016e)) (q (w 0x924127843d01da 0x44604d816706be 0x1e9415685a11185 0x93c1ad843d0222) (w 0x26c0b3835f0492 0x21641a4834b0556 0xb54135857a8223 0x7d60fa88808543)))) (q (q (q (w 0x155202cc0590475 0xaae2058a09140a 0x21660e881cb0475 0x2c04005800d0d09) (w 0x220617c82f3101a 0x287a119c2330645 0x8b419048c3825a 0xdfc4da4a0586b2)) (q (w 0x10f42d28af4943f 0x69c01887589557 0x125c0d387588063 0xccc5024ae1894e) (w 0x2aca502c17b0256 0x4b4461815506a6 0x6e424980309187 0x248c15f887d03e6))) (q (q (w 0x51c56b831f0642 0x4ac0bd4031838e 0xd541a880309567 0x552018c8c3140a) (w 0xc646180311566 0x12841b0837b13a5 0xbec198835a9187 0x119c4ae853693a7)) (q (w 0xfbc2ee896d0d66 0x98412e87a492bb 0x96c12f87a4940b 0xdac1b884569567) (w 0x297e1748a5e960f 0x2912524c16d1491 0x110c57f4b1182e2 0x274e0b689d295ff))))) (q (q (q (q (w 0x28ca369c00d0da5 0x2bbc5564a3383d6 0x127e0bc849e955b 0x21da215c5c50855) (w 0x6340864877831a 0xc6e488831a821b 0xe255ec15d1579 0xdfc46140398312)) (q (w 0x25b62e2896c9187 0x290a3c6c5c50f19 0x170c34843f987f2 0x5462e181508d23) (w 0x29a2c4c5c10b11 0x1401c40a78506 0xa0e12b89a88073 0x199a1fcc44f07f1))) (q (q (w 0x17144ae46679432 0xfc403d83e492bb 0x246405749a986fe 0x290e3dd8ab69433) (w 0x192a55bc4c90b11 0x289a577c1110b7a 0x26c1af835b049e 0x57c0ae87190e6e)) (q (w 0x2bbc08885bd0912 0x1dfc04286f90112 0x190a513c3490696 0x56c37c873704aa) (w 0x293c5104b1d82be 0xd6c12a824f0df2 0x2c7438c809b06be 0x16f433b8aef0912)))) (q (q (q (w 0xd241a5877f0222 0x2c7619e835a949f 0x9241278aad0136 0xc041a4834b0efe) (w 0x93c19e8aac963f 0xd2c3bf82491643 0xd6a591c3490602 0x1e342878b230742)) (q (w 0x2ab458f871902be 0x92412786f90f56 0x44411f825504ae 0xd24180834b0efe) (w 0x2c8e4a88aac8743 0xa9459181c70475 0x1dfc1d0835f06ba 0xe861a483010696))) (q (q (w 0xde40ea81c70985 0xf943cf837f0f4e 0x2c8e1a48a4f11e2 0x2ab2592c40b1459) (w 0xd741528b230682 0xc043ce807306be 0x249a591c3490742 0xbc0e180470416)) (q (w 0xa340af80930122 0x2ab438c85370a72 0x9241278b1f0f56 0x175c591823f04ae) (w 0x1be4341867d0bca 0x21451383e3014a 0xe84039879d0eaa 0xd2c3bf83010b7a))))))) (q (q (q (q (q (q (w 0xd243d187530f36 0x2332023ca4f11e2 0xe041f2420b880e 0x134c055407980f2) (w 0x8d423140ab8f4e 0x11b408f89c10743 0x1d4c08885bd0f42 0x1cdc0ab889d0f46)) (q (w 0x5a437c807902c6 0x293c4788349008e 0x211424a863e89a7 0x1eb424880ab0c7f) (w 0xd2c55e8a0b0f52 0x58c39b88391166 0x19ec1cc84c7071a 0x684345803315de))) (q (q (w 0x28c03b85cb0bfe 0x23c40b486f900f2 0x3643a9879b149e 0x444269837b136a) (w 0x59c38c81570b7a 0xc045578349008e 0x11c4104885a8067 0x314099813108de)) (q (w 0xcc3cf40478232 0xce1a4879d0692 0x4442de811f12b5 0x4c624684b28157) (w 0x2972099c91906b1 0xca1ccc25504ae 0x5a4514446f87de 0x84442c8aad116e)))) (q (q (q (w 0x1eac2a285470472 0xd2c3bf839908de 0xcc1f483490602 0xcc52d83490f3a) (w 0x155a019c3490696 0x1514254821b0eb2 0x22dc17383998a8e 0xcc1a5835f06ba)) (q (w 0xfc43c2446f87d2 0x11bc0b486f709a7 0x21c51a446f8696 0xd622ffc90b0346) (w 0x1d643aac2e3067a 0x149c28c85ff144f 0x1bcc1f8873c8bff 0x28d610881fc9453))) (q (q (w 0x151425485ff08dd 0xfa401983010a8e 0x8dc02c8a3488df 0x28d617183588bff) (w 0xb8c3ac4a4f8eb2 0xdfc25a4a5b85ce 0x266e077899a94bb 0x12dc577c68b0921)) (q (w 0x22cc41c81a10a2a 0x1204331867711e2 0xf241dc41a18b7a 0x2c8e0a5835e963f) (w 0xcc11d8b278586 0xd6414f82ca9653 0x151a595ca5b0eb2 0xdbc1b984a90806))))) (q (q (q (q (w 0x7a459480811656 0x206019890b0472 0x7a61b984ab0d71 0x7f60fe8b2b094e) (w 0x8444a889d51211 0x6bc4858239031e 0x2c9c0fe49098476 0x242c040890903fb)) (q (w 0xcc180823b0472 0x1e541c6805e8103 0xeac1d8840511a2 0x118c4e080ab00f2) (w 0x11b4478889d15ca 0x1bdc39a8677023e 0x5a40b184890f12 0x4442de815502ae))) (q (q (w 0xd2c3c3878b0e9e 0xd74173865080bf 0xcc0a583ab86be 0x11b41d04b278696) (w 0x2c9c02f43a1823e 0x289a040c46f0102 0x1e143ee890b1212 0x206019834b0102)) (q (w 0xc0402e81fd0065 0x8ec11c890b1212 0x1e5a0fec0810066 0x242616882eb0b2a) (w 0x289e17382e30aad 0x51c1a583ab0065 0xd7419f8a26964f 0x2c9a594c16306be)))) (q (q (q (w 0x25a2040c08103fa 0x149c33d85431082 0x289c56f87970912 0x16f4168809b05d6) (w 0xd2c23780330222 0x12a4255854283fb 0x25a63aa803288df 0xbac56fc14d06bd)) (q (w 0x150c1c481af09e2 0xcc107821b046e 0x11bc4b487590102 0x25a60a6835c89e3) (w 0xb32278c08109e2 0x68c1af8b278292 0x20401984f105ce 0x2ca40fe8ade89e3))) (q (q (w 0x204019834b09e2 0x7f62b8859e8103 0xc6a278c5710635 0x2c9c11d4b29835e) (w 0x52c1664b279652 0x2c9c32881cb1657 0x15c4175859f06be 0x275401980810696)) (q (w 0x242c0064b278066 0x2414f86e9041e 0x1e141f9805e8dd3 0x8e43c986f71217) (w 0xb2c14f828b0dd2 0xc040b481470296 0x2c9c04080330696 0xd7c2c28a8113aa)))))) (w 0xd7c0a6803305d6 0x145c03305d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,11677450286),(20,8560329705972183711912),(21,102816552321087),(22,576511335744536638),(24,6899870505321450553478),(25,12214329403),(28,6789163015433541066887),(29,3514711),(30,4722645739035850850330),(31,134156727894228),(32,316947410474810426097557692478),(33,136901010202784),(35,212523987676051520521823810262821524929403831109967884),(39,133605830860978),(42,136905506963666),(43,792729753094414482),(44,96768768655499),(47,430849682850030276133840740411),(49,4722645738485490991130),(51,68915745429568572125208746),(53,129756131057852),(60,12322816898391328563207),(64,132502962823227),(65,12349317273),(70,316947410068982056475947171862),(76,38689426653311919024750614),(77,12416393279),(78,15052993570294320398402),(79,12617973917),(81,26599282932372098632523790),(83,1099011912359174291),(85,284754017687187868919112400925),(87,102816686669997),(89,534854176828936409132123234440),(92,846779546229465235),(105,13282196222757367775281),(110,27918336062),(116,1099010266178748588),(121,3547447),(123,38690090731581227435180057),(127,8855491101059899105452),(132,1657386792527921231),(133,12987084355170455519257),(134,1080966727054254240),(136,5973205051),(152,13208386729564038815782),(153,9150431837357253959832),(155,121508115734677),(168,4464621031972453687313),(169,10737885233),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,99517547561103),(201,194621209362531),(204,13208413748962376736809),(208,79328026303971237401526926937509882722072114858573842),(210,6789226074625692450954),(212,132503769120937),(218,819750800968704134),(219,1035923583082487942),(220,1035927981128999046),(233,1585386374436716624),(235,41209232222370326661176285113025298449),(242,6715398552734161813527),(244,15772459234),(250,1062978716488294539),(251,136905507045596),(252,837765199746654346),(253,1053937981860438154),(254,136905507012792),(256,16616688737389691836617105506075492358),(261,16617195862012035674642712044056494086),(273,1058470170803527855),(281,6899884020519520125071),(282,2028466291749516073564784185065478),(305,824256049930616982),(316,1062974870412394684),(321,1121528813937106990),(322,837769598330101906),(323,1089973376620331187),(324,1089971177462849682),(325,136901009334331),(333,129359342613637189834522644),(336,38690090618989587483500566),(341,34760233285634986286137366),(346,27808540869951695685419030),(374,12617973809),(397,9187577558973266985127),(418,134155184021661),(436,1507485),(449,12322888955985366491143),(451,12027664488512367419398),(452,132506990485680),(455,120960037912749),(457,819750799357239312),(460,72845455328595368381579310),(463,127008761258150),(464,470967413014440845468985085879665553547270),(469,824255500510298158),(474,262467771954377678683050688518),(475,1080992019110232241),(478,4169450606598625550368),(483,126034501605920164077453324),(486,129207784546474),(495,117112015749264),(508,4722834897367763984401),(511,8892357580805304320145),(512,1121529913046130869),(516,1094504467595583690),(521,12470404365078758055954),(523,125359158263965),(527,127243722573444371188432916),(528,133605831155925),(530,133605831123122),(533,1585329197416046624),(550,134156593365165),(557,1286201),(567,16175112368),(569,132503768924305),(573,1121523865061089449),(583,194620672491619),(584,194621209395299),(585,16242262243),(587,15705358563),(588,16242229475),(589,193524852006992),(591,29922832695026112912244742),(613,70729023428980979902275750),(617,95662947811345),(620,103375480398456633684475911),(621,13282196222757367775272),(622,13282196226605859799080),(626,16376365229),(631,1080992019110232232),(632,9187573055373639614631),(633,1117024664621220008),(650,103367400792108542938767439),(651,1639371844329504812),(660,132506990280785),(661,1080994218401956012),(679,129207381631133),(683,810743601982406702),(694,1675403390463148084),(695,1675405039931916340),(697,576511335207518240),(701,4722645736836559159318),(705,1117027414004367540),(708,124525262923408076350095440),(710,911162559004888571988586995760),(715,136905036890293),(735,28455206974),(739,14351864145614343323654),(740,129758143275051),(741,14499438098204019736582),(742,14315123789751604543522),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,3449143),(747,3481969),(748,12654745688531666354198),(749,3547451),(750,27717009470),(751,3350793),(752,3350799),(753,3514641),(754,3547409),(755,3186967),(757,3318039),(758,101166412464273),(759,3547417),(760,3547421),(761,14499591230488700059682),(762,14647165183078376472610),(763,14794739135668052885538),(764,931043344366741608341088960596),(765,28992077886),(766,846779546028261515),(767,8744810635517526139046),(768,136904768422005),(769,3383599),(772,20335034430),(774,2596428235151315378489095767769102),(777,3187043),(778,3383607),(780,153521189446297461233054695446),(783,132506922590289),(786,153522700935622380045549748238),(790,1693419988129865753),(792,80273610948675),(793,3187015),(794,2028448957264014187361744988487686),(795,13466573562360965169186),(796,3285347),(797,3318099),(798,14942313105852063088706),(799,1094503917638443208),(800,80273610948709),(801,11812470941),(802,1661898637418561568),(803,127558852821192),(804,1035908187906162790),(805,1585355588111106128),(806,38689795660251534928904209),(807,1089951383434608754),(808,103915527143470),(809,846779546095444138),(811,1855553421395492896),(812,3514703),(813,1080944184179867760),(814,702641815480746012),(815,16376103021),(817,38689020824942297481789462),(819,75264635367607107358933038),(821,12987606835951565471824),(822,2332704912893443004169322554933273),(823,4722780864068645797914),(824,3514715),(826,1116972981198831736),(831,136904768684201),(832,38689574245281106435366974),(834,1053922586415644778),(835,100949254004974105169363023),(838,13318999609771288756258),(840,4464634540574997348384),(841,1914091969341636678),(847,1053944579802652841),(848,2973999),(849,2974043),(856,9187316319954550644782),(859,15839232093),(860,129758144512204),(862,134705611301043),(863,3383667),(864,3039535),(865,3449203),(873,1026919683100868776),(875,12550815901),(876,1085489020191482032),(878,1053937981860438171),(879,38690090862199362336251929),(880,133605831188693),(881,1585388573459939408),(882,1099010266179010764),(883,12322934004626561294410),(885,16617114724944771795730637837180223498),(886,14765482101),(887,95118494507153),(890,134156190711981),(906,684627416971264024),(921,133602608963667),(936,1121528814205984976),(938,12282405040),(940,8412526042313250930856),(941,262474119589653374185372729350),(942,80273610948686),(944,98967590600790),(945,26599578134329822517215302),(946,80273610948698),(947,282281160218219458583758716934),(948,125903880405126),(950,1540278906819895321),(952,846779546095444141),(954,133603012305043),(956,15839494331),(958,75264487762133718606119112),(966,4169450597799847788561),(978,819754099772031030),(1020,12550865072),(1047,1639370194860736556),(1048,1504264403250921542),(1049,196819561537603),(1050,196819561537571),(1051,134153036505261),(1052,3383655),(1053,132503769030816),(1054,2941231),(1055,1117024659184681049),(1056,3449209),(1057,87970997714971),(1058,1094503917638443206),(1059,101167352135815),(1060,38690090862202111517982752),(1061,38690090808152316772089881),(1062,38690090862199911957856288),(1063,13872496542763753201752),(1064,12550750362),(1065,4722911482202137542712),(1066,23690477630),(1067,576509136184262688),(1068,128104850071694),(1069,2028448957264014187371642338213922),(1070,3481959),(1071,38689869460746876463071270),(1072,4722911475605067776056),(1073,837771247731761298),(1074,129204361674891),(1075,3023183),(1076,1585329197147168785),(1077,1058448728514674830),(1078,91277699689437103546294314),(1079,1094478076094898346),(1080,131951865233501),(1081,28723642430),(1082,102816753746073),(1083,1117025764266959021),(1084,91277847263391892245962766),(1085,132506923532469),(1086,1094477525801844870),(1087,316949224232551299505336025136),(1088,1121524962492252266),(1089,1085496714558021771),(1090,1116981224045748279),(1091,16375980203),(1092,132506923630800),(1093,136905506832562),(1094,132506923581642),(1095,1585329197147226129),(1096,80273610948694),(1097,3514721),(1098,3481935),(1099,132503500562592),(1100,12359597778953730048014),(1101,121510263660700),(1102,3383643),(1103,8523422686684984516783),(1104,12802319643320634392602),(1105,3416379),(1106,837749804301860922),(1107,28186771518),(1108,1117025764334076084),(1109,14765367456),(1110,3481903),(1111,1876188),(1112,3449175),(1113,3383639),(1114,12617777209),(1115,12148146336),(1116,3547439),(1117,2810191),(1118,103365838479520),(1119,11745468576),(1120,1040432131183337622),(1121,297137346941367964621597106216),(1122,2892119),(1123,11548112178695171801122),(1124,851277642123919406),(1125,18136064257745605194104854),(1126,2028466290842674116885172300431366),(1127,14315123807345938333762),(1128,2028466291749516060052333485178886),(1129,1876156),(1130,36574175471417936736157721),(1131,136905506881720),(1132,102816686686381),(1133,12550815898),(1134,103366643826827),(1135,12550865056),(1136,78624410157102),(1137,70729060363004822636822699),(1138,1121498023719174190),(1139,132503769120943),(1140,153522700935649406041897353242),(1141,846779545826885785),(1142,136905506963634),(1143,1094504467595583658),(1144,3383631),(1145,1589814654229102606),(1146,13577871088677286715472),(1147,3416411),(1148,2842967),(1149,136351656714294),(1150,16174653600),(1151,1089997560506671187),(1152,13208413754460270542886),(1153,783706608773414958),(1154,136354877939814),(1155,136901748457641),(1156,930986829114055171012054155310),(1157,3529520601907448170698414687109137),(1158,12617908281),(1159,16644964481),(1160,16711983288),(1161,13023977838920902246448),(1162,316949224232533276310196650032),(1163,94904624722236330264092698),(1164,1116994424628682904),(1165,3039547),(1166,1418697662014439474),(1167,136903694680169),(1168,12655042961844489355320),(1169,102816753819802),(1170,3122240455364105195389349438561857214248787978),(1171,2028404384168011861222355525255174),(1172,13873000952519625441336),(1173,13208332681418425950255),(1174,3416435),(1175,34760417784597621097512998),(1176,11142630591742628675622),(1177,783705503086944285),(1178,9150422825756194070571),(1179,129207784136843),(1180,1085497266260017296),(1181,129207784038539),(1182,132506923581610),(1183,134705007132828),(1184,14764908605),(1185,134156593750236),(1186,13651108582383788974135),(1187,14765433011),(1188,12617424989),(1189,3481963),(1190,2974011),(1191,15839494325),(1192,103915594293390),(1193,94904919870141509616984090),(1194,13355929156954310008879),(1195,3416427),(1196,2974007),(1197,316947410068982056475947171866),(1198,6936484726856498004016),(1199,14764843069),(1200,4722645739035850850346),(1201,1085497268072218825),(1202,9150688575525389566132),(1203,108207753244613107694452806),(1204,12617908367),(1205,16376365243),(1206,508957341333971006),(1207,2170460491344738048905030718980125),(1208,3449191),(1209,1026942225639637192),(1210,134156593750204),(1211,75264635363109006095352008),(1212,1121515066820534441),(1213,13318999627365622546498),(1214,132506923581644),(1215,8855265913380808163472),(1216,16616688732438838669006218255830958086),(1217,9150431837357522288792),(1218,1094477526070509718),(1219,136905573728361),(1220,102815948423322),(1221,12349448352),(1222,85767678812187),(1223,14564253830),(1224,132503701921952),(1225,121509726724252),(1226,1085496718383251629),(1227,136905573990569),(1228,18112759891526742782501742838389424141),(1229,101167352160403),(1230,576511335744389152),(1231,136905574121641),(1232,1094504467058360499),(1233,12765628834750780792858),(1234,127007620407462),(1235,1099011915513651410),(1236,12322888959833657434129),(1237,100063276326966),(1238,132506990739625),(1239,1508776250088030288),(1240,12617777201),(1241,1121528813870252208),(1242,38688873246482259215908886),(1243,103366442328217),(1244,4722780862418035908633),(1245,132502963167313),(1246,134702725243050),(1247,1062978719844114637),(1248,38689020838453646253621274),(1249,828762947153215635),(1250,930969599633468180381940777009),(1251,12618036865563303231567),(1252,12550815914),(1253,70729097265498520244568235),(1254,213862662848611),(1255,129205167038618),(1256,132503500488849),(1257,136901748301977),(1258,136901815623856),(1259,127558852821209),(1260,136901010129049),(1261,767558189680284468151704805398),(1262,133605428265141),(1263,136904768684185),(1264,136901815623840),(1265,136904768413877),(1266,127008760971335),(1267,136903963140277),(1268,73146948904729977818603690),(1269,8929070911221921120426),(1270,4722888963654916128830),(1271,127008761233513),(1272,136901815410841),(1273,119311173222552),(1274,1085466478122483758),(1275,851282596369686674),(1276,132505111208096),(1277,12617908381),(1278,101167352135833),(1279,132506990731433),(1280,12987084355170120368160),(1281,13355924648406880313355),(1282,1085467577835462710),(1283,1080994218402029740),(1284,12618090910408166268950),(1285,12618090910408166268998),(1286,828758000223387694),(1287,136903694680245),(1288,136903963148469),(1289,133606502006965),(1290,2974031),(1291,15975159623998677270554),(1292,9150427333757626589336),(1293,113643491664796120766554137),(1294,12765561280206010277917),(1295,316943783143931241201653776406),(1296,819740897712545809),(1297,1094503917571096746),(1298,73753330280427306270163115),(1299,833266548055834670),(1300,85771571306524),(1301,132502896591014),(1302,27506309392519592814026778),(1303,96768365953177),(1304,1058449279075868826),(1305,1085496714558021774),(1306,103366375415984),(1307,1085463728604979342),(1308,15532735037343984844888),(1309,27506309415048039130251290),(1310,133603213615274),(1311,131957033476281),(1312,129207784259722),(1313,837768498281513018),(1314,92919471218833),(1315,103366241026201),(1316,12147990681),(1317,13355929156955920621615),(1318,101167217770653),(1319,68915708518061078327165096),(1320,1121529913046163637),(1321,12349472913),(1322,1040428282691272873),(1323,102815075868735),(1324,103366643761299),(1325,8412548564159745613996),(1326,13208337187767973437478),(1327,101716369547318),(1328,1121523315976249510),(1329,13651113095330338922551),(1330,1103514961828012178),(1331,13577871061738244931632),(1332,98416425296010),(1333,1067449880455520398),(1334,114912589840528),(1335,136901480038566),(1336,8966135548799832473746),(1337,1040432681274695830),(1338,788210208669253766),(1339,8523413684433464967302),(1340,73146875104243433853862034),(1341,130306960687260),(1342,134154647208092),(1343,13651113095329265180727),(1344,15369437304),(1345,1878064824006098994),(1346,15975159617400802197542),(1347,93695994050526330485137446),(1348,2974055),(1349,9150404799260976144438),(1350,127008760782983),(1351,13577853047339735679024),(1352,10805231632),(1353,101167352037514),(1354,13651113095330943262770),(1355,1121529913650462902),(1356,134156190703789),(1357,12322888959833724805134),(1358,111225898279992691517685777),(1359,1085496717980573866),(1360,1504264403250921486),(1361,27506014208585616442236954),(1362,1089968428347703312),(1363,8929034874177625145458),(1364,1026919682966675591),(1365,127555698098265),(1366,6863008549519725232191),(1367,102266795933759),(1368,8929061902373466046630),(1369,819754100107386934),(1370,1589834447854387250),(1371,124525262923408076282986576),(1372,255042247670909146303851274254),(1373,788223952833077386),(1374,32342123337931754699989009),(1375,32342123337931752686698513),(1376,1040455772092547206),(1377,1094503917571063974),(1378,1094503917638443174),(1379,102816753819818),(1380,136904768684215),(1381,101716571013289),(1382,8929066404873380405418),(1383,14832787602),(1384,1876124),(1385,129207784284330),(1386,129207784300717),(1387,842269349196808334),(1388,16106790929),(1389,9187451426843928101024),(1390,6752310054184538947718),(1391,12349472911),(1392,70730536080009972552138919),(1393,136349643128921),(1394,579408532414743909003314855962),(1395,36574175471404740985954321),(1396,4464621029224211488785),(1397,614090803521011477914552041518),(1398,837755298839748666),(1399,224308023345251),(1400,1860030631871332366),(1401,132506923630768),(1402,16644243545),(1403,224308023312483),(1404,12322906976431257542726),(1405,12322906976431257542670),(1406,96217066496016),(1407,10201538649),(1408,1121521663957368967),(1409,73146948904731627220058258),(1410,100067235807295),(1411,14564303000),(1412,36574286102347181608861728),(1413,1080963977804906559),(1414,100067235774527),(1415,1121529910495944877),(1416,11342651537),(1417,136905507045564),(1418,10201276494),(1419,1053925882802675799),(1420,1089954680358510679),(1421,12349464749),(1422,12349513888),(1423,14027415690),(1424,57128607985339099164016703),(1425,12349472919),(1426,284753715345052500817749450778),(1428,75264635363083714307678375),(1429,101167352037537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2073540,get4 s2073540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2073540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e24055c46d0155 0xd2c39a87950f0e 0x2c9e56c870a8dd3 0x13ca596cb290599) (w 0x2aea597c4bd073e 0x296c0f584930502 0xb3c1738b2f094e 0xcc1458081059a)) (q (w 0x2cc611d8059046e 0x2cc400f80ef02f9 0xcc11d823700b2 0xb3453482c8803f) (w 0x129c24b81eb14b6 0x29a602c82370476 0xa0416780bd0ac9 0x16411b823b1576))) (q (q (w 0x2f6019801f14d2 0x8dc11d820f12d1 0x214574870492d3 0x1c9c40888091032) (w 0xb4404d896914b6 0x7c14580810066 0x5241ab401f8476 0xb341648ab1053e)) (q (w 0xcc18080bd003e 0x2ae4387401f8476 0x10e205ec7e70fee 0x16f41bf84c91242) (w 0x24862de8a1e8293 0x266c006496987de 0x2ba457e8950943f 0x19d43b487150eb2)))) (q (q (q (w 0x5523b4c65b0c92 0x1da4043823900ba 0xd043b0408786ba 0x296e1a087588ed3) (w 0x12d43b4837f0fba 0xd7426485891072 0x68c4048a5a8b13 0x29a6019801f035e)) (q (w 0x2143a6815b0179 0x1d644a8833f00e6 0x29a42c488190e62 0x26c0ca828b0222) (w 0x7c0d1835f05c6 0x296a05ec35d0066 0xb8c1ae80bd1022 0x7c01981a306be))) (q (q (w 0x8641ae40bd8102 0x1c2c050c0850142 0x20443f1800d07e2 0x284006421987d2) (w 0xfbc1fd87dd0dfe 0xfa40d680870432 0x6bc0d182e305a2 0xcc00f835f0586)) (q (w 0x26c040828b017a 0x11b4381408786be 0xfbc1fd86fe8143 0x204593808702d2) (w 0x68205ec08702d2 0x2af423687f306fe 0x1f4c3b981950222 0x68601981af103a))))) (q (q (q (q (w 0x28b40d0840d0fe5 0x4443f18801023e 0x2043a4870b02ae 0x21c0b48163003e) (w 0x240447f4219817a 0x19dc41c88b3086a 0x1ff22c4c5bd0912 0x29a640f8a5b8156)) (q (w 0xdfc3f280ab0fb5 0x1626088858914d2 0x1f9c41685151009 0x19dc45985891042) (w 0xcc0d782190912 0x444145801f032a 0x2f404381570b7a 0x10d439984b68b13))) (q (q (w 0x44441087e706fe 0x47c1d08a2c8e67 0x1f7c38380790ffa 0x128426484d50ed6) (w 0xa0416887330b2a 0x23c40b485890eea 0x19dc41c889d1166 0x864244867b1082)) (q (w 0x7c0ca8033035e 0x55c2de81110516 0x20ba140c0bd010e 0x1abc24683e3075a) (w 0x127c2e987f500ee 0xb4416d82070eea 0xe0c25985390a66 0x1c0450d84c911aa)))) (q (q (q (w 0x1c843f787d90fee 0x2104140875f0fd6 0x19ec47888390bae 0x29424486770cfa) (w 0x65414581110b7a 0x55c019801f035e 0x2f4043816902ce 0xf1402340778432)) (q (w 0x1142b485cf013a 0xe0c25288910fea 0x91416f87d906fa 0x174c2f9860f0c42) (w 0x81c0de82970306 0x20d429c85330b2a 0x175c42089011066 0x12942f888f11072))) (q (q (w 0x1a0c33b867d0cf6 0xd2c2de84890d22 0x6b40ca83490222 0x1fba052c4c90066) (w 0x916019801f035e 0xa2c12280a50fed 0x2f40438157003e 0x2012052c0770432)) (q (w 0x10da055c82d0156 0x152c02285cf01b2 0x1c7c3f2875d0306 0x129410381bd052e) (w 0x20cc41a837f070a 0x12cc29c85330b2a 0x16f42648901109e 0x175c33b88391166)))))) (q (q (q (q (q (w 0x29a433d88410cfa 0x65408885bd0912 0x2ac01981af035a 0x59c0ab828b014a) (w 0x21c10c80bd003e 0x1b8401f40a580ee 0x122c28785b10157 0x213c25985330ace)) (q (w 0x2872140c5bd0992 0x1ff416fc46d0742 0xfe21a4c76b100e 0x1e41a484d506f6) (w 0xa0439487df0e0e 0x227441c85d71082 0x19dc33e867b11e2 0x65408885bd0912))) (q (q (w 0x29410c80bd02ae 0x6bc043816702d2 0x2a140c033003e 0x1ccc15f82771636) (w 0x122433b88b31072 0x16f414088190cea 0x68c0ca828b0222 0xcc00f81af035a)) (q (w 0x1dc05e808702ae 0x13dc1f14281814a 0x1a2c02384910116 0xdf410385d3093e) (w 0xe0c48084b30a72 0x17c447888390bae 0x19dc33e82dd05b6 0x12241de88d50d06)))) (q (q (q (w 0x1fac39087d90e02 0x16f4022875f0f92 0x2f40b381950222 0x2943fb84c90a92) (w 0x7c043815702d2 0x86414082450516 0x6b403b82811122 0x1cfa023c033003e)) (q (w 0x19dc41c890106fe 0x1d343a2873d0912 0x58c05e8219008e 0x65414581110b7a) (w 0x55c019801f035e 0x534485401f810e 0x2043c981470296 0x7c1a581690dee))) (q (q (w 0xd2c00f80330756 0x141c03081f8803f 0x118c3c440478a12 0x2b92030c82f077e) (w 0x5a4355806109ea 0xd6c2fa815702c6 0xc9418182090526 0xd2c168878b0e9e)) (q (w 0x1de064885a80c3 0x1cd438b813505b6 0x1d3c0ab816302ce 0x1da040c7830f16) (w 0x3b409a8717052a 0x71437b82cd02ba 0xd0c328873504be 0x1e2c3a7808106b6))))) (q (q (q (q (w 0x117a03bc2d10f06 0x48c1d784d911a2 0x1dc3c387850f12 0x1e2c3a785110a26) (w 0x22cc34185f10066 0x135c26a80610696 0x8fc33e85d70a6e 0x19dc478889d003e)) (q (w 0x1de08885bd0902 0x102c1d484090f29 0x1cd408f8a1d08c6 0x1e443c3878906d2) (w 0x22741a582d100ee 0x175c29b850f0cee 0x8fc08884810cfa 0x1bda03bc5bd003e))) (q (q (w 0x194416f825f00f2 0x16cc3c387850f12 0xd2c3c5874f003e 0x21e1a785b28103) (w 0x227447880810e69 0x164c2b3850f0cee 0x175c29b867b1082 0x8fc08884810cfa)) (q (w 0x2061a585bd003e 0x159c04083430b65 0x210426a80770b26 0x175c29b850f0cf6) (w 0x8fc08884810cfa 0xa6a03bc5bd003e 0x2061368327018e 0x18d2045c68d09b5)))) (q (q (q (w 0x3141e28065002a 0x40404a80930192 0x20404581c30206 0x24c00a80fc80cb) (w 0x2c408d85cb005e 0x9b414a8553026a 0x18426d808b0d32 0x8fc08880650382)) (q (w 0x12bc3c1878b0e9e 0xda439a87950ace 0x96c37b815703fe 0x59c38b801f0aae) (w 0x2ac40d5865106b6 0x131c4f1859f0ae2 0xc043cb86b10066 0xe3422b402f8696))) (q (q (w 0x19441ad8167005e 0x278c2b88ab10356 0x1ac4564859f0852 0x175c29b80770f2e) (w 0x17bc2f8889d0d7e 0x19dc33e88930bca 0x4442de84810d06 0xd2c180801f047e)) (q (w 0xd6a017c4c70066 0x97c12d8651144e 0xfec37b806182d2 0x13042ac85b080cb) (w 0x1e344da850f06f2 0x3b43c3871702be 0x2ac416682c901aa 0x289c1338189038a))))))) (q (q (q (q (q (q (w 0x14b411f81110b7a 0xcc00f830100ca 0x1ada03bc34b0dee 0x18403b8213042e) (w 0xcc032802f08ce 0xbe263834b003e 0x1ba4572838d0c7d 0x1cd40ae811f05be)) (q (w 0x1e24263878b0e9e 0x1e1c4788079113a 0x99437b878507e2 0xd2c00f802f0f26) (w 0x1e60b18a4c80ef 0x1dc0ae846d0cad 0x1e241f880790e6a 0x1bdc51385570f0a))) (q (q (w 0x1e4c132825d04c2 0x7c01985bd005e 0x19429c402f8696 0x7c11f80330b7a) (w 0x242203bc02f0696 0xd2c01981110b7a 0x122403089328103 0x19403b86bb1126)) (q (w 0xcc08885bd0f26 0x27d4032c34b003e 0x22e1a58735003e 0x5340a3805f0f09) (w 0x134c1a58a0d0296 0x7c03282650dee 0x22c0c4834b0e6a 0x289c12e806480bf)))) (q (q (q (w 0x1cd4019801f00be 0x2104040405f8696 0xbc03b83690d6a 0xbe1a5879300be) (w 0x98451380790aad 0xcc02f802f04ba 0x2832017c34b003e 0x7c12e8a2704c2)) (q (w 0x1ba202fc34b0066 0x17c0a582cb04ee 0x155c03c873502ba 0x97413086f7144e) (w 0xd2c00f803304ca 0x26c1758aea80bf 0xbc1a5803305a2 0x140788a7880cb))) (q (q (w 0x15c455881c5036e 0x13243cb89e30b3e 0x19f42eb8539098e 0xda439a815d111e) (w 0x18437b83fb00ca 0x8fc01981110b7a 0xbc3c78301003e 0x161a5805f0f26)) (q (w 0xbe54981ad02f5 0xfec1f782550dfd 0xba02fc005003e 0xab42cf4061943e) (w 0x1de17182c680cb 0x124a040c4c713c5 0x9dc164408b84ee 0x29651c86b4812b))))) (q (q (q (q (w 0x20b205ec65f0a6d 0x29d2062c81f0992 0x2aa400580c7801a 0x14e207ec249049e) (w 0x8fc08885bd014a 0x1922052c05f003e 0x924554800b001a 0x3c41634101849e)) (q (w 0x16f448a4103835a 0x17c00f823f0222 0x20241718100826b 0x6de171800c8203) (w 0x1c005800d0ce9 0xb8c17581ff9032 0x1312103c1cd0492 0x81c01942199582))) (q (q (w 0x270a103c005003e 0x175c533424581de 0xa0640c806084db 0xcc140891100c1) (w 0x141278249040e 0x10a422b4061803e 0xa060768ac90b3e 0x1aec1ad88930c95)) (q (w 0x131c2778539113e 0x8fc08885bd0502 0x7c127891100be 0xcc002852d040e) (w 0x175c04085388503 0x4442de84890cfa 0x2c019805f047e 0x81c12780611222)))) (q (q (q (w 0x55c00f80050492 0xd6c1d280648103 0x2c140808115b6 0x92410380331222) (w 0x18400f8005049e 0x2c1038b1c80cb 0x18412480651032 0x20600f8005049e)) (q (w 0x14e43f381c11185 0xefc2f785d7124a 0x47c55186830cfa 0x101c43489b50f1a) (w 0x55c0b181d70e9a 0x201439887f70102 0x1dec3eb88170e1e 0x16f406a80ed00ca))) (q (q (w 0x17c11f80330222 0x114002801f04aa 0x102c3fb404580c2 0x1c3c0ab816303ae) (w 0x9dc416880504aa 0x18412488190016 0xb2c00f8005049e 0xd6c1038033008a)) (q (w 0x92440c800b053e 0x14030801f049e 0x81c01980450596 0x2ca4151800a80cb) (w 0xb3416580651222 0x9241278061008a 0x1400f8033040e 0x296c3a240458a5a)))))) (q (q (q (q (q (w 0x14e426480c50fde 0x16f424d867d0bae 0x161402f801f047e 0xd6c030c157008a) (w 0x29cc1658277053e 0x1401982e300f2 0x1aec449866a80cb 0x29cc40484c90a72)) (q (w 0x8fc01981110b7a 0x12ac256804500be 0x93c12480650016 0x2022040c005003e) (w 0xb4409a84c90c8e 0x129c1b784a90102 0x92402280650016 0x19600f8005049e))) (q (q (w 0xb3c25e84a70da5 0x131c2648101035e 0x11401982d1026a 0x7c002824f0492) (w 0x5540b180608103 0xbc1188775048a 0xcc0408a73059a 0xba030c01f000a)) (q (w 0x19403082e31336 0x1c32030c0050066 0x152c2b0872f10d2 0x95407684b30916) (w 0xb14002801f032a 0x1aec44988390066 0x1acc4598437080a 0x159c088806101aa)))) (q (q (q (w 0x1ca2032c045014a 0x194040c70710d2 0x7c0d7825501da 0x1aec4498033000a) (w 0x202032c11100c2 0x1aec44980650992 0x95407680450222 0x184002801f035e)) (q (w 0x52c1ad40658066 0x202407e833d0103 0x16f403285390992 0x8c4022805f047e) (w 0xb0c002801f035e 0x21a2032c0610066 0x132429c86bb1126 0x19438087210fde))) (q (q (w 0x8fc08885bd035e 0x184076804500be 0x7c00282550066 0x20614f808080cb) (w 0x4d416882c900c2 0x2960328033008a 0x202421c837f0fb9 0x44405286d30ec2)) (q (w 0x93c124806101aa 0x14e435988b3000a 0x16f402f801f047e 0x11409a82d10592) (w 0x2a02fc0650066 0xbc25388650116 0x1614296805f165e 0x93c124806101de))))) (q (q (q (q (w 0xb44164801f000a 0x1940198045026a 0x2024040800a80bf 0x404164824f0492) (w 0x3c43248065003e 0xcc002806101de 0x17e022805f0992 0x219417180950925)) (q (w 0x2cbc25381810016 0x924127806500be 0x161403080ef01e2 0x7c019852d008a) (w 0x124c10c4045800a 0x2c17182c904ee 0x17e0d7800310ca 0x196c01782e31551))) (q (q (w 0x2a4a017c2571022 0x204402f802f036e 0x6bc12b8249049e 0x1861d784fe80bf) (w 0x1400f805f0065 0xfc4490405f808a 0x2b40d0886480cb 0x5744e086631046)) (q (w 0x47c23683f1157a 0xdfc03c88010e92 0x16f400582e30fe6 0x93c12480330222) (w 0x207440882550e16 0x1412b87e300be 0xba02fc045003e 0xcc07e82e31336)))) (q (q (q (w 0x7c00282571022 0x1da017c05f008a 0x196c077800d04ea 0x17c01780890462) (w 0x204412782490066 0x11400f800504ae 0x7e0f98652800b 0x212a017c4511611)) (q (w 0x1d62019c5bd07e2 0xc7a022c32f065a 0x14643bc405f8dba 0x15142bb889a80ef) (w 0x22e29385b68103 0x25629389650899 0x602052c2110639 0x129c003800b001a))) (q (q (w 0x44613986d28203 0x2ba09ac00d02f5 0x93c1ac41a18492 0x16420ebc2f9036f) (w 0x6ac24c42078992 0x91612c82388463 0x42a13ac18d01fd 0x21bc43b410b8b7a)) (q (w 0x160a140c32f03de 0xa2e07488a9140e 0x114414ac3fb1099 0x109c2d0429b8b7a) (w 0x84c02c42c38afa 0xa2c10b88a8858b 0x6be0d782c8858f 0xb6e0f9824f14a9)))))))) (q (q (q (q (q (q (q (w 0x40216ec2710571 0xb7e2cf899f05e6 0x1c6a181c335063d 0x1c52193c0050056) (w 0x1c393800b001a 0x1c34243498e4e 0xd2e406800d0016 0x5f21bec1e714b1)) (q (w 0x1d721c1c00d000e 0x1f74006800b000e 0x1f7c0ce879c871b 0x12cc5448a4a8743) (w 0x23cc24143ab833a 0x1e021d6c07b075e 0x167a1e2c01d000a 0xfe61ac85b30a7a))) (q (q (w 0xa2204c2c91409 0x1b04112449b89be 0x12340ce84c18aa2 0xac4138849b0c92) (w 0x5ec080823f0812 0x1412e855703c2 0x24f41a5831d114a 0x2c0038aa702fa)) (q (w 0x15fc08086d3001a 0xfe42b384ad0ae2 0xd6412e81a911ce 0x154426386008353) (w 0x67442e86c30966 0x19243148627091a 0x87c0f0849b0616 0xfe613882b1000a)))) (q (q (q (w 0xd2c1fc8a2b0aad 0xccc5218325127a 0x1b4c4768aa702fa 0x2c003817b0202) (w 0xd042c28a81001a 0x1e921fcc1a9067a 0x1c0bd83f90592 0x2a0400586d3001a)) (q (w 0x6a419e83410b0a 0x167c2d589ac87f3 0x6a61fc81a909d6 0x1bec3d9846d0759) (w 0xeb63df87390f6e 0xfe6002834d0f31 0xc7433383ab1485 0x5f428783510eb2))) (q (q (w 0x14f426382eb0f4a 0x1924246859b0b32 0x34003864f09be 0x12ac36988ed0016) (w 0x1464293834b0202 0xeae0d482f905e6 0x6745258959056d 0x290c1cc82710813)) (q (w 0x143c1688333155a 0x14ec29e82eb0f4a 0x193c26f8649091a 0x23b4005800d000e) (w 0xd2c08084ab0da6 0xbe417985190a4e 0xeac1ae43998352 0xc421d5c3990a7a))))) (q (q (q (q (w 0x23940f08a4b129a 0x1d9432e811f0eb2 0x290c13883ab082e 0x12341cc831d155a) (w 0x14f427484df0c92 0x5f417587a50a1e 0x1c32785190696 0x1b4c476800b001a)) (q (w 0xbe429381010956 0x8da1ccc1a905e6 0x5f40bd85570506 0x149c006800b000e) (w 0x6a417c82f30956 0x123420442838732 0x290a1d5c271069a 0xa432483ab1392))) (q (q (w 0x5f41cc8283043e 0x1c1a588ed0c9e 0x40400586d3001a 0x143c28c85270f4a) (w 0xbac17982d10956 0x25ea141c1a905f2 0x6fc26e83bf0832 0x13fc2aa85510722)) (q (w 0xeac11284b3096e 0x2174456848d03c2 0x185c496861b1296 0xd340ce8271056e) (w 0xe4449e88808723 0x2a9c4e48a430733 0x1904318864911da 0x1614296817f02fa)))) (q (q (q (w 0x40417587a505a2 0x5f60d482f305f2 0x7e44768399154d 0x1614296830110c6) (w 0x40417587a505a2 0x87c0d482f305f2 0xeae19985b28733 0x1f3440483990f76)) (q (w 0x5f400384ad093a 0xa0c0d482f905e6 0x22040438af282fb 0x218c4768aa70722) (w 0x1f3440483ab1486 0x2c256849d0952 0xb442c2852d02fa 0x40417587a50506))) (q (q (w 0x21e0d482f305f2 0x12a42ce837508ad 0x3425682fb06de 0x6a417982f9010e) (w 0x404175821f0936 0x21e0d482f305f2 0x155c12b846f0eb1 0x6a417c82f3010e)) (q (w 0x28244628482810f 0x11320bec0df088a 0x9740d485430b32 0x21e14180870682) (w 0x15ca141c07b0fc9 0x11444ce43998b86 0x1d92204c72f0b86 0x34003865d08da)))))) (q (q (q (q (q (w 0x574007449b8016 0x2c00680070cba 0x5740ad86f0893b 0x4f4029807089a7) (w 0x170c42b40538282 0x135e0028a8689ab 0x13763d48afb0f39 0x1922007c00b001d)) (q (w 0x2024005800d000e 0x13de0ce84d689d3 0x17ea29dc00d154d 0x674410454b950a) (w 0xfc41d645578f5e 0x1ce437d815d0f66 0x8940258200875b 0x5a41ae404b8452))) (q (q (w 0xf6002803c8403 0xaf22b0c1ef15a5 0x162600280a904de 0x29fa2cdc4e70cfd) (w 0x12a42ce45cb8816 0x9541ae45e5895a 0xc7415f82368bdf 0x1401587b2857f)) (q (w 0x91604282448be3 0x118a2f9c25b06b9 0x80c41746019142 0x80e29c853507ea) (w 0x183e16b82d50ba5 0x862310c1b11121 0x2244484631951a 0x18fe0d38a608c6b)))) (q (q (q (w 0x1d82320ca170bf5 0x1052324c253049a 0x1d82325c565084a 0xbdc3b0464f867e) (w 0x29241ae835f067e 0x132c52a465182da 0x9243b04657834e 0x197e3288a49049e)) (q (w 0x135219dc33b0c9d 0x1682327c7f715ea 0xa52333c57505e6 0xfc4327429595ea) (w 0x92414e87608cd7 0x19fe1ae835b049e 0x1a0e14f829d11cd 0x149c2db8389082d))) (q (q (w 0x1a462b389288d1b 0x1a6600283070af5 0x1aae0ec8195046d 0x2872358c1bf0b21) (w 0x10642b746b588da 0x1afe03982388d6f 0x18a360c5270ec1 0x144a946e98246)) (q (w 0x1c562b885b48def 0x16ec02983d70281 0xda40b182a9054e 0x221414a4053867a) (w 0x159c154835b02ce 0x14c39f815d0b6a 0x1c0419e87f70b82 0xa9e15485b480a7))))) (q (q (q (q (w 0xf5e0ea8af30d3d 0x16ee19e82a706b1 0x193a360c3d70d81 0x17fc0e5854707d2) (w 0x1ed400285b11286 0x193e1eb835f02ae 0x159c2d585291099 0x59c4428af50c9e)) (q (w 0x170c1eb835f02ae 0x16ec1a087610fee 0x59c51745298f3e 0x1fcc12a80528c9f) (w 0x924127876104ae 0x2bd44b640538f3e 0x1cfc3f9864f08da 0xd041a185290ec2))) (q (q (w 0x1f6402985bb000a 0x1fca294c7b50fd2 0x159c3608701052a 0x8040ab8167110a) (w 0xd741ac85b50b6e 0x1e7c2e185bb0a52 0x291a029c0530fee 0x25741cc8af502ae)) (q (w 0x1fdc00283fb0fb2 0x95c3f9823f08ce 0x1d8419e82550e02 0x26e214ac24f0492) (w 0x1cfc327872115ea 0xcf41a083430ec2 0x14a63fb85c308ce 0x55c0b3866b0e01)))) (q (q (q (w 0x1f64294835d0402 0x1ed40298295000a 0x1d8419e8a1080a7 0x15ca14ac24f0492) (w 0x11b42b9452987f6 0xaf2335c0050b77 0x295406d87ef033e 0x46c08c81d90ba2)) (q (w 0x1fd413886f70616 0x112c23888d7013a 0x228c2ea843d089e 0x37445388570ae6) (w 0x143af87eb0f92 0x5a4390870107f6 0x10c32782f902ae 0xd041a187610e7e))) (q (q (w 0x1fcc2e28325067a 0x29ac2db40db810e 0x75c1798761029a 0x1e7c06d835d06b2) (w 0xa563da8053052a 0xd0406d824f0ec1 0x55c32240db867a 0x15fc179835b017a)) (q (w 0x924380876107f6 0x1fcc2e2823f04aa 0x1c0205ec1d7010e 0xd7410081570a52) (w 0x142e280db017a 0xa5423380870fe6 0x14e3cf87b500a6 0xf205ec48b1495))))))) (q (q (q (q (q (q (w 0x17ec079826f0b12 0x99438040db800a 0xb5c0cb82b6852b 0x112e24884b285af) (w 0x77c0cd81971301 0x9c0aa444f83b6 0x26341c5802302c6 0x45c24a839f098a)) (q (w 0x11c6179835a804f 0x162600281e112c1 0x662322c00511d1 0x9bc4c085d115de) (w 0x1fc413485888333 0x12cc2458a9711da 0x6742b8859f098e 0x143cf88a712e2))) (q (q (w 0x1cce57987f28d83 0x1ade2a886b70aa9 0x184c3a7c6d1091e 0x2a5a3bac5cd0ba6) (w 0x1a4425e478b892a 0x1ba2348c4950aba 0x2b420985cf03be 0x24b42a885550ad2)) (q (w 0x1ba631d800501ba 0x5523c8c1230fd1 0x540cc82411522 0x1d7c3f587c901aa) (w 0x1260248073022e 0xcf41a0864f0ec1 0x1c843cbc3590f27 0x1f3615d82d105b2)))) (q (q (q (w 0x894115823f0092 0x1260ce8005061e 0x8fc26384c90e65 0x5400d8229096a) (w 0x8a411f8af28e67 0x131c26480170fe6 0x1a2c24884b3096e 0x66439982bb0c1e)) (q (w 0x1fc402481df03b6 0x143af87eb0f92 0x58c4c64017833a 0x1cc08b80d502aa) (w 0x8ac11f87cd0093 0x140f0830f044a 0xb5439989268333 0xadc15e81df03b6))) (q (q (w 0x1fac3e4830b05ae 0x1cce0ce80050ebe 0x1fc43998271002d 0x22e407989710332) (w 0x17ec45380db1146 0x5e002819d01ba 0x243206dc33d0ed1 0x12411f82bb0f26)) (q (w 0x14187822b044a 0xea423287e88e67 0x1ccc0ec83091446 0x10142b3862d0e42) (w 0x19c413485650aba 0x1254453884110e6 0x228c45c81990fe2 0x142fd80f301ba))))) (q (q (q (q (w 0x6662e180170fde 0x1c84114823f0f2d 0xaf416882d90092 0x66401e82b70613) (w 0x170c2fd80f31172 0x26944b14199800a 0x144c2db87f3082e 0x1a240c98a4b0a1e)) (q (w 0xd0c3c885cf1302 0x1a4418787f1131a 0x9a413782b3089e 0x1d7c3f687eb0f92) (w 0x6543f78549000a 0x1fca289c1970336 0x24f428784c70a6a 0x1cce24a88ef097a))) (q (q (w 0xc2c3f881d90442 0x6640ca85130b12 0x255c45180170fde 0x1acc453884101ba) (w 0x6662e180050bba 0x14138830909ad 0x123c2b585508613 0x15ea289c6890306)) (q (w 0x464054873f08b6 0xc240cd85130b9e 0xc2c16b81df03b6 0x1fd413886f70b12) (w 0x24b445c80f30332 0x5c06e85fb1146 0x143af87eb0f92 0x14c3c3879f0f6a)))) (q (q (q (w 0x2bca00bc7f70b86 0x131c26487f304c2 0x1d8428c8a128333 0x13240cc87f301b6) (w 0x18e4366856c8333 0x16442ca84910892 0x2bca184c5c30966 0x13240cc87f304ba)) (q (w 0x25c41844199898e 0x80438043099082 0x23b429084968893 0x36c3b082691626) (w 0xb4417982f9056e 0x3cc0ce84af0d82 0x1b06002879f0bf6 0x1c044c683430401))) (q (q (w 0x124114823f0486 0x9c437b8769857a 0x22e407986c10fea 0x67406e85fb1146) (w 0x1fcc2e2879f000a 0x139c16f46c1810e 0x1e5e1a080db0f27 0x1e5c525850f1625)) (q (w 0x1df23e6c5710916 0xfc1b683710dc2 0xc2c314894b0f9a 0x21c00287ed04d2) (w 0x1e2c3f881e10ae2 0xdc602987870f6a 0x1f343bec95701b9 0x1e2c3f8837111da)))))) (q (q (q (q (q (w 0x21c3f985c5000a 0x14c3c386c10fde 0xf21b8c0170f6a 0x17ec07988b90ed2) (w 0x1da613880050b8a 0x148410184c705bd 0x1e5c2e785b30d5a 0x15442aa85670162)) (q (w 0x17143af87c90916 0x2c63f880870fe6 0x142425e850f151d 0x6540cd82210162) (w 0xc2c0ec81df0ed2 0x228c49686b30fe2 0x3742ee8589007a 0x1fbc1b887f504e2))) (q (q (w 0x1e7c3da80050d82 0x1fcc2e280530f0e 0x183a00bc017010e 0xc141848225040a) (w 0x1244345800504d6 0x2c64b8819d0966 0x1410281db0449 0x13d40cc80b085bf)) (q (w 0x2c62a4875f0fd6 0xf4c211865108ed 0x2bd42da85b30ac6 0x170c2c885950ace) (w 0x1d412343098fee 0x13442fa89810c22 0xaec00a83090992 0x143af87eb0f92)))) (q (q (q (w 0x9ac13487f7033a 0x2c424b890d047e 0xc141158225047e 0x1fdc2578325000a) (w 0x2c60ce82df1082 0x152427a81990895 0x18c024822a8333 0x6643f881e1048f)) (q (w 0xadc15e860f0d16 0x3cc4b882df0162 0x170c2fd88a71172 0x143af87eb0fee) (w 0xbe43b040b1833a 0x12cc26381fd05e6 0x66654b85210916 0x634142c0c30509))) (q (q (w 0xc2629588ed0ab6 0x229c4b88199092e 0x1c543f983d30b8a 0x2c404385711626) (w 0x5c19287b5000a 0x1e1c3cf819d095e 0x22e412340b180a6 0xd6a0ccc0050bf6)) (q (w 0x135c123c2d1110a 0x1fdc2e185fb01e6 0xe1a1b8c325000a 0xfbc1fb86a90c66) (w 0x171425a85390406 0x188c06b82e08407 0x80c26685f70096 0xa4c0ce8229002a))))) (q (q (q (q (w 0xb440cc81e105da 0x1acc16f84d7057a 0x177445c80f312e2 0x1fcc2e285fb114e) (w 0x9c41b88585010e 0x1f240ce80b10fea 0x1ed4002875f0fd6 0xc9402987870f3e)) (q (w 0x134232404b802e 0x16440df89810fd2 0x15742b28567080a 0x1d7c3f587c9092a) (w 0x229c42088730ce2 0xaec00a822504d2 0x1e1c115879f01e6 0x142fd88b900a6))) (q (q (w 0x159c35840b18f6a 0x143c02685b31302 0x39a0dfca4b09fe 0x159c2f582038c5a) (w 0x122c0c9855d0d12 0x5405887f1037e 0x89411f890d0576 0x9bc18383050456)) (q (w 0x1d7c3f587c904d2 0x3cc06e8957064a 0x22e416f88a71082 0x143fb85c30bf6) (w 0x12c3f783710fea 0x1e7c0298787002e 0x91c15b40b18f6a 0x5c192879f0162)))) (q (q (q (w 0x1fdc2e185fb01e6 0x1d9a058c7b5000a 0x21e427e8a4b009a 0x6fe00282050412) (w 0x145c43c85671389 0x143c1df804d0b66 0x1abc0c98a4b09fe 0x26042e685d30c26)) (q (w 0xacc34887f1037e 0x9a4135826f060a 0x143af87eb0f92 0x66c0ca87ef064a) (w 0x145a135c549032e 0x159c35785910a62 0xefc02885b30ba2 0x2bdc52584ff0a1e))) (q (q (w 0x2a443c81bf0ba2 0x1d7c3e482b90092 0x1461928791000a 0xc9419489b70e7d) (w 0x18bc08c832a837f 0x17342fb85c704df 0xb6416a8721037e 0x1e4402882b385a2)) (q (w 0x1f2403180270fe2 0x255c3f7875f0fd6 0x17ec07988b901ba 0x152400288a71082) (w 0x88439987f0804f 0x9ac01381d903c2 0x22e406e89570fde 0x1acc45388410bf6))))))))) (q (q (q (q (q (q (q (q (w 0x66c0ca80050bba 0xa643164027832e 0x123c34580e70ba6 0x81428985eb0dd2) (w 0x1f2402480a9044e 0x374496875f0fd6 0x229c42085fb1172 0x170c002827100c6)) (q (w 0x4642b4841280a3 0xcac2a88555023e 0x18ec345862f091e 0x6fc289860f0bee) (w 0xa8416882d90e42 0x1fac27a80510d32 0x18c06e892d0ebe 0x1462e1800504e2))) (q (q (w 0x17a42e682990405 0x21e400085c7040a 0x1f2416e80490152 0x3cc45c875f0fd6) (w 0x170c45388410bf6 0x1fc43c882b3000a 0x1fac3e4806300a2 0x9c400285c30ebe)) (q (w 0x15ac2e940018fea 0x2b424785530d16 0x37449685130dd2 0x91c2bd4051800a) (w 0x76c28985cf00a2 0x9c400081e103be 0x66c0cb80270fea 0x170c06e892d0162)))) (q (q (q (w 0x1d7c3f587c90fee 0x1e1c3cf87b5000a 0x12c00b832500a6 0x23b43e687f08003) (w 0x9a413887f50f16 0x1f3418440278f3e 0x2c4c38a87f107a6 0x1e1c3da878b0ae2)) (q (w 0x21c00b832500a6 0x14602587ef0002 0x1fa058c68b0e9d 0x14e41f783fb002a) (w 0x174c0de81c10452 0x7840ef80b10bc2 0xadc15e82930332 0x24b43af87eb05be))) (q (q (w 0x17ec07988b901ba 0x171400285dd0d66 0x8fc121844880ff 0x1402482270163) (w 0xca41b4873e8093 0x39e3af87eb0ba6 0x14dc29a839509b5 0x127a0ccc2050412)) (q (w 0x1e440cc85f704de 0x39c34e86d10d6e 0x12434c82d10526 0x1e7c3af87eb00c6) (w 0x21c3f98585064a 0x1acc2fd88b9125a 0x3744ab80270bba 0xb72024c7ef000a))))) (q (q (q (q (w 0x1a2c2e88293015a 0xa642a88553091e 0x7840ef81db0eea 0x1fc0cd81970092) (w 0x3cc01380510fea 0x3742fd8957125a 0x143af87eb0f92 0x1fbc00b879f0f6a)) (q (w 0x14c3c3804b0b0a 0x404387f30b8a 0x46c08c85ce8003 0x60c2fb862f0656) (w 0x9e28c8544802f 0x142a024c4950431 0xffa025c20d042e 0x784185405187fa))) (q (q (w 0x1fe15285b280a7 0x1fa073c25307ad 0x1640d2407f8552 0x666233899c8307) (w 0xeda0d2c5b515ea 0x6f646b81fd074a 0x3a20dfc6370a2d 0x247c29c41c18afe)) (q (w 0x80e359843d03bf 0x1d82102c3af12a9 0xb8c173833b0be6 0x97c19d42218002) (w 0x886110835b06be 0xb9c3b080db0be5 0x36a123c00105c6 0x91c1ad835f04be)))) (q (q (q (w 0x1c0058adc81b7 0x1f9a123c111001a 0x1214243844307e2 0x86c108832084d7) (w 0xdfc42f882684df 0xd841b2843a8527 0xa86291850a8533 0x26d2159c37f1255)) (q (w 0xb561bd844107da 0x121416fc4430e1d 0x28a4500426b84d6 0xfbc38542ed8e9a) (w 0x2622182cad90dfe 0x1f6a057c0af041a 0xfc458a430787e2 0x115a184c573133a))) (q (q (w 0x16842cf8427074a 0xcee22b85a48657 0x2a7a125c24b0471 0x98c11d437183de) (w 0x2c1c142638346 0x1c5453d8b128707 0xede2768376870f 0x1d821e9c1c50051)) (q (w 0xcdc05243d7866e 0x63410889e8814b 0x6741bf885e87ef 0x17e02f831c87fb) (w 0x215a1ffc8150a75 0xcdc0454413860a 0x9ac23682ec8117 0x214c4a4899c84d7)))))) (q (q (q (q (q (w 0x2c0bd82c885db 0x9bc4544449800e 0x234c18f86d304fe 0x2082225c33704df) (w 0x112a149c82d0526 0xf3c201444b830e 0xc8a247c3890a8a 0x121a266c6d30706)) (q (w 0x226454d44d188ce 0x246c2e544db833a 0x47c39e45138dee 0x12842c745178fb6) (w 0x8c45584523894a 0xf9421884828463 0x23dc32c88930d6a 0x14ae23686050c16))) (q (q (w 0xbb2298c1d90455 0x2941c1453585a2 0xfdc36940a5863a 0x77a052c8d3014a) (w 0x17a0efc43d08f2 0x114c1c343f784f6 0x11b43a5438791ae 0x2c088830288f3)) (q (w 0x1c006800e8a77 0xcd419b84cc801f 0x164615186d2899b 0xe3e1a38475071d) (w 0x169446b81cb1561 0x1126369844888eb 0x12f22e6c935104d 0x11e22e8c1d5038e)))) (q (q (q (w 0x6cc0c045e18816 0x2374095864b092e 0x60613f8985063e 0x6ce17a85750b41) (w 0x1a1a17ac19d14b9 0x9e22f4c2f51376 0x2bcc01385190746 0x2c0808a408747)) (q (w 0x3432e45eb8706 0x25b22fac00b000e 0x80e1f785dd0406 0x10c657c84310d01) (w 0x2c003800d0cb5 0x9c420585548bef 0x2004221895c8c1f 0x159c37a4611900a))) (q (q (w 0x188e09386848c27 0x230c1f084590869 0x14e40ef846908d6 0x19642c283ef0406) (w 0x177435988730076 0x1424107804683bf 0x157406188628407 0xa142ae44598ab6)) (q (w 0x48c2e742858ab6 0x1ae403585068ab7 0x287c224406b8406 0x18be4d0831c8893) (w 0x18ce1bf848d125d 0xec343847f0a29 0x123415986950cb2 0x3ac421846488ff))))) (q (q (q (q (w 0x1cc03e8a7711a2 0x14441bc838106f6 0x18de1d788311542 0xb5c2b58209002d) (w 0x9c42e584650b12 0x3cc43986710816 0x5e45386c30bf6 0x3ac21c837914ed)) (q (w 0x4842ad40eb81aa 0xde44f781088413 0x44a16bc8310c6e 0x44e25e89d70392) (w 0x23420e4c3af05ad 0x1f42e742d787d6 0x133c105868907ce 0xbd420680e30922))) (q (q (w 0x217421a84390566 0x21cc2df86590076 0x1744089420b8082 0x140431741138052) (w 0x231c17044918a0a 0x133e2ba859e85c3 0x2a407285e7119d 0x282c23284d906f6)) (q (w 0x2254234846b1412 0x16fc34088b111ee 0x102c1d788a701ba 0x39610d85428153) (w 0x17d40f0811f061d 0x1cf2280ca430696 0x74c236887103be 0x97c0e8830513be)))) (q (q (q (w 0xcf411f85010376 0xd7c19283330682 0x21c0b3836906b6 0x228c2ee86771222) (w 0x59c1ad41d381ba 0x42adc3330a0b 0xe0a0e9c1d30ad7 0x179e0e885cf841a)) (q (w 0x21c43a28ab70e99 0x19dc1d684810d6a 0xa4c3f3462f860a 0x178431742938aae) (w 0xc1414984430902 0xcf4280826104be 0x2b4419283330682 0x59c1b4835b06be))) (q (q (w 0x228c2ee86770ad6 0x740e980dd11ee 0xc94138858883a7 0xd6c3db88030ffe) (w 0x4c22c4c1670f42 0x156c2c445e1833a 0x15aa0e9c1d3003a 0x1eac3f1847f88fe)) (q (w 0x208c2e288010b8a 0x17140438829103a 0x170c23f87e68ad7 0x20b42e1880511f6) (w 0x170c2b58905104e 0x206a0e9c1d3003a 0x255223fc7e10a2a 0xebc3de876b002e))))))) (q (q (q (q (q (q (w 0x3744ab85150152 0xd842ee86d50a46 0x110c5058a090036 0x1f7a00bc8a71162) (w 0x5c3d9879d09ee 0x229c45885d508fe 0x8fc2f440178886 0x7840ce88290a96)) (q (w 0x207c3f28825018a 0x165400b87c30f5a 0x1b5400082930886 0x225445389710bba) (w 0xff43fe40178b7e 0x1e8400088030ffe 0x22a200bc0170fb6 0x1f12052c333014a))) (q (q (w 0x205c413882d0722 0xd0404a40a98fae 0x24142e180a8818b 0x29400b88fb0b8a) (w 0xb4417d82f705e2 0x5e00e80f503a6 0xc7c191832f0705 0xd7410b834a814b)) (q (w 0xda41a182f70b66 0x1ad42b387471492 0x59c000840b0b96 0x229c36187a90f7e) (w 0x2a63ff80dd11ee 0x16d409e80cf0b05 0x29241b4834305f6 0x257c18540cf82ce)))) (q (q (q (w 0x1ce40f08271040a 0x119c2368117019e 0x4205868108ca 0x23dc45183af003a) (w 0x135a09ec0dd12ae 0x105c168839f032a 0x45c28b80cf06d2 0x1f740f0827100c6)) (q (w 0x5c249813d0f66 0x7445385d50152 0x45c0678736827b 0x1a0423286b508ce) (w 0x1e643ce83af1356 0x2a406e88f7027a 0x45c3188154819f 0xb74031819501aa))) (q (q (w 0xb440f0827109ae 0x124c0b385890f6e 0x2a400b88a70baa 0x33c3d0801d019e) (w 0x21d404a82c680c7 0xd741ad82fb05e2 0x18c054c1670666 0xe40e2821880c7)) (q (w 0x8242038464819f 0x110c26384d90bf2 0x21c4ff882d0052 0x59c00081c91052) (w 0x1f0c3bb87d51026 0x1b543598493075e 0x23dc45388b10bba 0x81428785bf112a))))) (q (q (q (q (w 0x64c31c86cd0d12 0x1f0c0f083af09fe 0x3744ab8825003a 0x1f9400b8803095e) (w 0x209a00bc0a900c6 0x7fa031c823010e 0xbdc09ec90f012a 0x29241a1836905f6)) (q (w 0x47c0f086008393 0x74e3a488710f82 0x24d408f846d0c01 0x74c04387c50e9a) (w 0xbc409e4209803a 0xc941ad82fb05ee 0x170c2e281c90412 0x21c3f3413d82ce))) (q (q (w 0x171409e83af0fc6 0x17142e180630b86 0x21c400413d802e 0x4f42e185c5100a) (w 0x13ba00bc0a9002e 0x7f422a82850312 0xbec04388d70ae2 0xdfc221820a8153)) (q (w 0x202c3b788270ffe 0x1ea43f0881b0fa2 0x1b4c006864a827b 0xbdc256825d0393) (w 0xd0c1b4828506ba 0x1402105c1671492 0xc941a0833d04c2 0x1402149c35b06be)))) (q (q (q (w 0x9aa191c3250682 0xd7412e8265093a 0xa4c17b82f10646 0x159405f815484d7) (w 0x10e420280d514e2 0xdfc3ed40bf886a 0x7841158073017e 0x1edc3d0819d0886)) (q (w 0x9aa05fc7fd100a 0x177433b820b15a2 0x4f405f80dd1146 0x229c45885fb1172) (w 0x125c05481670002 0xe7e22188528527 0xe7c2ab89350a95 0xb442b383fd847e))) (q (q (w 0xd0c1b4828506ba 0x59c054801d1492 0x97c03d8706882f 0x74c28086e71542) (w 0xd7c1928341067a 0xd720e9c3af06b6 0x1164191856707fa 0x7416882f705e2)) (q (w 0x125c05480dd1146 0x1ecc28b891687fb 0xff41ad81d3064a 0x2fc149841715a2) (w 0x228c45c8895027a 0x3742fd85bf1162 0x740b38001114e 0x2fe00b84970152)))))) (q (q (q (q (q (w 0x206c4118207104d 0xd7445c8930827b 0x82423183250ce6 0x1d341d7846d023e) (w 0x740b3820b100a 0x7fa0e9c9350f8a 0x74c3f3420784ba 0x23ec487819d104e)) (q (w 0x2fc48285c50b86 0x5c00e84970152 0xbdc12e81008153 0xd0c1b4820b06ba) (w 0xa1205fc1671492 0x159c0e9c35b067a 0x131c2ca858f05a2 0x3ae0b380eb0226))) (q (q (w 0x44e1a0833d0201 0xb44104c567073d 0x27fc089835b0b66 0x3ac2458a4b0a1e) (w 0x1ffc40287b70886 0x255c05f8ad104d6 0x19dc36a88b11146 0x21c2ee88a701ba)) (q (w 0x59c0548017003a 0x44c01f40bf8002 0x7f41ad845309ce 0x59c17d88d70ae2) (w 0x1f140f088268417 0x159c0ca839f0a96 0x2012135c285165e 0x110c41387e70862)))) (q (q (q (w 0x96c23383050902 0x8fc13581011156 0xda41ae82d105ee 0x19dc0b38a490686) (w 0x82c2df88950bba 0xcf406785008527 0xd6c1af83250682 0xc8c4d840cf82ce)) (q (w 0xb4417b82f104d6 0x3744518167019e 0x3aa067c2930416 0x1b5406788050886) (w 0x82c45388b10bba 0xdb405940cf803a 0x714261838b131e 0x44c01c81cf03a2))) (q (q (w 0x59c1ad835f067a 0x1f9c21886108073 0xc142408443104e 0x22ac12d823f08ce) (w 0xbc4089810106ba 0x2b44067803905ee 0x16fc33b88950526 0x405f820b0bba)) (q (w 0x2a400b801d02ce 0xd7c13081128167 0x20ec08040bf86b6 0x2fc17b82f10226) (w 0xd6c2738112817f 0x12f2067c2fb03fa 0xbdc1af81d1038a 0xd0419e81fe81d7))))) (q (q (q (q (w 0xd741788206839f 0x81e04381cf06b6 0x243c17d857103a5 0x243a0e9c0eb040e) (w 0x33e0e980bf019e 0x74e0c6833d01d1 0x2cc2e18167019d 0x1ff2054c0170152)) (q (w 0xadc1d0819d1346 0x1e744d187a08167 0x175447b813d0166 0x177445380dd0daa) (w 0xe9c012810e8167 0x2cbc51f84f3036a 0x159c2ac80b30052 0xeac08b813704d2))) (q (q (w 0x85c4c484671392 0x21d44c888ab041a 0xb4417d82f705e2 0xccc00e835b06ba) (w 0x974369805e804b 0x2ce12e83f704c2 0x21d4293848f0115 0xccc46980b30ff2)) (q (w 0x5c0b380248117 0x5c41ae40258152 0xccc46980b30116 0xbec4e983868117) (w 0xccc012808b121e 0x157200bc0170152 0x208a012c29f055a 0x722045c7c103c2)))) (q (q (q (w 0xcb452340a98202 0x33e19e8a468167 0x43e185826913f9 0x65409bc0ed0599) (w 0x43c31488ad044a 0x33c1a58a4303c2 0x8fc1ad8341064a 0x4da087c2e906be)) (q (w 0xba41af810f038a 0x6240c68266821f 0x4f626885b6826f 0x5c00e8167021d) (w 0x6d60b889d0821f 0x25fc0e4c1c50599 0xba40b380ed06be 0x82e0f08624840f))) (q (q (w 0x43c00b82e90ab5 0x43e0b3835e802f 0xac135c3f90789 0x1122191c1670527) (w 0xb34109829f038a 0x3b41ad835f0596 0x26c00287bb02ce 0x5c191816714ae)) (q (w 0xcf456885ea802f 0xd7c1ad82130106 0x4042558202870f 0x2fc035439f8bd6) (w 0x25b2035c0170a32 0x17140ef846d05be 0x2fe38586f30e06 0xe6041803901d5)))))))) (q (q (q (q (q (w 0x3ae39b84db0e89 0x77e3d084db0ff9 0xb7e3cc84db0f79 0x17143d584db1039) (w 0x5740ef82df0cd6 0x2fe05f807b01d6 0x1f6c2e2815d0b75 0x2fc3f1873d0dfe)) (q (w 0x6ec52283050072 0xd7c11f83870002 0x7403580170106 0x11a01cc1670646) (w 0x1ae08085eb0956 0x59c1ae8341073d 0xe417882f7002e 0x4ec08281548107))) (q (q (w 0xee202dc12700b6 0xd3c1aa805b071e 0xbc4035804b042a 0x5c041803905ee) (w 0x16cc1e5893e80b7 0x85c025805b1156 0xbc417b801700d6 0xe4041834f06aa)) (q (w 0x17ac08081e88073 0x20e0b380b300b7 0x59c041832f06b5 0x2fe01c80170167) (w 0x27ac02584911481 0x273c0f7835d025a 0xbc40b38083065e 0x12e01c8017017e)))) (q (q (q (w 0xe402582f70ab5 0x84c14f839e8073 0x3b41af835b0596 0x5c01c82e902ce) (w 0x2b442c885b28097 0x2cc02540838a32 0x5e01c82e9002e 0x2c443278261040d)) (q (w 0x7fa00bc039002e 0x3a201cc0e90412 0x17ca025c18d0af2 0xcf422440b3865e) (w 0x9741ac40bf8682 0x41619585b481d7 0x1d92093c1291245 0x77e006800b000e))) (q (q (w 0x6ac27381fd1561 0x81e28c89fe83d3 0x1f9a104c8110bed 0x215a10ac71f08a2) (w 0x5bc2f942df87de 0x77e3fd81de870f 0xe1c293825d1271 0x1f121c7c343071e)) (q (w 0xc1409e439f88a2 0xd0c1c7813d842e 0x1c3c22886f08743 0x1214243821507e2) (w 0xb961728a0e874f 0x51c0c082c706b9 0x53e1378281029e 0x97404a80810b6d))))) (q (q (q (w 0x2061a08527089a 0xd7204ac25b0401 0xd0404a81630742 0x20418284888303) (w 0x4f44ea428195ea 0x60414082eb0352 0x7fa09ec341012a 0x21c22483430a6a)) (q (w 0x11b410488af0bea 0x122424283ef08ce 0xd240ef8761088a 0x87c00b8855027a) (w 0xe3442a813c8303 0x4f610f80170302 0x4dc15180870349 0xd6c0a581690596))) (q (w 0x4f4171833d146a 0x1f1209ec21f002e 0x159c4b2884d10de 0xc1410b820d0b66) (w 0x140b1838f06ba 0xc0c341012a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12483739734),(2,516155),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,8412526040113757683728),(11,1425561),(14,11677450286),(15,1058449279075877039),(18,133605830926517),(19,132506923434160),(20,8560329705972183711912),(21,102816552321087),(22,576511335744536638),(23,36574286102333437243555865),(24,6899870505321450553478),(25,299612924493241328095237185553),(28,337599989571993870349125226265922276671544),(29,3514711),(30,576493741612089370),(31,134156727894228),(32,316947410474810426097557692478),(33,136901010202784),(34,8412566580757278351528),(35,8707921672960638042284),(36,1094503917570801798),(37,1094506666551378101),(39,133605830860978),(40,1085492868750647441),(41,94904624722236330264117295),(42,136905506963666),(43,792729753094414482),(44,96768768655499),(45,129204697268392),(47,8633923006042299809964),(48,13355924648408021327914),(49,128650914431082),(50,255042247670909146303851315217),(51,68915745429568572125208746),(53,8670807483141905023144),(59,132506923532475),(60,12349513885),(63,15839207605),(64,1117025210820042908),(65,72846451448271199045746844),(67,2040049),(69,8855491099955487432747),(70,316947410068982056475947171862),(74,12617883793),(76,38689426653311919024750614),(77,12416393279),(78,15052993570294320398402),(79,12617973917),(80,79171078561808),(81,26599282932372098632523790),(82,8412557569709867073690),(83,1099011912359174291),(84,1094500065857601704),(85,134156727894237),(87,102816686645402),(88,846738858124386351),(89,102815948341393),(92,846779546229465235),(94,13356465085861937504303),(95,1026924631238828200),(98,1117025764669554861),(99,564555066033151200969620537478),(103,12148015257),(105,13282196222757367775281),(109,102265319989334),(110,27918336062),(114,1085495066230128813),(115,1085469777194246313),(116,1099010266178748588),(117,132503769120941),(121,3547447),(123,38690090731581227435180057),(126,1026919682966675598),(127,8855491101059899105452),(128,124806650757288),(129,828762948696924295),(130,1121530460251816088),(132,1657386792527921231),(133,12987052814028199165977),(134,1080966727054254240),(135,12349472921),(136,8412557571359201657000),(137,15235260584),(147,102816753819805),(152,13208386729564038815782),(153,9150431837357253959832),(154,68915413320611904489603206),(155,1080963428250927248),(158,6752265006087999447072),(164,2454451367623817491130021256298518),(167,614090801971543539562952630440),(168,4464621031972453687313),(169,10737885233),(189,91819019944070),(190,284754017687187878264692801561),(191,98416089710726),(192,41209779996000566292994981171009355808),(193,828762948562706598),(194,99517547561103),(201,194621209362531),(204,995365892299145248),(208,102816686661805),(212,16712081592),(215,1040432681274720431),(217,1121529912375025817),(218,132503500431505),(219,103366442475689),(220,1035927981128999046),(222,9187573055373639614641),(223,277331515718200797126260490274),(224,9187559541273404022956),(228,828762948629766294),(231,136352126795896),(233,134156526633141),(235,136901815558313),(239,98967590600794),(242,6715398552734161813527),(244,75264155504543417981370537),(250,1062978716488294539),(251,136905507045596),(252,837765199746654346),(253,1053937981860438154),(254,136905507012792),(255,1116991675178483832),(256,12617908369),(257,8707921672960839467182),(258,109411771653779054783848495),(259,132506923622569),(260,1080962878159519856),(261,264937908971150434294726705166),(266,136349643120718),(268,127008760971398),(272,837757502158413910),(273,1058470170803527855),(280,73148387746265227249221801),(281,6899884020519520125071),(282,2028466291749516073564784185065478),(290,132502896590993),(291,68915671624575129729958038),(293,788225053955334286),(305,824254950418858126),(309,102266796621887),(310,15680799886141133815856),(311,74960337634152471336386714),(314,1080992566047350965),(316,1062974870412394684),(321,1089933785140699151),(322,9003105606937009897652),(323,1089973376620331187),(324,1089971177462849682),(325,74962330121231250302075052),(329,100067236380735),(330,132503030120464),(332,188022327369750),(333,299616552525078768995010813969),(336,1058458625931321514),(339,120958897037493),(341,34760233285634986286137366),(345,108202661326189092844003375),(346,27808540869951695685419030),(351,56826413437437686773571754),(353,136904030462136),(354,851276548451647627),(355,74962330121231250302075057),(362,4722758339472834953238),(363,16617195862012035748447702737404116998),(365,1058472918575866025),(366,93695994050526330485137430),(367,4722875438011351810080),(368,297135834677144667480610062360),(370,136903694672053),(374,56824236433354378441064480),(378,108202698242195238399959087),(385,102816485359770),(386,16107307089),(387,6040461329),(388,5608386709741703004177),(397,9187577558973266985127),(401,100067236323391),(403,819743103312715800),(405,1121530462466408600),(413,9187523500382562484376),(418,134155184021661),(420,810742502202212376),(421,1053941280395296874),(436,1507485),(440,1085496717980688557),(446,846779546028318867),(449,1026919682631098536),(451,103365704130705),(452,132506990485680),(454,98967590600782),(455,16174653597),(456,163354646046384696539016463816118745096239),(457,819750799357239312),(460,544986137815924768),(463,1116994968142430233),(465,1085496718114914480),(467,106394622395774244099948576),(469,16376496315),(470,70729023338891939286564911),(474,262467771954377678683050688518),(475,9187528012779088347305),(478,4169450606598625550368),(482,12483674158),(483,126034501605920164077453324),(486,129207784546474),(489,70126220951324129169359015),(491,851283145991192662),(495,117112015749264),(508,102266795712559),(511,1089970077414260850),(512,1121529913046130869),(516,73145620441881706022551584),(521,8855085744101576392736),(527,127243722573444371188432916),(528,133605831155925),(530,133605831123122),(533,1585329197416046624),(548,8412544060560386654376),(549,9150427334307650838682),(551,2028404386284037923464322595741730),(556,9003105606937009922230),(557,1286201),(567,16175112368),(568,136901815607456),(569,132503768924305),(570,75263602102221206694822057),(572,1089956879381799003),(573,1121523865061089449),(585,16242262243),(587,15705358563),(588,16242229475),(589,8412526040113757782109),(591,29922832695026112912244742),(608,2353044269853599608671035514503206),(613,70729023428980979902275750),(614,1026924631440031898),(615,1121529913448792245),(617,83572547657757),(618,544983938792669216),(619,11437499272096421175334),(620,103375480398456633684475911),(622,100953939833753197487767566),(626,16376365229),(628,1035926881885814886),(632,9187573055373639614631),(642,12617973913),(649,287236849089221411937397956634),(650,103367400792108542938767439),(657,1693423836756484184),(660,4722875440209233969169),(661,6145795441290694489152835161399310),(664,11142603570144864419854),(669,68915671624570731414896779),(677,4722645732437975711782),(679,129207381631133),(688,129207784399021),(694,1675403390463148084),(695,1675405039931916340),(697,576511335207518240),(701,4722645736836559159318),(710,911162559004888571988586995760),(712,1103507265045233832),(715,136905036890293),(717,136904701575337),(735,28455206974),(739,14351864145614343323654),(740,129758143275051),(741,111829918476942290041921591),(742,9150639005139001606187),(743,1026919682966642856),(744,127008761127081),(745,15089887040847405711394),(746,3449143),(747,3481969),(748,12654745688531666354198),(749,3547451),(750,27717009470),(751,3350793),(752,108203104088588605979025455),(753,3514641),(754,16711983320),(755,1049464069583937707),(758,101166412464273),(759,103365838373009),(760,100066296184895),(761,103365704155281),(762,8412526040113757782044),(765,28992077886),(766,846779546028261515),(767,8744810635517526139046),(768,227808473021303582470382632986),(769,3383599),(772,20335034430),(774,2596428235151315378489095767769102),(775,111829881506892948957519927),(777,129205234147445),(778,3383607),(780,153521189446297461233054695446),(783,132506922590289),(784,8523183983807622627414),(785,8633783376859517468778),(790,1693419988129865753),(792,127008760971407),(793,284758551601733291994249576486),(794,788210208736362582),(798,14942313105852063088706),(799,1121523315976298665),(800,4722645739035850784794),(801,11812470941),(802,18136064262251954405949466),(803,127558852821192),(804,1085466478122491990),(806,38689795660251534928904209),(807,11812544665),(809,846779546095444138),(811,70730683680984159992774825),(812,3514703),(813,1080944184179867760),(815,96217804775510),(817,38689020824942297481789462),(819,136905506881717),(821,4722776354420160725021),(822,2332704912893443004169322554933273),(823,4722780864068645797914),(824,3514715),(826,1116972981198831736),(831,846775147981701206),(832,38689574245281106435366974),(833,132503299317935),(835,100949254004974105169363023),(838,8892357567608949940381),(841,1914091969341636678),(847,1053944579802652841),(848,2973999),(849,2974043),(853,96768767647783),(858,1558295504352665629),(859,112443752355270242096021554),(860,129758144512204),(862,134705611301043),(863,96768768688143),(865,3449203),(873,1026919683100868776),(875,12550815901),(876,1085489020191482032),(878,1053937981860438171),(879,38690090862199362336251929),(880,133605831188693),(881,1585388573459939408),(882,1099010266179010764),(885,16617114724944771795730637837180223498),(886,14765482101),(887,95118494507153),(890,134156190711981),(891,11585073225236054728730),(906,136905506914492),(936,1121528814205984976),(938,12282405040),(940,8412526042313250930856),(941,262474119589653374185372729350),(942,80273610948686),(944,98967590600790),(945,26599578134329822517215302),(950,1540278906819895321),(952,846779546095444141),(956,15839494331),(958,24361566270),(965,1121529913650503862),(966,4169450597799847788561),(969,9187577554025263235241),(978,819754099772031030),(1020,12550865072),(1051,134153036505261),(1053,132503769030816),(1054,2941231),(1055,1117024659184681049),(1058,1094503917638443206),(1059,101167352135815),(1060,38690090862202111517982752),(1062,38690090862199911957856288),(1064,12550750362),(1065,4722911482202137542712),(1066,23690477630),(1067,576509136184262688),(1068,128104850071694),(1070,3481959),(1072,4722911475605067776056),(1073,837771247731761298),(1075,3023183),(1077,1058448728514674830),(1078,91277699689437103546294314),(1079,1094478076094898346),(1080,131951865233501),(1081,28723642430),(1082,102816753746073),(1083,1117025764266959021),(1084,91277847263391892245962766),(1085,132506923532469),(1086,1094477525801844870),(1087,316949224232551299505336025136),(1088,1121524962492252266),(1089,1085496714558021771),(1090,1116981224045748279),(1091,16375980203),(1092,132506923630800),(1093,136905506832562),(1094,132506923581642),(1095,1585329197147226129),(1096,80273610948694),(1097,3514721),(1098,3481935),(1099,132503500562592),(1102,3383643),(1105,3416379),(1107,28186771518),(1108,1117025764334076084),(1109,14765367456),(1110,3481903),(1111,1876188),(1112,3449175),(1113,3383639),(1114,12617777209),(1115,12148146336),(1116,3547439),(1117,2810191),(1118,103365838479520),(1119,11745468576),(1120,1040432131183337622),(1122,2892119),(1124,851277642123919406),(1125,18136064257745605194104854),(1126,2028466290842674116885172300431366),(1127,14315123807345938333762),(1128,2028466291749516060052333485178886),(1129,1876156),(1130,36574175471417936736157721),(1131,136905506881720),(1132,102816686686381),(1133,12550815898),(1134,103366643826827),(1135,12550865056),(1136,78624410157102),(1137,70729060363004822636822699),(1139,132503769120943),(1141,846779545826885785),(1142,136905506963634),(1144,3383631),(1146,13577871088677286715472),(1147,3416411),(1148,2842967),(1149,136351656714294),(1150,16174653600),(1151,1089997560506671187),(1153,783706608773414958),(1154,136354877939814),(1155,136901748457641),(1159,16644964481),(1161,13023977838920902246448),(1164,1116994424628682904),(1166,1418697662014439474),(1168,255042247670913658701652164630),(1169,102816753819802),(1171,2028404384168011861222355525255174),(1174,3416435),(1179,129207784136843),(1181,129207784038539),(1182,132506923581610),(1184,14764908605),(1185,134156593750236),(1186,13651108582383788974135),(1187,14765433011),(1189,3481963),(1191,15839494325),(1192,103915594293390),(1195,3416427),(1197,316947410068982056475947171866),(1198,6936484726856498004016),(1202,9150688575525389566132),(1203,108207753244613107694452806),(1204,279805581965369832403850493974),(1205,16376365243),(1206,508957341333971006),(1207,2170460491344738048905030718980125),(1208,3449191),(1209,1026942225639637192),(1210,134156593750204),(1211,75264635363109006095352008),(1212,1121515066820534441),(1214,132506923581644),(1217,9150431837357522288792),(1218,1094477526070509718),(1219,136905573728361),(1220,102815948423322),(1221,12349448352),(1224,132503701921952),(1225,121509726724252),(1226,1085496718383251629),(1227,136905573990569),(1228,18112759891526742782501742838389424141),(1230,576511335744389152),(1233,12765628834750780792858),(1234,127007620407462),(1235,1099011915513651410),(1236,12322888959833657434129),(1237,100063276326966),(1238,132506990739625),(1239,1508776250088030288),(1241,1121528813870252208),(1242,38688873246482259215908886),(1245,132502963167313),(1246,134702725243050),(1247,1062978719844114637),(1248,38689020838453646253621274),(1251,12618036865563303231567),(1252,12550815914),(1253,70729097265498520244568235),(1254,213862662848611),(1258,136901815623856),(1259,127558852821209),(1260,136901010129049),(1261,767558189680284468151704805398),(1262,133605428265141),(1264,136901815623840),(1266,127008760971335),(1267,136903963140277),(1269,8929070911221921120426),(1270,4722888963654916128830),(1272,136901815410841),(1273,119311173222552),(1275,851282596369686674),(1276,132505111208096),(1277,12617908381),(1279,132506990731433),(1281,13355924648406880313355),(1282,1085467577835462710),(1284,12618090910408166268950),(1285,12618090910408166268998),(1287,136903694680245),(1289,133606502006965),(1290,2974031),(1292,9150427333757626589336),(1294,12765561280206010277917),(1296,819740897712545809),(1298,73753330280427306270163115),(1299,833266548055834670),(1300,85771571306524),(1303,96768365953177),(1304,1058449279075868826),(1305,1085496714558021774),(1306,103366375415984),(1307,1085463728604979342),(1309,27506309415048039130251290),(1310,133603213615274),(1313,837768498281513018),(1316,12147990681),(1319,68915708518061078327165096),(1320,1121529913046163637),(1321,12349472913),(1322,1040428282691272873),(1324,103366643761299),(1327,101716369547318),(1329,13651113095330338922551),(1330,1103514961828012178),(1334,114912589840528),(1335,136901480038566),(1336,8966135548799832473746),(1338,788210208669253766),(1342,134154647208092),(1344,15369437304),(1345,1878064824006098994),(1349,9150404799260976144438),(1354,13651113095330943262770),(1355,1121529913650462902),(1356,134156190703789),(1357,12322888959833724805134),(1358,111225898279992691517685777),(1361,27506014208585616442236954),(1362,1089968428347703312),(1365,127555698098265),(1366,6863008549519725232191),(1367,102266795933759),(1368,8929061902373466046630),(1369,819754100107386934),(1370,1589834447854387250),(1375,32342123337931752686698513),(1377,1094503917571063974),(1378,1094503917638443174),(1379,102816753819818),(1381,101716571013289),(1382,8929066404873380405418),(1383,14832787602),(1384,1876124),(1386,129207784300717),(1387,842269349196808334),(1391,12349472911),(1392,70730536080009972552138919),(1393,136349643128921),(1395,36574175471404740985954321),(1396,4464621029224211488785),(1398,837755298839748666),(1400,1860030631871332366),(1401,132506923630768),(1402,16644243545),(1404,12322906976431257542726),(1405,12322906976431257542670),(1407,10201538649),(1408,1121521663957368967),(1409,73146948904731627220058258),(1410,100067235807295),(1411,14564303000),(1412,36574286102347181608861728),(1413,1080963977804906559),(1414,100067235774527),(1415,1121529910495944877),(1416,11342651537),(1417,136905507045564),(1418,10201276494),(1419,1053925882802675799),(1420,1089954680358510679),(1421,12349464749),(1422,12349513888),(1423,14027415690),(1424,57128607985339099164016703),(1425,12349472919),(1426,284753715345052500817749450778),(1429,101167352037537),(1430,75264635363083714307678358),(1431,9150666051479267508390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2073540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bb41d686131611 0x53c00287b70f8a 0xbac57a81810102 0x25410f801705a2) (w 0xf2c15040818682 0x10b42228477075a 0x16dc2d987b50e36 0x51c10b820d015e)) (q (w 0x2041b4835b06b2 0x87c00b8341012a 0xe0c4e44081800a 0x6064698111029f) (w 0x140408a430666 0x21c57a83ac8103 0xb2c09b82730106 0xda41ad814b02d2))) (q (q (w 0x634171833d146a 0x87c00b80050102 0xd640a581c88103 0x17b2041c2e706b6) (w 0x11b418441a582d2 0x7263ed873d0dfe 0x12241f880a11451 0xda40e48855074e)) (q (w 0x5c09e82e7034a 0x6a420940a1843e 0x4f417381a50142 0x10f423a8af48143) (w 0xb9c04183330142 0x87c00b813d0312 0x131424a8ab08143 0xde41bf87bd0356)))) (q (q (q (w 0x1ec22283ad0146 0x1bec3d987b50e36 0x20c1b481a50666 0x14040818905ce) (w 0x20610f80170142 0x286390815f0e01 0x99c18286e31155 0x3e382800e827b)) (q (w 0x4f41c7834902be 0xbac57a82e310aa 0xd0c1ae821f002e 0x1ac01c413d82ae) (w 0x4f412d82650442 0xb8c17582d1043e 0x2040ab834306ba 0x1ae094826e8073))) (q (q (w 0xbac17183430072 0x1c440af86f28073 0x56c2fa413d89a6 0xd0404a41a98692) (w 0x2b4409e81a90393 0x5c17180390443 0x2fa01cc081043e 0x2fe1b4835b15a2)) (q (w 0xe604081570072 0xb9c1b481a50279 0xe1c0af86fa84df 0xd0c0358a430e36) (w 0x88417582e304de 0x1405f826f05c6 0x2040ab826f0072 0x1c6a01cc21f002e))))) (q (q (q (q (w 0xfbc41f406b873e 0x2062428487042a 0x1ca205fc2e7112d 0x56c3a14221888a) (w 0x1f7a0d4c1a90692 0x1f9c37f87e315d2 0x974182426f8e3e 0x96c1ab428184b6)) (q (w 0x1b4c47642a182de 0x108427684568613 0x3121c3c1fd11ae 0x146402340c5831a) (w 0x8c60c48230871f 0x1bba150c33f0541 0xfc4386416f82de 0xfc4578439f8fca))) (q (q (w 0xd0407543a18cee 0x2c003813481d7 0xeb641b80e8826b 0x21821fbc3410de9) (w 0x25941fb43fd8992 0x1eda209c3410a42 0x85c133441795da 0x10c60e884bc8843)) (q (w 0x1fca226c7430be9 0x1fc2229c72d088a 0x11143da4455962e 0x111439f44658e36) (w 0x3941ae447f8e22 0xcfc41d40e584ba 0x1c3c03d87e6891f 0xa0e141870c8923)))) (q (q (q (w 0xc3a186c0050619 0x14188430f800a 0xc2e002830a8623 0x9d224ec00510f1) (w 0x21c0624275854a 0x104e0c68412818b 0x112a05cc0bb0171 0x57c019444b831a)) (q (w 0x134600286008067 0x113a14dc15f0535 0xbbc23a417782ee 0x7a617781e8889f) (w 0x21320dfc4a3037d 0x171432644758b86 0x134e00286408947 0xb720c7c18f0d19))) (q (q (w 0x1402942dd800a 0x113e0c4844e80a7 0x63a0f4c18903d1 0xfc41f1418f868e) (w 0xdb61b683de89b7 0xd843ea8a0b0f91 0x1c0c23686f287bf 0x13be108838289db)) (q (w 0x128a0a7c6d3029d 0x57c38d44a38992 0x8340fd44f38df6 0x14061718b1c89ef) (w 0x25228bc42106b9 0xcb41ff4535865e 0xdfc3fe4557865e 0x1f222adc4391412)))))) (q (q (q (q (q (w 0x5ec10c42998532 0x15ae003800b001a 0x21bc1ae820d0301 0x5fa0c0c5010666) (w 0x128c37d458384fa 0x128e00287c10f7a 0x22f22c4c4430f69 0x1b4c2ae458f867e)) (q (w 0xfdc2d981010956 0x132e26582368b77 0xd7a2c4c5890f89 0x95425145e9849e) (w 0x11b440244a3847e 0xb1c17381808bd7 0x1404199835d06b6 0xb1e1a085f28303))) (q (q (w 0x8b6164822d0639 0x8b22f6c1e70705 0xcdc29d422d8222 0x11b404643378642) (w 0xcdc0f6853a8be7 0xcde236842a83db 0x7b209dc16b0275 0xdfc3f2416b8346)) (q (w 0x14ee5048439103e 0x83e49e820f071d 0x21ca183c3070e05 0x7342f6438f800a) (w 0x15022fac23b047a 0x141a2fbc4a90956 0xe3a2fcc4a70956 0xbcc03c438f9126)))) (q (q (q (w 0x1ec1d084868c03 0xf3c36c43a187e2 0x17962f28976879f 0x184617c89790085) (w 0x17a2309c8f71345 0x163c08085e985ee 0x1ad2312c16d1492 0x2672317c62b0ce2)) (q (w 0x12a4014463795c6 0xe2231cc4a70316 0xdac4c9463b8a32 0x192e2e187e68c83) (w 0x974326c5c303fd 0x170c2e6465184c2 0x19ce2e188048cbb 0xe82342c793092d))) (q (q (w 0x79c36943a1875e 0x1a2e190831f04f6 0x2862346c24f1485 0x1a4619980e9075a) (w 0x21d234cc16711d5 0xccc47382570ee2 0x9ec12786d28d3b 0x234c0f989c90ca6)) (q (w 0x7340de46a98666 0xc2608083088d5b 0x91c0888ac70595 0x68c56582cc8223) (w 0xb142fe41118222 0x17140438828848f 0x16f42ec8436858b 0x134608f84d08bb3))))) (q (q (q (q (w 0x1d62010c0210371 0x27aa0dcc2f905e6 0x17f63fc833305e6 0x17f417981e70ec1) (w 0x17b2357c7f9120e 0x241c2fe82f311a6 0x14da2f6c7f90666 0x19dc35984870786)) (q (w 0xfec04943c387ea 0x1d4410b89b28127 0x170c221802c87eb 0x20b417d8368805b) (w 0xbdc17883fe8d63 0x1401587c28d6b 0x1b361fd84748d83 0x1b662e182c51059))) (q (q (w 0x5ea321c6430e95 0xb3416581ad04fa 0x1b8e17782ca82f7 0x145654d88bb0a29) (w 0xc2373c1b10061 0x102c33746e9835a 0xa9615285b48ddf 0xee2379c57f0b42)) (q (w 0x1c06343b98796 0x31e519800b8016 0x130237acac713d5 0x13062de819d04e2) (w 0x11822ecc2710bb1 0x7b2351c4fb0d46 0x102c23041ed825a 0x10ee205843a88c3)))) (q (q (q (w 0xf2628383c90d71 0x141e323839b0975 0x2cbc31888590979 0x92e0f5824a8c63) (w 0x37237fc0fd0475 0xa7c2af47039506 0xb9c0db4733855a 0x6dc1168358836f)) (q (w 0x6460c8832d0342 0x95c329806706bd 0x26543b0406783e6 0x192411b8a550972) (w 0x55c06d422d83e6 0xbdc0ad872081b7 0x49c39f44b98e7e 0xd6c178872102b6))) (q (q (w 0x49e06d8157065a 0xd741af83310971 0x2cc093876104be 0x5a059c15701b6) (w 0x574050873f0cbe 0x136a050c0b30e02 0x138c2a340b3875e 0x49e050857281b7)) (q (w 0x79c1be8b0f00ad 0xcbc124865280af 0xbcc267437d83ce 0x8e011838a8973) (w 0xf5a1c5c2f903f9 0x14b407443d7865a 0x294424a8575031a 0x133e00083350002))))))) (q (q (q (q (q (q (w 0xe2a2bac3330001 0x1714294438b89ce 0x1c5423385350e02 0x1d842ba80010142) (w 0x14a658684cf0716 0x1d8429480570d15 0x1fb426785750716 0x1b9c37f40578002)) (q (w 0xccc025814b029a 0x43f6802b161a 0x133e0a686fe8717 0x1a4438085670d99) (w 0x59c0b4888515ea 0x1fdc000879f0142 0x1f62294c52d00ae 0x45c3f480dd0c26))) (q (q (w 0x173c455832108ce 0xeb40e682a90ec2 0xccc294835d06b6 0x1fdc2e080010fda) (w 0x14b41c587f100ae 0xfc370896a8717 0x2bd41f784750ace 0x1fdc05087d9002e)) (q (w 0x109406084148a53 0x9ec012831f0aca 0x125402b8528804b 0x1c82060c0010716) (w 0x1e7c06082d9002e 0x295202bc0570fee 0x15843b081a70862 0x1254012805703e6)))) (q (q (q (w 0xd7202bc0010716 0x1fe419981c7099e 0x8da060c7ed0002 0x93c060438b89e2) (w 0x1d82060c001004a 0x401280c106fa 0x8e401082368183 0xc7435e8a988043)) (q (w 0x424b81f30426 0x40f98a3c882b 0x93c20a87608863 0x15c06084970862) (w 0x840c386a8882b 0x30424b81f3082a 0xd6a060c0570002 0xf5e0b481a507ae))) (q (q (w 0x14d40d286f30ec1 0x1c04233843d15ea 0xfbc03d812710ae 0x28400085c50fb2) (w 0x49e00b8787161a 0xd21ebc3d70001 0x24c30681c3072e 0x8a430585e307f6)) (q (w 0x27201ac5c50486 0x3e420d80350bbe 0x18342438013072e 0xfec1e18093111e) (w 0x2843e487eb0b8a 0x180c30588930bc6 0x67438082430452 0x106c4cc40138f0e))))) (q (q (q (q (w 0x121c04881c3072e 0x24c447860d0a6e 0x178c2e283fb0786 0x180c359860b1126) (w 0xaf414782430452 0x181c2ea80130576 0xf5c38082430452 0x1d7c3f5819d024e)) (q (w 0x2c343cf80a10f92 0x237c00040138f0e 0x22a42878150806b 0xe7422b40918fee) (w 0x166c2cf84c30852 0x173c0e281d10122 0x1c8411f813713d6 0x59c3fc83330e02))) (q (q (w 0x15c29687ed02d2 0xd400080130fde 0xd61fd84868027 0x2840b48ae70e01) (w 0x74c281855c8127 0xa7403f8ac70552 0x15c3f780931306 0x419982d10a5a)) (q (w 0xed2049c7f70e42 0x89c29b804d07b6 0x544287807e809b 0xccc10087010122) (w 0x104402640918fee 0x19bc23188b90bae 0x21cc2fd86710b7e 0x13d444887e90022)))) (q (q (q (w 0x45c096812b08ce 0x248c287896b03a6 0x7342e7807f0552 0x1fd437a81d90122) (w 0x1d7c3fb85c10126 0x4c586852d0fda 0xccc05880170e42 0x1bd2008c7870002)) (q (w 0x13610682171626 0x2843bc84670ae5 0x19042f240918002 0x10f402b87150ae2) (w 0x143c108878d0bfa 0x27ec2e283fb0122 0x1d8429a8701009a 0x2c400882f905e6))) (q (q (w 0x14b405080010666 0x460098787161a 0x1fa2009c6d70001 0x15e05087d9066e) (w 0x1cfa048c46d0fd1 0xadc134801300ae 0x224c45385d50f3e 0x16343fb401390e6)) (q (w 0x1c042bf83fb111e 0x8fc12782550ec2 0x28419987f901d2 0x4c16881a10a5a) (w 0x16fc43985d71126 0xba009c0010022 0x15fc04887f7110a 0x1cfc05080e90ace)))))) (q (q (q (q (q (w 0x1d840b3872102c6 0xc0412788c90492 0xa6a017c21f0a5a 0x1abc3fb86910ace) (w 0x1c84296835905a2 0xbc0b4870102ce 0x1e7c00885490056 0x4c199802f8002)) (q (w 0x1fd2009c0010b8a 0x15ca049c0110182 0x2462e280a10122 0x1aa2009c0130125) (w 0x4008801306fa 0x514310823c813b 0x19fc5188a59025a 0x1432058c1f3063a))) (q (q (w 0x2c424c89370772 0x28c418e89eb128e 0x4c0f9809d0666 0x612009c0010022) (w 0x93c464876114b2 0x7cc435837d046e 0x4008821f0602 0x15a009c013032a)) (q (w 0x171401788731126 0x4c094873f0fea 0x15e00880c10002 0xfec0b180910e7d) (w 0xc7c33f81690e02 0x46008800100ae 0x4c008802f0125 0xa2c0eb83828023)))) (q (q (q (w 0x4e0f380e90546 0x4600083330021 0x16ca017c18d0381 0x24f202bc335137a) (w 0x1fc454409183e6 0x1f644b787e88127 0x3740b18aff0e7e 0x1fbc24684fb12ae)) (q (w 0x2763f887f50142 0xcc26385070a8d 0x1c841ae81690e02 0xd643ec82d10d3a) (w 0x2182058c2570666 0x28457f88571376 0xd64168869d0162 0x143c04e833304ae))) (q (q (w 0xd6432981d90126 0x95c34e833306ba 0x400887f30122 0x8a04ec5c30b0a) (w 0x36c11d84bf0736 0x1fda011c4e3034e 0x443f9809d010e 0x2c632c8872813b)) (q (w 0x8b40f9851900ad 0x404e84930932 0xc0a02bc0110fe6 0xd6c45482a3028e) (w 0x21c19983ab0126 0x1fcc24980010a32 0x21d457a40938022 0x2763fc8087018a))))) (q (q (q (q (w 0x14fc233894f0ec1 0x31404e857304c2 0x215c1f487f30142 0x2c3400880a10002) (w 0xa5204ec3e900ae 0x30611f822700f6 0x1fcc49e802703b2 0x1e1c0498b0d0022)) (q (w 0x2c342fd88b900ae 0x24e02b87d9013a 0x1bd40ea88e305fd 0x21c2a387f910ea) (w 0x1fa207cc333018a 0x25ac08b84671346 0x1d840ec89bd10a2 0x31407c82610182))) (q (q (w 0x27400887f30002 0x19c42fd88b90fe2 0x1f64586809310e6 0x1b7202bc0570f0e) (w 0x1fc56389230a32 0x21c2e187f68127 0x15e02b80110fe6 0x11d42b380a70c69)) (q (w 0xfa43fb80a115ea 0x21c11d80590a8e 0x71c0ea82f705a2 0x166199826106b2) (w 0x2c3457a85c305d9 0xd6416882f700b2 0x15c050876104c2 0x21c3fb80010666)))) (q (q (q (w 0x246202cc0110fe6 0x44c880eb02ce 0x4600887f3010e 0x25ac2af80a7159d) (w 0x16413d8579013b 0x402b83330022 0x4617888e68003 0x15e002802b0f31)) (q (w 0x173a02cc0b10d0d 0x29e1ae835b039a 0x111424488c51411 0x3064d786868163) (w 0x6fa07cc8d10869 0x1df427f4127877e 0x1bc416c870e830b 0x1160228a4e837f))) (q (q (w 0xafa0c8c2e30321 0x68412481e7065e 0x1f0c06f80b08343 0x1f42058c7b70e36) (w 0x7061b1836709f2 0xffa0e1c33d07fd 0xd741ad81cd0552 0x9c0e88888842f)) (q (w 0xda449180a6804f 0x4a419c832102c6 0xa3e0af8aa4845b 0xa561ad829d014d) (w 0x235215bc913090d 0x3c42c142bf87de 0xc061bf843a85db 0xc0e4018a950ffd)))))))) (q (q (q (q (q (q (q (w 0x20a0f6c1ed05d9 0x168a0f6c1ed0666 0x12b41ba84a908ae 0x3b416081ed06de) (w 0x154c205830281db 0xb062e2803883db 0x602057c147015d 0x31443b844b028e)) (q (w 0xbac05789e08303 0x2be13f832f0302 0xccc46980830da5 0x1122057c0af04e6) (w 0x240a0c0c1910346 0x237405c865b0582 0x211c0c08333010e 0x29bc54088d90596))) (q (q (w 0x646057858505d6 0x19d4139c5c30071 0x64446e80b91206 0xccc05788470596) (w 0x2bc16488d90302 0x12b425583aa8173 0xc7205cc0b90303 0x6840228383069e)) (q (w 0x289a022c2e705c6 0xb9c17181ff04e6 0x9fe0a380a68343 0xc7417382e3014a) (w 0x60402281a1065e 0x1160c880b9015e 0xba40ab806b1611 0x1458d88bf05a2)))) (q (q (q (w 0x6bc2c484a2814b 0x239c1518005008a 0x140403f875502ae 0x11400280a51486) (w 0x119c2d98567036e 0xc141cc40a58b6e 0x1d540ab88e704aa 0x16dc233850100fe)) (q (w 0x2e658d8448815f 0xb442b385c31091 0x22fc05441818172 0xba457a818102ae) (w 0x29405789650172 0x6dc2d985b708ce 0xb9c0c140a591a6 0x1122057c24f0346))) (q (q (w 0x2b4405cc759069e 0xd041a1833d015e 0x2bc05c40a5814a 0x2e62558341067a) (w 0x82400781510691 0x8fc12b825505d2 0xada007c7590892 0x2344004151860a)) (q (w 0x60e0a582ca8303 0x60c4a3846702a1 0x239c11f81570b86 0x1404171875504aa) (w 0x12ac28781b7001e 0x15ca0a8c0a50172 0x60c4a38467060a 0x60a0c8c00502ae))))) (q (q (q (q (w 0x6443e041a38546 0x1d54473825502a2 0x170c007850105c6 0x2e40db850f0956) (w 0x8e2007c045014a 0x92410880b9829a 0x2940078151917e 0x2014335874c801f)) (q (w 0x20ac3f383ef13f6 0x92402287c5121e 0xd0400788bf02ae 0x63c1e78476814b) (w 0x16cc2db842d014a 0x296124834102a2 0x20ac387838f0069 0x55c4738255121e))) (q (q (w 0x7fc28082e30eaa 0x11400787c5036e 0x2bc0e74151814a 0x119c4a38182831f) (w 0x7fc171850102a2 0x3c052818f036e 0x2961f78b14801f 0xbac58d415188a6)) (q (w 0x2cb40074183801e 0xb8c16586830546 0x15fc0838104831f 0xb8c1a9800f05ca) (w 0x41e2808755031e 0xbac54080af0891 0x41c0c1800f0b0a 0x7143568ab0801f)))) (q (q (q (w 0x2cac1af40af83d2 0x2a042248087015e 0x41e17580450b0a 0x24720c1c2eb1645) (w 0x22c411830b091a 0x171416287c1103a 0x60c37182690072 0x7a4043800f078a)) (q (w 0x1141758359064a 0x159c2d582310406 0xd64083831b09e2 0x112404381e9015e) (w 0x16145408045001e 0x14ac11440af85d6 0xb3411f807b032a 0x1fcc40082810fc6))) (q (q (w 0x52c4ea870b0e92 0x1f041a081c906d2 0x262c0ab85bd0582 0x11400783c50072) (w 0xbac05780eb05d6 0x16dc1e78402815f 0x80429383890a8a 0x1452083c34104ba)) (q (w 0x1b643fb88050922 0x16f4482864b09aa 0xfa41b6803f0072 0x26b42a384970b56) (w 0xb340e581ab15e6 0x2fc0d281570296 0xda4568844904c2 0x5c57a8045078a)))))) (q (q (q (q (q (w 0x2bc00781070342 0x20c13981fe807f 0x3c1e28107007e 0xe201fc0af008a) (w 0x3c1e2803f121e 0x18ca01fc0af008a 0x201441387f70816 0x170c36c864b120a)) (q (w 0x190429e86470072 0x9dc4a385b30926 0xb2c0ca82690546 0x21c0a58163059a) (w 0xf14280833d0eaa 0xfc171800f008a 0xcf40d189748107 0x20c01f82e30a02))) (q (q (w 0x2be043864a8107 0x2fe19e857f0209 0xb8c0078017121e 0xe0a01fc083007e) (w 0x10e2041c1c71246 0x60e222814b81be 0xe320c7c1471461 0x93c1248353005e)) (q (w 0x2c4c27786528323 0xccc2f68907005e 0x1ecc3ee81910562 0x64615885f1000a) (w 0x143d98333003d 0x7c1a9818e803f 0x1ecc15885f10322 0x1b9c435401f800a)))) (q (q (q (w 0xcb451881450286 0x1ecc16d837d071a 0x9bc2b38691000a 0x1f9c10a82d908ea) (w 0x143d98305003e 0x59c38f816902ae 0x1eca00fc2b10be2 0x42a0a1c0050666)) (q (w 0xaa444985b508ce 0x7542ca838d0db6 0x29f2085c5bd098e 0xfa41b684750ace) (w 0x239c48c810b0a8e 0x1f9c10a82d90286 0x1c7c0b1816902ae 0x95c15885f102ce))) (q (q (w 0x7e00f8087003e 0xc8c38b84451619 0xd3400f87848217 0x4a45928734803f) (w 0x50e0028781022e 0x1e143ce85bd0071 0x7c3ce418f803e 0x646374886a803f)) (q (w 0x1fc233850f0d45 0x1f7c154848d0b6a 0x40c460840b0bea 0x76418c83170fca) (w 0x29d40d6823d130a 0x1f7408b812b0fb6 0x1ecc0c887e10fb2 0x40e0c7801f000a))))) (q (q (q (q (w 0x2b5c0bd89230719 0x7c0c7810304c6 0x63a081c0050f66 0xb3c00287b30466) (w 0x2243ae812b04fa 0x63c00287b30206 0x91c0884103803e 0xc47081f10062)) (q (w 0x7c0c7821f0206 0xc600287b30fba 0x143d981f10479 0x3c4077875d11c2) (w 0x63c10f801f0062 0x3bc3ae812d02d6 0x1f743d9803101e2 0x7e002818f003e))) (q (q (w 0x1f8a018c5710759 0x15fc0e940ef8b8a 0x40e2e1870e81e3 0x2b32076c0ed0599) (w 0x3b41644111831a 0x5ae275854681db 0x12a0bdc4ab09dd 0x119c242404b867a)) (q (w 0x97c17b8356831f 0xd34436417182e2 0xd62e280348323 0x7a0d0cabf003d) (w 0xcc00f40a38146 0x68e002820a8067 0x7a0d5c8d304f1 0x52400f41ad9242)))) (q (q (q (w 0x6be4b4801e8293 0x132049c18d0125 0x170443f404d8426 0x8e1298022836f) (w 0x8e2009c1f30025 0x42c00e41e983e6 0x80e2e083fc8217 0x1a105c5c505bd)) (q (w 0x63a003c2f705e2 0xccc04e418f8cee 0x13f4350822a813b 0x3c01c83c4842b) (w 0xe619e89dc801f 0x8c6124895106b9 0x53e19988d3029d 0x3e022803f001d))) (q (q (w 0x1c0c49681ed11fd 0x1164a386d2807f 0x9342a28b1f0a15 0x7b628e81eb1106) (w 0x1502119c85915e5 0x146c1e485450bce 0x163a11ec97d079a 0xb64429424782da)) (q (w 0x860f58020849b 0x98e2db88f506b1 0x1494028839b0805 0x7da137c5430a8e) (w 0xf8a0fbc7150436 0x9ce27c821b942a 0xd1213bc2d9057d 0xaa415242798af2))))))) (q (q (q (q (q (q (w 0xa060af885684fb 0x1ca2152c00f0001 0x271c21b87a701be 0x5ae129816a8563) (w 0x1b7a129c401152d 0x142c41242b78816 0x265a15fc3a9075e 0x98406d42c18ae2)) (q (w 0x1bdc4a085ca858b 0x260a164c92d1146 0xc22165c00f0686 0x3c39b42cd8582) (w 0x67c25b42cf85b2 0x23e450e419f870a 0xc1a16dc40b1412 0x267442b8a2908da))) (q (q (w 0x58c0b48a2885bf 0x18544ed843685c7 0x110c42b42e59166 0x7e611781f885cf) (w 0x25f2117c3e910ad 0x1cda174c519137e 0xbae007871913e2 0xf601e817709a5)) (q (w 0x28f436986ad120d 0xa02176c571013a 0x1b442b7428187e2 0xfc06e43038ba6) (w 0xc1e00f8856807f 0x18a18bc03b086d 0x102c2ec40638b86 0x111406f82b48637)))) (q (q (q (w 0x131c019432f82b6 0x474551403385b2 0x219ac01f0762 0x21411c433781be) (w 0xd7434f81ce8673 0x76411c814d06be 0x119c13143458b9a 0xfec2df85730bae)) (q (w 0xd541a9882b121e 0x140ab834504ae 0xd6a131c5cd0f8a 0x93c0ff81cf01fe) (w 0x98c1a282570492 0x95419c40ff8b9a 0x17340ec80ff0e1e 0x5d40bc84fa81ff))) (q (q (w 0xa0c304822682f3 0x1446d87c2839f 0x4c1a6879483ff 0x2054189800f0f5a) (w 0x7fc00287c30a5a 0x4e00287c310a2 0xafc11f826d0cf9 0x11b45518359006a)) (q (w 0xc143a5870d1006 0x1bd40ab816302d2 0x7c2de800f0d82 0xc5418c81170a5a) (w 0x7fe00980050f86 0x68441281f31391 0x1e543a5870d1006 0x1b041a6816302d2))))) (q (q (q (q (w 0x45c0ff800f0f5a 0x4e00287c30026 0x200c0f481a11049 0x143e18117028a) (w 0x5a438681630e96 0xd343ca82570d82 0x4c414800f0f5a 0x143e188db0343)) (q (w 0x7fe06f81ac83d3 0x8c3fa8af5103e 0x239c24983ff0372 0x205418981f303ce) (w 0x7a4341825702ae 0x1f0c1cf81670e5e 0x1b043d68169000a 0x21440098829001e))) (q (q (w 0x4e0d080050f86 0x1e541a6800f0f59 0x4ac42840138026 0x4ae58c82808047) (w 0x1cbc3f287f50e1a 0x4c0aa801702d2 0x56c3a541a18db2 0x3c011828883d3)) (q (w 0xd6c0a388508047 0x8e011832d053a 0x2c0c05d814d0341 0xc4c14a8319001e) (w 0x73a05dc8150046 0x2ec1ac823f0026 0xc4c36c829502d2 0x1e5440a802303b2)))) (q (q (q (w 0x224c21587e48047 0x11e205dc01310e6 0x8c05d88030dae 0x11c405340bb9052) (w 0x2ee36c80ba8343 0x2ec0e7c6d703d1 0x2ee00b872f0046 0xccc455821712d5)) (q (w 0x102441641e988ce 0x73e0e7872e842f 0x2bec23380771049 0x1f94141839f090e) (w 0x155c17c821684c7 0x5a41008a5303d2 0x224c0e7826304ca 0x4c40188730cb2))) (q (q (w 0x2ec00b80230f2a 0xc9445a40238db2 0x8a40bb803d0af6 0x2ee2fd88b9044e) (w 0xc94168803d0575 0x2ec11f835d06be 0x1d2a01ec5fb01e6 0xb5a05dc4430d62)) (q (w 0x196401e83e30246 0x120201ec23510e6 0x1f41ee88d108d6 0x1db41bd8381007a) (w 0x1cbc58c80df0306 0x1f543bb8157002e 0xec00787ad1026 0x1fd400988731126)))))) (q (q (q (q (q (w 0x1f0c40186d90fca 0xf203ec7950046 0xe0423683dd05c6 0x1db44ce885705aa) (w 0x1cbc58c80df0306 0x1eb440987d50eee 0x4c439803b001e 0x1ad40da403d8fea)) (q (w 0xfbc1cf8829058e 0x19ac05d885682ef 0x1f401e816702ee 0x200c36c87e50fea) (w 0x8c3e187950026 0xf635a835e8047 0x16d203ec4470295 0x6ac2a240bb8b02))) (q (q (w 0x132a0bbc3890297 0x1d2a0d5c1870396 0x4c2b9846d048e 0xfc436c88030046) (w 0x137c28341b58fca 0x16440f41cf87ea 0x7b42498825039e 0x200c3f280230026)) (q (w 0x1d2a0e7c6d90fea 0x8c0ab815d0b1e 0x6d458c820a83d3 0x7a43fa87e50026) (w 0x73c173882c836b 0x4c0f481b51052 0x1f941f886d90fea 0x43e12b810e836b)))) (q (q (q (w 0x59c2f481c306b5 0x6d60da80230d6a 0x4c0da812b0e5d 0x4ae36c87f50fca) (w 0x11b40ab828f0c85 0x8c009896d0416 0x2c6439788030fca 0x71c1ff41b58fea)) (q (w 0x5a411888b714a6 0x1c340428a3704b2 0x20a40e1c0230256 0x59401e41b5836a) (w 0x8c042824b036a 0x8c552812b0e1a 0x11a44b6403d8256 0x64c344863d087e))) (q (q (w 0x8fc11c81d900c2 0x131c08485390a22 0x207c1bc837b0976 0x124c412805915f2) (w 0x1acc44a894b007a 0x20a41f785dd0b7e 0x4ac38680850386 0x1f9440187f50db2)) (q (w 0x8c00988130faa 0x8e0b685e88027 0xf621684230abd 0x176c26b86ab0615) (w 0x1202030c27101e6 0x1cb2084c46b07d6 0x170c2e28731010e 0x227423087228257))))) (q (q (q (q (w 0x1bc400980350cee 0x236a01ac11702ae 0x2260a2808910fa 0xc640a785790139) (w 0xccc4698083038e 0x20c044823a8107 0xd641be865303e2 0x2892041c33306ba)) (q (w 0x9240a78a3d0af2 0xccc0418257049e 0x24dc1dc82228107 0x2264b583331462) (w 0x4b6199812d1461 0x5fc0d8814510d5 0x29640448499025a 0x3a451881f3063a))) (q (q (w 0x53c08680830666 0x432044c257049e 0xccc151831f028e 0x93c0a7808904ae) (w 0x4360a389228113 0x1d640e3814d0475 0x2241ac835d021a 0x442044c33311a6)) (q (w 0x3c041808903ce 0x2262e287aa8107 0x224c09584450905 0x3c04482b90c3a) (w 0x43406f812a821b 0x43600785bd0112 0x2c14243840b1569 0xc14014810d007e)))) (q (q (q (w 0x61c46d82690a6a 0x124c06280010026 0x234c05381570ace 0x22a417d859908ce) (w 0x8341ac82d1031a 0x221c10887790666 0x20c007811103de 0x1e841d0877e807f)) (q (w 0x4363d486f90f3a 0x2c2c582817d0069 0x4340ab80130ae6 0xd618281570002) (w 0x4ac2e2817d1001 0x14d418280350112 0x31400980830002 0xbec233815703de))) (q (q (w 0xfc10683591152 0x63419988d3014e 0x3c08882110ef2 0x8342b88132806b) (w 0xfe199800f110e 0xd6c1ae804d1305 0x1360c68333001e 0x2622086c083002d)) (q (w 0x43401f804d028e 0x140c1764035806a 0x2c4c074878b152e 0xccc469800f0ae2) (w 0x34201fc087006a 0xaba026c42f016a 0x109c2d340b585e6 0x29f448381cd03a2))))))))) (q (q (q (q (q (q (q (q (w 0x13405a80d1829e 0xccc469822d063e 0x234c11680d0809b 0x5a421040b58666) (w 0x62414e87f906b6 0xccc1d5804d016a 0x190419d404d810e 0x241c0e681d1085a)) (q (w 0x8b4026857f029e 0xd4041833311a6 0x2d62e28800809b 0x1e2408581430039) (w 0x1e3439640d1801e 0x234c13f410b8de2 0x1344f389eb063e 0x436199803f001e))) (q (q (w 0x1eac400887102f9 0xc1c1c9895c8223 0x42c08885c50f1a 0x40098aab060a) (w 0x147c038813f02ae 0xc6400480b703f6 0x8fc12f810d14ca 0x29c48381cd03a2)) (q (w 0x279c287814f13d6 0xfc026896b0ef2 0xccc469800f010e 0x260a01fc0350106) (w 0x136007835d026e 0x1ff440082031009 0x45c23380130dde 0x248c487896b013a)))) (q (q (q (w 0xb4404982a9053a 0x4015835b1306 0x2bd40418333001e 0x9ec04e4071807e) (w 0x37c3d5409d8af2 0xd343d340a78e5a 0x7940d640b78f1e 0xe4c05183f100f6)) (q (w 0x7c05b816906fe 0x215a051c157001e 0x1c4051812b02ae 0x3c000803f15ea) (w 0xfc438f40b78106 0x1c40b486f1016e 0x3c1f8879c816f 0x37c47d86f910ae))) (q (q (w 0x2bd40518157016e 0x5a40418001007e 0x6fa05bc071001e 0x3cc44a82bb1352) (w 0xdfc21c86690cca 0xb643f3410b833a 0x44623386ec821b 0x192c3f384850b26)) (q (w 0x187430a88930daa 0x674085810d0576 0x2bd4051801d02ae 0x20c0078001007e) (w 0x4360388169016e 0x241438382810fbd 0x1c40518169021a 0x3c000803f15ea))))) (q (q (q (q (w 0x42c38f410d8106 0x43439480b702d2 0x2bd403880a3003a 0x20c0078001007e) (w 0xdfc1f889b48147 0x5a437c879d0217 0x2dc05188fb0f4e 0x457a807102ae)) (q (w 0x1e72038c00f007e 0xa8c07440a3801e 0x107a05bc05f0516 0x10cc46680c90ad2) (w 0x3261c0837b01b2 0x211456181cb0151 0x10dc0648013013a 0x1e8411a846d09ba))) (q (q (w 0xf941bc837b0702 0x19ec47888b309b6 0x23ec1f884890cee 0xccc469822d0e6e) (w 0x1e8c3a98071006a 0xfc3d780011516 0x3c3bf807b0e32 0x28e0ab80a30106)) (q (w 0xd6c4c180930099 0xccc00786f90146 0xa2026c03f0106 0x143c28181b7098e) (w 0x2b1c03f87ab016e 0xb4411f81cd013a 0xd6c1ae898308e6 0x2a2c03880350666)))) (q (q (q (w 0x3c01f87af0002 0x1340b4804d0106 0x1160cc8044809b 0x170c15b81110119) (w 0x25aa046c74d0e82 0x9342b382e5031e 0x28e2f9880505b2 0x11b40be83f10c95)) (q (w 0x2342e1870f100a 0x32619988d3045a 0x3242f98b050145 0x234c116800f011a) (w 0x17cc391408d8666 0x8b4046812b0e22 0x20c000833311a6 0x5a40ab804d001e))) (q (q (w 0x274009803f15ea 0x71c4d28402811b 0xb144ff835907a2 0xccc046814f04c2) (w 0x2360388169006a 0x28e095822f0589 0x116469804500bd 0xc7c08b895b0e45)) (q (w 0x1dc4ba84670546 0x53c04e8013008a 0x1c5c095834d0146 0x457a808d01be) (w 0xfc01a80830666 0x55c0268071001e 0x223c2768484808b 0x224c242887100ef)))))) (q (q (q (q (q (w 0x3441a68872811b 0x28e0ab8333063e 0x29e05388710301 0x1d6a064cb050c6d) (w 0x3843898711023a 0x1db44e0855501c6 0x3242058a0907be 0x3260098af50002)) (q (w 0x102c391862d1009 0x119c4b585670aa6 0x1dc33b88b30192 0x2dc27a8071095e) (w 0x1b6c1998083006a 0x1340b4808d0d8e 0x2bd44878013014e 0x40ab8045007e))) (q (q (w 0x2340518269001e 0xccc4698001045a 0x55c026800f0106 0xfc4878af502d2) (w 0x2b12026c013008a 0x17443fc81c503a2 0xc10c4077892a 0x21443fc81fb038a)) (q (w 0xd404181470ba2 0x1dc02f80e90ab2 0xccc026809d029e 0x11403880350106) (w 0x8fc2a5801c8007 0x654597404d86ba 0xac038890f009a 0x140c04981d9039a)))) (q (q (q (w 0x1741ae808309ee 0x260c03f8ac71246 0xc1ad803f001e 0xccc01a86990666) (w 0x21c2e2808a8007 0x18a01ac3c50cba 0x87c01a403f8b8a 0x99408140358006)) (q (w 0x17619b82bc809b 0x17e0c8883d0bc1 0x14140954063930e 0x400788fb01be) (w 0x21c326829d001e 0x249a038c26104ba 0xc44194811b0232 0x89c30288a300a6))) (q (q (w 0x16f40cb819b0922 0x1dec40b87d704d2 0x1862029c0870f8a 0x14c3a640778b7a) (w 0xa74146803f00f2 0x3c04388fb00ee 0xc2e1803504d2 0x21c3268265047e)) (q (w 0x14e038826104ba 0x13da038c4ad0b21 0xbc4f58a650012 0x26018800f075a) (w 0xc4004802f050d 0x14c10f800f121e 0xdac292814a8013 0x24141bf80ae80a7))))) (q (q (q (q (w 0x10e42458379097e 0x143c4a5803b09f6 0xae42a1861b0c3a 0x2bd406f81d5038e) (w 0x16f40b3812b05fe 0x3c00082d111f6 0xd741348035010e 0xfc0048359053a)) (q (w 0x3cc19b82b880ef 0x15424584fb0d4e 0x143c00188630186 0xb4413485bd1626) (w 0x4ac0078089007e 0xa1a03cc90f05f6 0x3c03b80790006 0x241ac829d006a))) (q (q (w 0x1de2e187c48013 0x15424b87930201 0x27dc14380c30ae2 0x3c48783330682) (w 0x2f41424055853e 0x3c4ff850f0b56 0x67402e40798666 0x252c2ea8079120a)) (q (w 0xc2c09586290c4e 0x23ec03b82610c9e 0xd0404382870c9a 0x9a400785bd0666) (w 0xfc02a829f064a 0x135a004c0350012 0x22b42ea819102a6 0x9c418586290c4e)))) (q (q (q (w 0xcf405d405d833a 0x149c292864d06ee 0xd6203cc8af010e 0x15e4009407f8552) (w 0x23f4178864c8107 0x22e043816706b6 0x2bd406f82d90635 0x3c00088fb0256)) (q (w 0x27619e864c8127 0x21c0b3808b11fa 0x2761a0809c8117 0xb6c18d845b0e99) (w 0x406f8af50126 0x24e00788fb0256 0x2051c26102ed 0x8ac30586591536))) (q (q (w 0xfa4028810300f6 0x3c47d819d0b7a 0x1ec0b48102814f 0x10940538544816f) (w 0x125c130818b0012 0xd405789ff120a 0x2dc0d140bb810e 0x23ec0ce805d04e2)) (q (w 0x2ec00940b7801e 0xc944ff8905016e 0xfc051833300ee 0x28e0438035015e) (w 0x255c05bc2050ce5 0x151c26382f50d1e 0x984043800f11f6 0x2f61d786728177))))))) (q (q (q (q (q (q (w 0x158c57a84050ec6 0x29c1b685771622 0x41bf80bb07d2 0x21c0048035001e) (w 0x143c0c5803f015e 0x29e25784970146 0x2ee03d82010205 0x2ec061c0bd0429)) (q (w 0xfc05780350b7a 0x674051850f04c2 0x326007808711f6 0x32419980a700ed) (w 0x21c05e40a7810e 0x130c0e38a528193 0xf8403d83790206 0x1a9432c80c904e6))) (q (q (w 0x16ac2ae848b09f6 0xfc0578009006a 0xfa427180a30a1e 0x29c482826101b6) (w 0x86c27e40c9810e 0xd405d80bd817a 0x28c287803f015e 0x29c48280db07d2)) (q (w 0x29e0648261010e 0xc2c314894b016d 0xc94199807704e2 0x2de007808711f6) (w 0x62c137820106d9 0x1a8427d40c984c2 0x16f40ce848d0456 0x36c06484ba81a3)))) (q (q (q (w 0x2ec068890509c6 0x29c0098493016e 0xd413080a30a1e 0x21c47d803f015e) (w 0xfa405e40a3801e 0x21c01f80af006a 0x24140ce80c2814f 0xfc05780350b7a)) (q (w 0x2de043800f11f6 0x255c27d848b0051 0x151c11f82270c0a 0xd410f85bd09c2) (w 0x29c051800f007e 0x27941f340bd816e 0x85435281950cb2 0x19cc2de83af09fa))) (q (q (w 0x2bc01a85490926 0x2de05b8087007e 0xddc326825d00a5 0x21c04e8425009e) (w 0x1e401e8376809f 0x89c11f854500a6 0x122c27d86a71172 0x17dc05b8013009e)) (q (w 0xd42de80a7017a 0x28c04e803f0012 0x13405d403d810e 0x2cc339404d80f6) (w 0x21c1328103007e 0x8fc113860b0cb2 0x2bc02680350b7a 0x13e04380a3013a))))) (q (q (q (q (w 0x3142d9807f0c99 0x14e2a48087013a 0x1934075808b1231 0x13c02980131426) (w 0x274026803d0a1e 0x2bc043800f0146 0x1364e589c8807b 0x1d22027c5c50f81)) (q (w 0xc400940538b8a 0x1fe2e2820880f3 0x18a051c25b04be 0xe4426082d10ace) (w 0x13fc27d83630a5e 0x17c30284a112ae 0x17e2c28191091a 0x12f2031c5c51039))) (q (q (w 0xf41d640a787a6 0x2de08f80b48167 0x14c1d68599013d 0x24026804f016e) (w 0x204fc03d043e 0xd6c0b3812b0306 0x13141bc80b30b32 0x22b401d8225032a)) (q (w 0x27c18886290c56 0x9c402f8063014e 0xd400785bd009e 0xc42498013047e) (w 0x87c004804d007a 0x228c05b83108063 0x37c13882dd0c2e 0x1c542118a7c809b)))) (q (q (q (w 0x13400985711116 0x136000816300a6 0xbec0958003009e 0xc41ae835905a2) (w 0xf40048035001e 0xf40078089007e 0xf400780888063 0x17c31c8808813f)) (q (w 0x1c1447682430026 0x129c40688110f76 0x2401a821f001e 0x27c0188333007a) (w 0x15c434283088167 0x1d424f40bb91da 0x904169801501ae 0x135c15e822b0aa2))) (q (q (w 0x167c0ca8567044a 0xd42de84e7097a 0x5617c81bb04e2 0x13ec12082d3024d) (w 0x123402f839109fe 0x1f4c385801500c6 0xf401a8773101e 0x17140dd803f0b0a)) (q (w 0x17c11f864e802b 0xfc01e803500c6 0x139c053864e80bf 0x1b0c00a812b00be) (w 0x189c456894b0baa 0x1fc138830b0c52 0x2ec0098493009e 0xd410f800f0166)))))) (q (q (q (q (q (w 0xd04192803d0012 0x27c0188333067a 0x28c17c8a528013 0xcf41a0803d00fe) (w 0xf448780090062 0x5620283168013 0x25ca018c2f300fd 0x16cc2da83a50a3e)) (q (w 0xbcc19e857f0b3e 0xc617c8030806b 0x283c2d281d100fd 0x834285403d8062) (w 0x117c02983a913f6 0x172c3638671143a 0x4c23380b50816 0x14842b385710b6e))) (q (q (w 0x24044834107ee 0xc027800f0002 0x2aac16d405f810e 0x1d60fe801308ce) (w 0xb243308aab1411 0x37c0fe801300ea 0x99c095811f03a2 0xda40b4816700a6)) (q (w 0x3c0008089043e 0x17c0188003009e 0x1e2c0de4075810e 0x76c0dd82e0813f) (w 0x37c252829702ea 0x1914289805d00fe 0x47c192833d1196 0xda403a805306b6)))) (q (q (q (w 0x9c40008585033a 0x17c018809f0026 0x224001804f0012 0x29a02ec00f010e) (w 0x37c0e882ab0916 0x10f401a812b00fe 0x18c31c803d002e 0x27c009827100ba)) (q (w 0x40048089043e 0xc4001804f001e 0x1bda01ec08700be 0x4044840b0c5e) (w 0x14c08f8325001e 0xc401e83590686 0x2d4001804f00be 0x27cc2af405d810e))) (q (q (w 0x176c186826902ce 0xe940ce84b30d2e 0x7f4031848b098e 0x1e2c54b8571059a) (w 0x47c0c5805d0026 0xd0c19e805300fe 0xf41ac835f064a 0x3c0048089016a)) (q (w 0x17c0188003009e 0x24c03b403d810e 0x119c339808b0006 0x193450980130b6e) (w 0x146446983a304ba 0x244878207013a 0x118c339405d807a 0x181446d88f7022e))))) (q (q (q (q (w 0x9840c88071008e 0x25d4233823f04ba 0x87c46985b70746 0x241428c800f11f6) (w 0xea449e81d900ba 0x2401e890f111a 0x11c199820e808f 0xf44878009043e)) (q (w 0xf42e1874c808f 0xc3c2e4846280bf 0x1dc2338673023e 0x1a5c2ed83250006) (w 0x131c25986950ce2 0x2428c8113135a 0x3c47d819d121e 0x17448280470916))) (q (q (w 0x17e01e834300be 0x29b403d85310a15 0x15dc0288103015e 0x1a5c45c805f1286) (w 0x26b431d84c70966 0x16f40898261004e 0x67448780090a32 0x3c01e88fb120a)) (q (w 0x11c24c84a70916 0x284c328402780ba 0x129c24c80270746 0x243c28c805d008e) (w 0x5da004c009007a 0x2400e890f04ae 0xc6c00940278b7a 0x2bd42af80df00ee)))) (q (q (q (w 0x3c47d80010006 0xddc21186730256 0x149412b82d108de 0x4447382a90d06) (w 0x2400e85270c9a 0x46013890f0b7a 0x7412b89fb0c81 0x4448785bd0012)) (q (w 0x193447382a90b6a 0x2400e80270a4e 0x39a008c90f0b7a 0x243c47380110006) (w 0x462de8009003a 0x1fa013c087005d 0x2e445f402f805e 0x16f4004801d0492))) (q (q (w 0x2c6c168804c807b 0x7445f81670256 0x21c04485bd0012 0x2c4c143800f0022) (w 0x63401e81d902f6 0x16f4004801d03ae 0x44043804f001e 0x2400e81d7005e)) (q (w 0xc00880870b7a 0xc60438030805f 0xd4507403d8022 0xf401788d30022) (w 0x4404381d700fe 0x462de8009003a 0x4e404b83cb00dd 0x8740fa850b0b6e)))))))) (q (q (q (q (q (q (w 0x9240f585210472 0x740178011117e 0x2162008c5bd0012 0x1d64487859f029a) (w 0xcf41a08373079e 0x16b42de8009003a 0xeda017c01106a2 0x14a01ac59f0586)) (q (w 0xea405a804f09a2 0x119c1998343064a 0xf604381d90022 0xd042fc80350eb1) (w 0x2400e85ad067a 0xbc00883510b7a 0x8cc487403d807a 0x4419e83410c9a))) (q (q (w 0x11e2de8009003a 0x243a01ec14d007a 0x40401a81cb0a86 0xd0411b8509094e) (w 0x742d785ad067a 0x441a885bd0012 0xc2017c03d005e 0xbc1af80110682)) (q (w 0x1934073890e8063 0x74017835f0062 0xcf41a085bd0012 0x2b7a017c0110666) (w 0xccc023890f01ce 0xd0401788af0eb2 0xcf42de8009003a 0x193c09540318022)))) (q (q (q (w 0x2aac0fe853a806b 0x8ec42c8337034e 0x193c0a68001016a 0x224021803b006a) (w 0x16f4004801d001e 0x1e2c1c5403d810e 0x1bdc187801303b2 0x14c05b803d0c56)) (q (w 0x21c0dc8089009e 0xbc45787590062 0xd0c1a08325001e 0x740088333067a) (w 0x1fa017c5bd0012 0xbc018c257049e 0xd042de8009003a 0x72017c011067a))) (q (q (w 0xd042de80090062 0x249a018c011067a 0x78c0ee80ad052e 0x15542a884a10036) (w 0x12dc27d81790382 0x21744a586c30262 0x191446586290c4e 0x143c0dd83250dee)) (q (w 0xfc2468271032a 0x150c2ff81a7120a 0xbc199890f0356 0x16f4004801d0062) (w 0x3fa00dc011013a 0x252c09884fb0b16 0xbc008833310ba 0xa5c181403d891a))))) (q (q (q (q (w 0x77420c84a50b0e 0xc2c2aa855102ea 0xc9401e86290d8a 0x19ca01ec48d0022) (w 0x1b2427c855508ba 0x6c01e80610d4e 0xfc1928271091a 0x24140ca850f0376)) (q (w 0x6ac2a185ff034e 0xc40178333121e 0x2742de8009003a 0xa14009401b8022) (w 0x17fc57085ab0036 0x243c04e81ab0a86 0x2400e83410062 0xcf4199802f0b7a))) (q (q (w 0x3ba00dc011001e 0x171c0f184ff0766 0x5cc16986b70d96 0x103c06f88cb05ba) (w 0xd9401a8001033e 0x252c2ea86c30aaa 0x1bdc314862710ba 0xc42c28325001e)) (q (w 0x18fc031848d04e2 0x16f4004801d0926 0x62c05d8013007e 0x21c02a834100fe) (w 0xbc008833d0036 0x6c0438053016e 0x222004c0110686 0x2400788fb010e)))) (q (q (q (w 0x24043804e8013 0x2403b80110666 0x17ec004c0110666 0xdc427180a88023) (w 0x36a00dc495004a 0x157c009402f838a 0xd624a80128063 0x122201ec5490925)) (q (w 0x24242403f8012 0x1362b88012808f 0x14da027c0090b25 0x2429940518012) (w 0x156004848680a7 0x126202ec0090901 0x244da405f8a92 0x18e004899c80c3))) (q (q (w 0x3da037c0090af5 0x2433140718012 0x1de422801280eb 0x214a03dc0090bb9) (w 0x24453407f8012 0x22e00480dc8113 0x16fa049c00910e5 0x2434040978012)) (q (w 0x1060048040813b 0x27b2051c00910ad 0x2454e40ad8012 0x2ce0048572815f) (w 0x4a05ac1fd0025 0x1e2c00940b794e2 0x2ee00485228173 0xe9a05ec00905a9)))))) (q (q (q (q (w 0x2404040c38012 0x32622c80128103 0x104a054c0a90025 0x269c00940d18a92) (w 0x3162a480c481af 0x4a06cc3870025 0x2443040db89e2 0x3862dd801281bb)) (q (w 0x1bba074c0090cdd 0x199c00940eb8012 0x96012801281df 0x2c600485490161) (w 0x26207bcac50025 0x2406040998012 0x3fe25c80128183 0x4a081c0090309))) (q (q (w 0x2402c410d8e66 0x2ae055801280b3 0x4a088c0090e05 0x2416f411983ee) (w 0xe601c80128237 0x4a08ec2790025 0x24126412784a6 0x4b616080128257)) (q (w 0x422024c0490025 0x2408541098012 0x26004808c8217 0x4a025c04b0025) (w 0x6cc009408d813e 0x4e00d8012813f 0x3aa00dc8bf0f49 0xc3cc4131823e)))) (q (q (q (w 0x1eaa09bc0050267 0x1e8209cc79d0416 0x4ca09fc73708da 0x1cdc09f87a10262) (w 0x222099c001026e 0x8ea09bca091162 0x4fe0d38251010a 0x1e720a1c15b0e6d)) (q (w 0x18043d7845112da 0xd742398ab30f56 0x56c37c87370686 0x119c0ab805702be) (w 0xcf455941458e32 0x72452f8a5306b6 0x51c0ae86f8828f 0x5a0a5c14502ae))) (q (w 0xda452482f70036 0x52c39b814502ae 0x5160ab81468037 0x50e0a281430e31) (w 0xda410082a71565 0x50e0a1801b0686 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(1,187),(2,516155),(3,1026922431410020487),(4,15828387364924935569440),(5,8412526041763293757582),(6,1026919682631073939),(7,183),(8,3539006),(9,72846451650961773337993330),(10,1932160244524965910),(11,1425561),(13,121508249124897),(14,11677450286),(15,639039),(16,71032878224385271357874344),(17,96218610114713),(18,124257364779122),(19,136904902672565),(20,8560329705972183711912),(21,102816552321087),(22,544986138285834302),(23,1085494517749325991),(24,134154512908402),(25,8596727708541870350353),(26,129208120270962),(28,14765432946),(29,3514711),(30,15705333875),(31,193519952724000),(32,34760417753075723381891134),(33,136901010202784),(34,132503701823640),(35,193520221224992),(36,1058472917166243954),(37,131957100290162),(38,16712114290),(39,1693419988130136120),(40,1657386792527724592),(41,1657386792527921232),(42,193520221159456),(43,100066296062006),(44,32342566113845914806902846),(45,129204697268392),(46,193520221225040),(47,15436898419),(48,3247018814125625311254),(49,50583440965664),(50,255042247670909146303851315217),(51,8892389114797312303264),(53,1116994972370542650),(55,279253966913945622),(56,4464503913093844582425),(58,3394597274163891191830),(59,1058473471284658290),(60,9187559541273403990130),(61,3383358),(62,12618117929805699014681),(63,544999332492329016),(64,12987624852550708854816),(65,16443154546),(67,2040049),(68,3440702),(69,3407934),(70,75264487766613126427320434),(72,1085496717980688559),(73,3506238),(74,12617883793),(75,3473470),(76,3800425643785434152982),(77,12416393279),(78,3948017612972844769342),(79,1121515066619011186),(80,704545),(81,48383880839200),(82,83570467741777),(83,8560329705972183736494),(84,1026919682631073906),(85,134155587002482),(86,522480785270915134),(87,13577312602188029493265),(88,460559638038449812276249026592),(89,50582904094752),(90,136904768422002),(91,8338874179505261527154),(92,1121525515335155826),(93,206716307021912),(94,391856603189739542),(95,136901547171992),(96,264950301641537241042660229199),(97,12987624804171660361760),(98,16174653555),(99,72846451628415734097707150),(100,9003029023753044934770),(103,12148015257),(104,136355213844595),(105,13282196222757367775281),(107,1099007517198532722),(108,9187496463389554835570),(109,9187559539074112217202),(110,544992735422562360),(112,9003069557248867238002),(114,132506721820832),(115,1085469777194246313),(116,414381199000584218),(117,4243165518152533000218),(118,1121499123901980838),(119,136903694655602),(120,136905305702581),(121,3547447),(123,1058473471284396146),(124,465522895143708307142464802077541291606022),(126,1026919682966675598),(127,136904768397426),(128,124806650757288),(129,481939041164967978),(130,1121530460251816088),(131,1974445),(132,1585317102519705677),(133,31133086873890274567962641),(134,115461405974642),(135,132503500611737),(136,522480784197009458),(137,15235260584),(140,136903963025522),(141,702640712613085216),(142,120958427046002),(147,1121525514999603314),(149,4464634531777159290905),(150,136903694557298),(152,34760011924705550338056221),(153,100066028052534),(154,1026919682631073959),(155,4243161012903638188054),(156,8855256858895439020064),(157,56825306493165181198278796),(158,85772108693537),(159,127005338443921),(161,100065289355297),(164,299615645461891783584133873686),(168,131951596609617),(181,1121528812326477993),(183,11611119761),(184,103365435662481),(189,130304208887976),(193,1540278906014588953),(208,1121521664158687392),(210,12349415569),(212,6641602578040793268257),(215,34155954829757058545614870),(220,9187505471139035340972),(228,1417361),(233,134156526633141),(239,98967590600794),(246,132506923163821),(252,6862986027123474555018),(255,255042247670913649905022271513),(259,132506923622569),(260,1080962878159519856),(261,508955141706596384),(272,1035911484024758359),(278,15302353053),(280,96218878574734),(282,2028466291749516073564784185065478),(286,1085496718115225780),(290,132502896590993),(291,96218878550169),(309,102266796621887),(314,131957100322997),(315,36574175471417386913234969),(318,14765465781),(329,100067236380735),(330,1026924081147371680),(332,22951780374),(333,36574286196909029418278929),(336,101166680875153),(338,86),(344,846820506821127387566534443087),(345,108202661326189092844003375),(346,27808540869951695685419030),(357,1116991674373087384),(359,702628066148712473),(365,284754017687192385712879280150),(366,11437499272096421175318),(369,10805190684),(372,132506923581661),(373,1121499664932372504),(384,103367400792108542871592982),(386,16107307089),(395,1932092624492707862),(401,100067236323391),(403,819743103312715800),(405,1121530462466408600),(407,27808503953935104232103961),(410,3357667744022092029963),(411,100059249319959),(420,810742502202212376),(421,1053941280395296874),(436,1507485),(440,1085496717980688557),(454,98967590600782),(465,1085496718114914480),(470,1099010266178748593),(478,4169450606598625550368),(482,12483674158),(483,126034501605920164077453324),(507,16376488109),(508,102266795712559),(523,102265051127866),(528,8855504605810728960144),(550,810742502202245148),(551,1121515066954801321),(553,131951596798041),(554,128653061865561),(557,1286201),(562,102264782659642),(568,136901815607456),(573,1121523865061089449),(575,85772108242972),(583,132502762291357),(589,8412526040113757782109),(590,11142315338119512449038),(613,8633913992795529773222),(614,1026924631440031898),(620,103375480398456633684475911),(626,16376365229),(628,1035926881885814886),(633,837753103238774817),(643,127558852821201),(651,72544293780341087542706320),(679,129207381631133),(685,103371643597287042329468950),(693,8523422707025748263080),(694,1675403390463148084),(715,136905036890293),(717,136904701575337),(744,127008761127081),(756,96218610139289),(757,136347495669789),(759,103365838373009),(768,16711590045),(775,111829881506892948957519927),(776,136903694557344),(783,132506922590289),(785,8633783376859517468778),(786,124806315090073),(792,9150666051479267565734),(798,14942313105852063088706),(799,1121523315976298665),(800,14832705692),(803,127558852821192),(807,11812544665),(811,70730683680984159992774825),(812,3514703),(822,2332704912893443004169322554933273),(824,3514715),(833,132503299317935),(838,6862999540671404408890),(841,1914091969341636678),(847,1053944579802652841),(860,129758144512204),(863,96768768688143),(865,3449203),(875,12550815901),(882,1099010266179010764),(885,16617114724944771795730637837180223498),(889,136903963377845),(940,8412526042313250930856),(950,1540278906819895321),(1020,12550865072),(1068,128104850071694),(1070,3481959),(1075,3023183),(1085,132506923532469),(1088,1121524962492252266),(1097,3514721),(1098,3481935),(1109,14765367456),(1111,1876188),(1112,3449175),(1113,3383639),(1115,12148146336),(1116,3547439),(1119,11745468576),(1126,2028466290842674116885172300431366),(1127,14315123807345938333762),(1128,2028466291749516060052333485178886),(1129,1876156),(1139,132503769120943),(1147,3416411),(1150,16174653600),(1169,102816753819802),(1181,129207784038539),(1186,13651108582383788974135),(1189,3481963),(1195,3416427),(1203,108207753244613107694452806),(1206,508957341333971006),(1208,3449191),(1210,134156593750204),(1227,136905573990569),(1237,100063276326966),(1254,213862662848611),(1259,127558852821209),(1260,136901010129049),(1276,132505111208096),(1277,12617908381),(1281,13355924648406880313355),(1282,1085467577835462710),(1284,12618090910408166268950),(1296,819740897712545809),(1303,96768365953177),(1309,27506309415048039130251290),(1313,837768498281513018),(1316,12147990681),(1321,12349472913),(1327,101716369547318),(1329,13651113095330338922551),(1365,127555698098265),(1366,6863008549519725232191),(1367,102266795933759),(1384,1876124),(1386,129207784300717),(1391,12349472911),(1401,132506923630768),(1402,16644243545),(1407,10201538649),(1408,1121521663957368967),(1411,14564303000),(1416,11342651537),(1419,1053925882802675799),(1421,12349464749),(1424,57128607985339099164016703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2073540 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x57c38c88ab14bd 0x1be400d815706d2 0x50c37c8a210286 0x22dc118800a8037) (w 0x5c5888255010a 0x51613480308287 0x1520a3c85d012d 0x95c1d1414b88ce)) (q (w 0x1400187bc829f 0x1c01b811482a7 0x1c8c307871a800f 0xfdc49d81f8806f) (w 0xea424583ad0a1a 0x159c22f803702aa 0x19c4361811701aa 0x224075806f0222))) (q (q (w 0xd74391840b0126 0x1c6c138800f064e 0x127208ac2d101ab 0x4401688b9011e) (w 0x7415489750e56 0x95c1a487310de2 0x45447e808704ca 0x6c193823f039a)) (q (w 0xd0c1b4835d0e36 0x55c393822d001e 0x4dc13887b6811f 0x17bc279411580de) (w 0x3c0ab80050526 0x116c222811482ab 0xc00d80df02aa 0x284047800f0686)))) (q (q (q (w 0x3ec16d408f88ce 0x1bec08f80df0cda 0x3c00d80a10006 0xb4403740fb82b2) (w 0x6c0ab833d06b6 0xb445294159801e 0x3cc0d482dd04be 0x14138866902b2)) (q (w 0x11fc06f87391412 0x56c3a080a10006 0x23c0e4800f0036 0x3c193813082b3) (w 0x284001871b0e46 0x119c0ab81590e22 0x23e047813d011e 0x5520a2c5670289))) (q (q (w 0xac1b483430136 0x2164005402b82ae 0x2fe17980be82b3 0xef4104416582ce) (w 0x139c21e850f071a 0x16842d884e5098e 0x2ca0b6c32b0b3e 0x5ec11c817384d6)) (q (w 0xbe42da85b308ce 0x3c0b6835506a2 0x5b6043800302ae 0xf410e81eb02e5) (w 0x11dc32383d50202 0x5d623386410b52 0xa408085210079 0x5d42db817b0472))))) (q (q (q (q (w 0xd541a8859905f2 0x15f40018157001e 0x3f4210402982da 0x15aa080c5ab06b2) (w 0x4042db83410226 0x122c3638a628203 0x4cc4eb80090162 0x42cd84e7087a)) (q (w 0x5ca004c305001e 0x119c2d6835901fa 0x159c01480090202 0x594043830502da) (w 0x59c0b48157001e 0xc0b18ad1029a 0x5a40ab811a8013 0xa60b38af502c6))) (q (q (w 0x1e6438d840b065d 0x145578739082e 0x400180090052 0x260b38163001e) (w 0xa6059815100c5 0x352059c01b0271 0xd2417588ab08ce 0x180416882fb05f2)) (q (w 0x4097834306d2 0x3560438003001e 0x5c233808f0051 0x4c2014c8bf1156) (w 0x11340ef8a430936 0x5c245803681fb 0x139c099824f014e 0x11c201bc00f0086)))) (q (q (q (w 0xa401b80fd067a 0x2404380d515a2 0x404486c30006 0x11b40984029801e) (w 0xde38887230e36 0x33c2f488bf01f9 0xde5688037002e 0x189412b81350c61)) (q (w 0x234c1658017048e 0x23c02340a78686 0x292413e8af508ce 0xda44fd81cd014e) (w 0x19dc01480370686 0x24007800100f6 0x4f408d40298006 0x3f40d281d11556))) (q (q (w 0xd7c1b4834115a2 0x3c000800306b6 0x2cc06f8114808f 0x1744103803c814f) (w 0x1114053808705fe 0xc004804705a2 0x3c000802901ea 0x119c0478062808f)) (q (w 0xd6c179827d15ea 0xa407a8047067a 0x119c06140298012 0xcf413e825502aa) (w 0x11e0078293116e 0x1ce420b80fb0101 0x290c16580e7027e 0x3d414988bf008e)))))) (q (q (q (q (q (w 0x15c3b688b30cee 0x4557840b0012 0xc0148005001e 0xbcc17c8a42808f) (w 0x22fc0028003008e 0x2400780290526 0xd7c19e868c808f 0x1c6a02bc8bf06b6)) (q (w 0xa4c02b809b008e 0x240018029000a 0x1b0c0444009801e 0x11e20581108053) (w 0x7c27983f1007d 0x19dc01fc0050df6 0xd0c23b40579166 0xdd41b988d3115e))) (q (q (w 0x20412387588103 0x36040800c814f 0x1332061c0811601 0x20405440d58102) (w 0x31e04080c68153 0x6e2005c0810015 0x20403340fb8102 0x3f6040823c80cf)) (q (w 0x682080c0810529 0x20400941118102 0x45604081428027 0x1a097c081029d) (w 0x2040ac40078102 0xf6407184388103 0xfb40748463046a 0x24c338803b08fa)))) (q (q (q (w 0xf140f0810281c7 0x1ec4002836706c6 0x1cc1f387c681d3 0x40c32c81d90472) (w 0xd9c1b183610126 0x1ec40748257000a 0x1afc1f340e98006 0x24c081865903b2)) (q (w 0x40e1b3836306c2 0x95c0118a49014d 0xd941b389448047 0x141c01780f6814f) (w 0xdc4012801300b6 0x4e07487d1006a 0x1cec22f84670239 0x28ec330811f11ee))) (q (q (w 0x49c3eb8443086a 0x3f41b2836306c2 0x4c3d887c90f96 0x4e07487d1006a) (w 0x4a012c029014d 0x187c25840138012 0x199444a885d07c2 0xd8c1b082990053)) (q (w 0xbe00987cf06ce 0xd9c1b183610051 0x27c0b580c68053 0x27e21e84430fae) (w 0xf9c32a897112cd 0xd9c1b1809f00e6 0xd841b28029086a 0x131c12b8af28053))))) (q (q (q (q (w 0xf8432a89710962 0x37c38e802907d2 0xd843e487c7005e 0x4c3e7836706c6) (w 0x1ec2012c0250053 0xa402f80250122 0x51c25b40258026 0x943c18029833a)) (q (w 0x4c3e7836706c2 0x37c2228064804b 0x59c3e486fd0e3a 0x19c0f9824502ae) (w 0x7c1a687b10f06 0x4c3e78025000a 0x1ec40028102804b 0x943e882570006))) (q (q (w 0x143c12b8542805f 0x252c25884f9098e 0x7c044809712e2 0xd9c1b18361005e) (w 0x4c3e780250fa2 0x1e0c1a68028804b 0xd8400987cf004a 0x1a4c04b401386ce)) (q (w 0x143e3836306c2 0xc3d880130fa6 0x4c007879a8027 0x30c02484e88027) (w 0x9617982f91102 0x1f143de82770f81 0x1400f87990e36 0x860c380208053)))) (q (q (q (w 0xbe41af81d10169 0x744327402f82ae 0x46a024c2fd016a 0xd0c21e83f9034a) (w 0x134082808d0ff2 0xbe4007802f025a 0x8da017c049010e 0xcac1e285b10a06)) (q (w 0x2e406d808d0ff2 0xbe4007804d01b2 0xbe024802f010e 0x134583832b0dc9) (w 0xbe4043802f025a 0x26c087402f8092 0x2bcc01987c48093 0x54a019c005010e))) (q (q (w 0x1efc26580c1034e 0xcc0008465155a 0x2abc20b8107067a 0x239c024871b0f32) (w 0x1bec1af83f102c6 0x7c002825714a6 0x37c5048aae8067 0x1ac3cc871b0002)) (q (w 0x19600280870092 0x1a0c04184050061 0x39c0008aad0eda 0x12438d80650066) (w 0xc60028799020e 0x294c45b80e70015 0x2e12b8169010a 0x12403580570061))))))) (q (q (q (q (q (q (w 0x14083800b010e 0x112005c003001e 0x2c13582930646 0x93c556400b801e) (w 0xd6c590835e8063 0x1bea019cb1b001e 0x7c11f8255015e 0x11600580050f82)) (q (w 0x142014c1570051 0xea428783e110ce 0x12600f850d0a12 0x4442da81570295) (w 0x33a02bc33d0afe 0x1f438d806582ce 0x22cc44980570f8a 0x1243cc86b30d76))) (q (q (w 0x8fc12a86fb07e6 0x7c000815306fe 0x143e0800900be 0x3c001826b0016) (w 0x143c2cb87c48093 0x12402280510992 0x8fc12a86fb07e6 0x2c00287c1003e)) (q (w 0x9ac0048153067a 0xa2022c00f0006 0xd641ae809b05e6 0x2c19e8009008a) (w 0x522014c00f0006 0x1c6c03582d901be 0x2ab40a9824f0c9e 0x43e280d10012)))) (q (q (q (w 0x1e6400587c104d6 0xa400780050006 0xc1422281fe808b 0x294c0ab80498e36) (w 0x2ab407d80430c9e 0x400581530042 0xc13580050f32 0x2b540184021801e)) (q (w 0x114004805f0042 0x3c001826b0052 0x9ac12480308043 0x1240a94029801e) (w 0x18fc327815702d2 0x9ac000800b0086 0x3c00280030f32 0x55c1f980b08063))) (q (q (w 0x2c6c45f86fb0136 0xc45568341012a 0x1f041358001003e 0x3c00287990016) (w 0xc0148021007a 0x2c6c04d82fe8063 0x54a01ec00f030e 0xb6406f81490cae)) (q (w 0x2ab4327871b00d6 0xa401887c5007a 0x2c3e0826b0002 0x3c00280030f32) (w 0x9d41ac40298042 0xa419e80210016 0xa6c2b381d28063 0xb6401882550df6))))) (q (q (q (q (w 0x2c3e0826b0e36 0xa4010800f0f32 0xc600280030f8a 0x9ac04d81670065) (w 0x3c4018403d801e 0xc0108029007a 0x119401f40218016 0xa6001800502d2)) (q (w 0x14443df80350d71 0xeec03483c70a1e 0x54c1c0823511a2 0x18415a8335017a) (w 0x105c19b86790216 0x40148465155e 0x58c37d83050e72 0x1f0400f815702d2))) (q (q (w 0x1ee43ab87990016 0x3c01e871b0042 0x16a014c0050006 0xd42e880c90106) (w 0x1d401584168063 0x406f837f035e 0x1f041f7871b0f32 0x14232801f0016)) (q (w 0x16001800f007a 0xc4025869f1559 0x84005800502a6 0x9ac0148033117e) (w 0x21ea002c00f0006 0x20c06b400b85d2 0x8611087ee803f 0x42014c0050125)))) (q (q (q (w 0x1403d4011800a 0x28a018c6770057 0x72c0764033800a 0x3f201ec2ef08f6) (w 0x4c375400b8016 0x10e002806e807f 0x18a018c03100a9 0x140754045800a)) (q (w 0x12e00282ba8093 0x1fa02ac00500e1 0x144b64057800a 0x186002808880bf) (w 0x25a031c0050115 0x1404e4067800a 0x1ae009863c80d3 0x102009c013119d))) (q (q (w 0x1400e4041800a 0x1be00280ac803b 0x82a038c00501b9 0x140164073800a) (w 0x1d60028098805b 0x4aa02cc00500b1 0x1409b407b800a 0xde002803680fb)) (q (w 0x38a03fc0050165 0x140234083800a 0x15c0a28042800b 0x2160078a04808f) (w 0x19a013c33d004d 0x153418b406790ba 0x37c03d80430052 0xecc501404385b2)))))) (q (q (q (q (q (w 0xcc4080832080f7 0x28ba044c1290dae 0xd405b408b84c2 0xf601e844e811b) (w 0x2461b4827d0595 0x5c40368a490695 0x1c311406d8686 0x17c3f040078542)) (q (w 0x5042338007087a 0x99406688230276 0x55c15083570696 0x1e036834302e2) (w 0x1c178816f0695 0x4ea003c34302e2 0x1b400380cb024a 0x9441340078686))) (q (q (w 0x206c004816f008e 0x1ea4168804b032a 0xda4007801101e6 0x37c22a87e100ea) (w 0xa401d876d080a 0x1cac00787a90142 0x145c2dc4007800e 0xfec02e8467117e)) (q (w 0xcfc24785671046 0x209c1a58443009e 0xb4417d82f705e2 0x1cac44986d506d2) (w 0x1c240af80290056 0x1e0508157000e 0x56c38481150e55 0x55c003874702ba)))) (q (q (q (w 0x460b38114800f 0x22c06781070695 0xcc1fd882302ce 0x460088709000e) (w 0x168430882ad0695 0x27641ad821306b6 0x1fc2012c16705f6 0x10f401288270886)) (q (w 0x23c01840118022 0x2bd402680a508ce 0x12e0ab88aa804b 0x123402880d300a5) (w 0x143c015806f0d66 0xd1c34d8b170b6e 0x11ac388806b0a9e 0x1c8c205803108da))) (q (q (w 0x110421f872515fe 0x2bd402680a50e42 0x96012804b0ace 0x13401280c508a5) (w 0x9c4002402595ea 0x1192002c7230e42 0xf438c80050006 0x941a4843d15ea)) (q (w 0x2bd42b3804d0afe 0x12d400c8300800b 0x1c7c01088cd06fe 0x1c4c39281210012) (w 0x1c840248441087e 0x16cc0bd83208033 0x6423280d51246 0xec338897108be))))) (q (q (q (q (w 0x1240148061022e 0x167426389970b42 0x102c21e8af5000a 0xd2200cc7210e46) (w 0x864cb86f309ca 0x1401084670031 0x54200cc43d15ea 0x842338031010e)) (q (w 0x9657a843d000a 0x44c1ae80e100f1 0x265c0ab80ef010e 0x6401280210156) (w 0x1657a8005087a 0x1600284450549 0x37c00789ab0561 0xec00280090ab6))) (q (q (w 0x1e7200cc2a50052 0x6400787e70086 0x1e9a00cc2a5000a 0x863ce87a10082) (w 0xe43a682e30595 0x11401984670bd6 0xb3a012c019000a 0xb643d0846d06d2)) (q (w 0x2142a3403185a2 0xa34148805500fe 0x107403586cf0ada 0x1c402b84c7072a) (w 0xfa436a80bb0062 0x114019802b0782 0x3c0008019000a 0x75456f4025804a)))) (q (q (q (w 0x2bcc19e81130102 0x95c0f6800b025e 0xa400a80468063 0x72c006401585b2) (w 0x131403b808d003e 0x1db401a8379080a 0x1d401d88210306 0x2240b787e70052)) (q (w 0x64002870f0e9a 0x400d80df02ae 0x940ad815f001e 0x37c00c8005002a) (w 0x9400780010036 0x4c4e6807a801b 0x13641bd840711a2 0x1d40c1876d0212))) (q (q (w 0x224c4ab87c5075e 0x2243f386590076 0x1dec3a6802900c6 0x640028805102e) (w 0x400d80df02ae 0x34003815b001e 0x640028015004a 0x4012801b01be)) (q (w 0x243944007801e 0x1c7c39080050082 0x19c159400d8e46 0x122c01a801d0e52) (w 0x2e396800b0062 0x1c840028073001a 0x1c7c003800f0e32 0x2443884013800e)))))))) (q (q (q (q (w 0x2a00ac46708da 0x1c8c006801500be 0x3c38c8721000a 0x1c7c0098157000e) (w 0xb8c00a400b800e 0x1c8c019804508da 0x3e2009c007000a 0xfb409184d9007e)) (q (w 0x101c206808307d6 0xb438d86590076 0x54001802900d2 0x55c38f8723075e) (w 0x1cac00787190026 0x1c4c39087310016 0x1e00280070e4a 0xcc05481c90609))) (q (q (w 0x1404380b9004e 0x1c004802f001e 0x1f42ad87da8017 0x8403080df1162) (w 0x46401c80a88027 0x11400ac467005e 0x400580130033 0x2e0038005001e)) (q (w 0x1a00dc0bf000d 0x24009401d810e 0x4e0078001000a 0x137c07f80e50151) (w 0x4341ad401f805e 0x1e41ae402185e6 0x1341fb40258682 0x1c017801b0152)))) (q (q (q (w 0x55c00e80250026 0xbc00d80a90016 0x34005c013000e 0x1c0028018801b) (w 0x3400a4013801a 0x17c3964015800e 0x55c0068005003e 0x2c00380130e3e)) (q (w 0x841a44019802a 0xac41f4840513f2 0x1cb433b803b00ba 0x6402f802b0052) (w 0x4c0ab871f002a 0x3c0038005005e 0x16006800b0e42 0x59c01b400780ca))) (q (q (w 0x3c000800501ea 0x16c02c80108017 0xc141c684e903be 0x58401181150bd2) (w 0x1c004800b048e 0x1400b800f0002 0x22fc05440018006 0x5c2f48001000e)) (w 0x502ce 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h48 h55 h59 h61 h79 h95 h96 h97 h111 h112 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2073540 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4129 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R (R Z2058 u103 103) u112 112),Z3524⟩,⟨(R u79 Z328 79),Z1277,(R u48 (R Z2456 u47 47) 48),Z3763⟩,⟨Z590,Z1447,Z2732,(R Z3907 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1764,(R u126 Z3010 126),Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1130,(R u98 Z2145 98),Z3582⟩,⟨Z403,(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),(R u126 Z2788 126),(R Z3929 u107 107)⟩,⟨Z938,(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1185,(R u48 Z2228 48),Z3642⟩,⟨(R u65 Z450 65),Z1370,(R Z2644 u123 123),Z3835⟩,⟨Z723,(R u126 (R u96 Z1541 96) 126),(R (R Z2906 u119 119) u128 128),(R Z3951 u109 109)⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R u63 Z3269 63),Z4061⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1226 96),(R (R Z2299 u47 47) u61 61),Z3718⟩,⟨Z528,(R Z1420 u32 32),Z2679,Z3875⟩,⟨(R u79 Z804 79),(R u34 (R u1 Z1663 1) 34),(R Z2962 u123 123),(R Z3996 u107 107)⟩,⟨Z1038,(R (R Z1979 u47 47) u55 55),Z3390,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z2070,Z3540⟩,⟨(R u79 Z343 79),Z1285,(R u48 (R Z2460 u47 47) 48),Z3773⟩,⟨Z599,Z1464,(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨(R u82 Z907 82),Z1770,Z3086,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u55 55),(R u98 Z2157 98),Z3594⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),Z3810⟩,⟨(R u79 Z647 79),Z1508,(R u126 Z2799 126),Z3934⟩,⟨Z951,Z1852,(R u126 Z3220 126),Z4045⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1210 96),(R u48 Z2235 48),Z3654⟩,⟨Z472,(R (R Z1389 u95 95) u123 123),Z2652,Z3841⟩,⟨(R u79 Z755 79),(R u63 Z1566 63),Z2912,Z3957⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z3318,(R Z4081 u107 107)⟩⟩,⟨⟨Z262,Z1235,(R u48 Z2330 48),Z3724⟩,⟨(R u79 Z539 79),(R u96 Z1426 96),Z2690,Z3883⟩,⟨(R u96 (R u79 Z811 79) 96),(R u34 (R Z1729 u2 2) 34),Z2968,Z4004⟩,⟨Z1052,Z2011,Z3427,(R (R Z4114 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R u82 Z1109 82),Z2083,Z3547⟩,⟨Z377,(R u18 Z1297 18),Z2512,Z3787⟩,⟨Z614,(R Z1473 u61 61),Z2756,Z3918⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),(R Z3093 u59 59),Z4029⟩⟩,⟨⟨Z158,Z1161,Z2172,Z3613⟩,⟨(R u1 Z424 1),Z1341,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z692,(R u96 Z1529 96),Z2872,Z3938⟩,⟨Z962,Z1867,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4051⟩⟩,⟨⟨(R u1 Z212 1),Z1214,(R u48 Z2242 48),Z3680⟩,⟨(R Z507 u66 66),Z1394,Z2656,Z3849⟩,⟨(R u111 (R u79 Z765 79) 111),(R u96 Z1644 96),(R (R Z2934 u59 59) u61 61),Z3982⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3327,Z4093⟩⟩,⟨⟨(R Z296 u66 66),Z1248,(R u48 Z2344 48),Z3739⟩,⟨(R u79 Z555 79),(R u96 Z1432 96),Z2697,Z3895⟩,⟨(R u96 Z820 96),(R u98 Z1739 98),(R u126 Z2992 126),Z4008⟩,⟨Z1063,(R u48 Z2020 48),Z3458,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),(R u34 Z2125 34),Z3575⟩,⟨Z393,(R u18 Z1306 18),(R Z2538 u97 97),Z3794⟩,⟨Z624,Z1490,(R u126 Z2781 126),Z3923⟩,⟨Z926,Z1824,Z3112,Z4034⟩⟩,⟨⟨Z175,(R (R Z1179 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3635⟩,⟨(R u65 Z443 65),(R Z1364 u59 59),Z2624,Z3830⟩,⟨Z712,(R u126 Z1536 126),(R Z2884 u55 55),Z3945⟩,⟨Z967,(R (R (R Z1900 u97 97) u103 103) u109 109),(R u126 (R Z3228 u125 125) 126),Z4057⟩⟩,⟨⟨(R u65 Z232 65),Z1218,Z2281,Z3686⟩,⟨Z516,Z1404,Z2670,Z3861⟩,⟨Z788,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2947,Z3986⟩,⟨Z1023,Z1959,Z3337,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨Z307,Z1267,(R u48 Z2446 48),Z3759⟩,⟨Z574,(R u96 Z1438 96),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R u126 Z2998 126),Z4012⟩,⟨Z1070,(R u48 Z2029 48),Z3493,(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),Z3536⟩,⟨(R u79 Z331 79),Z1280,(R u48 (R Z2457 u47 47) 48),Z3764⟩,⟨Z591,Z1450,Z2733,(R Z3908 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z3015,Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1146,(R u98 Z2148 98),Z3585⟩,⟨Z404,(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),Z2789,(R Z3930 u109 109)⟩,⟨Z948,(R u98 Z1837 98),(R Z3121 u123 123),Z4042⟩⟩,⟨⟨(R Z193 u66 66),Z1192,(R u48 Z2229 48),Z3644⟩,⟨(R u65 Z452 65),Z1375,(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨(R u79 Z751 79),(R u126 (R u96 Z1542 96) 126),(R (R Z2907 u119 119) u128 128),Z3954⟩,⟨(R u18 Z986 18),(R u34 Z1922 34),(R u63 (R u48 Z3270 48) 63),Z4062⟩⟩,⟨⟨Z244,Z1227,(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨Z532,(R u96 Z1421 96),Z2680,Z3880⟩,⟨(R u96 (R u79 Z806 79) 96),(R u34 (R u1 Z1666 1) 34),(R Z2963 u125 125),(R Z3997 u109 109)⟩,⟨Z1043,(R (R Z1982 u47 47) u55 55),Z3397,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4143,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1095 18),Z2076,Z3542⟩,⟨Z356,Z1286,Z2488,Z3774⟩,⟨Z608,(R Z1469 u61 61),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u82 Z909 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3089,Z4026⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,(R Z1155 u55 55),(R u98 Z2158 98),Z3595⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨(R u79 Z656 79),(R (R Z1526 u32 32) u62 62),Z2802,Z3935⟩,⟨Z952,Z1854,(R u126 Z3221 126),Z4046⟩⟩,⟨⟨(R u1 Z206 1),Z1211,(R u48 Z2236 48),Z3658⟩,⟨Z486,(R (R Z1390 u95 95) u123 123),Z2653,Z3842⟩,⟨(R u111 (R u79 Z757 79) 111),(R u63 Z1568 63),Z2920,Z3958⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3319,(R Z4083 u109 109)⟩⟩,⟨⟨Z275,Z1236,(R u48 Z2331 48),Z3733⟩,⟨(R u79 Z543 79),(R u96 Z1427 96),Z2691,Z3884⟩,⟨Z814,(R u98 Z1735 98),Z2969,Z4005⟩,⟨Z1053,(R u48 Z2013 48),Z3428,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4147,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1113 82),Z2086,Z3569⟩,⟨Z378,(R u18 Z1299 18),Z2513,Z3789⟩,⟨Z616,Z1478,Z2757,Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1803 34),(R Z3094 u59 59),Z4030⟩⟩,⟨⟨Z159,Z1167,Z2185,Z3620⟩,⟨(R u65 Z434 65),Z1343,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z693,(R u126 (R u96 Z1530 96) 126),(R Z2880 u55 55),Z3942⟩,⟨Z963,Z1868,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),Z1215,Z2265,Z3682⟩,⟨(R Z510 u66 66),Z1397,Z2657,Z3854⟩,⟨(R u111 (R u79 Z768 79) 111),(R u96 Z1646 96),(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z3328,Z4095⟩⟩,⟨⟨Z300,Z1262,(R u126 Z2374 126),Z3741⟩,⟨(R Z562 u107 107),(R u96 Z1433 96),Z2699,Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2994,Z4009⟩,⟨Z1064,Z2021,Z3488,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3577⟩,⟨Z398,Z1311,(R Z2539 u97 97),Z3799⟩,⟨Z626,(R Z1494 u95 95),Z2782,Z3924⟩,⟨Z934,(R u98 Z1826 98),Z3117,Z4036⟩⟩,⟨⟨Z184,(R (R Z1180 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3637⟩,⟨(R u65 Z446 65),(R Z1366 u59 59),(R (R Z2641 u119 119) u123 123),Z3831⟩,⟨Z718,(R u96 Z1538 96),Z2897,Z3947⟩,⟨Z970,Z1905,(R (R u126 Z3229 126) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1222 96),Z2283,Z3704⟩,⟨Z520,Z1410,Z2671,Z3863⟩,⟨(R u48 Z790 48),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨Z1025,Z1962,Z3339,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z310,Z1268,(R u48 Z2448 48),Z3760⟩,⟨Z584,(R u96 Z1439 96),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z3001,Z4013⟩,⟨Z1072,(R u48 Z2031 48),Z3495,(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2064,Z3538⟩,⟨(R u79 Z334 79),Z1282,(R u48 (R Z2458 u47 47) 48),Z3765⟩,⟨Z594,Z1452,Z2745,Z3911⟩,⟨(R u82 Z903 82),Z1766,Z3071,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1151 u55 55),(R u98 Z2151 98),Z3591⟩,⟨Z406,(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨(R u79 Z645 79),Z1500,(R u126 Z2793 126),Z3932⟩,⟨Z949,(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4043⟩⟩,⟨⟨Z194,(R Z1203 u32 32),(R u48 Z2230 48),Z3651⟩,⟨Z460,Z1381,(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨(R u79 Z752 79),(R u126 Z1545 126),(R (R Z2909 u119 119) u128 128),Z3955⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),(R u63 (R u48 Z3272 48) 63),Z4063⟩⟩,⟨⟨Z249,(R u96 Z1228 96),(R (R Z2302 u47 47) u61 61),Z3721⟩,⟨(R Z533 u15 15),Z1424,Z2681,Z3881⟩,⟨(R u79 Z808 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),(R Z3998 u109 109)⟩,⟨Z1044,(R (R Z1983 u47 47) u55 55),Z3399,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2077,Z3543⟩,⟨Z358,Z1288,Z2499,Z3784⟩,⟨Z612,(R Z1470 u61 61),(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨(R u82 Z910 82),Z1799,Z3091,Z4027⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,Z1156,(R u98 Z2160 98),Z3596⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨(R u79 Z658 79),(R u96 Z1527 96),Z2859,Z3936⟩,⟨Z960,Z1856,(R u126 Z3222 126),Z4047⟩⟩,⟨⟨(R u1 Z207 1),Z1212,(R u48 Z2240 48),Z3670⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),Z2654,Z3847⟩,⟨(R u111 (R u79 Z759 79) 111),(R u63 Z1571 63),Z2922,Z3959⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3323,Z4088⟩⟩,⟨⟨Z287,Z1242,(R u48 Z2333 48),Z3735⟩,⟨(R u79 Z544 79),Z1428,Z2693,Z3885⟩,⟨(R u96 Z815 96),(R u98 Z1736 98),(R Z2990 u62 62),Z4006⟩,⟨Z1057,(R u48 Z2016 48),Z3432,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3572⟩,⟨Z379,(R u18 Z1302 18),Z2525,Z3791⟩,⟨Z617,Z1479,(R Z2778 u62 62),Z3921⟩,⟨Z917,(R u34 Z1811 34),(R Z3096 u59 59),Z4031⟩⟩,⟨⟨(R Z165 u2 2),(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨(R u65 Z437 65),Z1358,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z694,(R u126 Z1533 126),(R Z2881 u55 55),Z3943⟩,⟨Z964,Z1875,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1216 96),Z2269,Z3683⟩,⟨Z512,Z1398,Z2664,Z3858⟩,⟨(R (R u79 Z771 79) u95 95),(R u96 Z1649 96),(R (R Z2938 u59 59) u61 61),Z3984⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),Z3333,Z4097⟩⟩,⟨⟨Z303,Z1264,(R u126 Z2375 126),Z3756⟩,⟨Z565,Z1436,Z2700,Z3899⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2995,Z4010⟩,⟨Z1065,(R u48 Z2025 48),Z3489,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1126,(R u34 Z2134 34),Z3578⟩,⟨Z400,(R u82 Z1316 82),Z2541,Z3800⟩,⟨Z627,(R (R Z1495 u95 95) u125 125),Z2783,Z3926⟩,⟨Z935,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1181 u95 95) u119 119),Z2223,Z3639⟩,⟨(R u65 Z447 65),(R Z1367 u59 59),(R (R Z2642 u119 119) u123 123),Z3832⟩,⟨Z720,(R u126 (R u96 Z1539 96) 126),Z2898,(R Z3949 u103 103)⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R u63 Z3236 63),Z4059⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1223 96),Z2294,Z3710⟩,⟨Z521,Z1414,Z2673,Z3866⟩,⟨(R u48 Z792 48),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨Z1032,Z1965,Z3341,(R Z4107 u103 103)⟩⟩,⟨⟨Z316,Z1273,(R u48 Z2450 48),Z3761⟩,⟨Z587,Z1440,(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R u126 Z3003 126),Z4014⟩,⟨Z1074,Z2053,Z3496,(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2065,Z3539⟩,⟨(R u79 Z340 79),Z1283,(R u48 (R Z2459 u47 47) 48),Z3771⟩,⟨Z598,Z1453,(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R u82 Z906 82),Z1768,Z3084,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1153 u55 55),(R u98 Z2154 98),Z3593⟩,⟨(R u1 Z415 1),(R u82 Z1328 82),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨(R u79 Z646 79),Z1506,(R u126 Z2794 126),Z3933⟩,⟨Z950,(R u98 Z1841 98),(R Z3123 u128 128),Z4044⟩⟩,⟨⟨(R u1 Z201 1),(R Z1208 u32 32),Z2233,Z3652⟩,⟨Z471,(R Z1388 u95 95),Z2647,Z3840⟩,⟨(R u111 (R u79 Z754 79) 111),(R u126 Z1546 126),(R (R Z2910 u119 119) u128 128),Z3956⟩,⟨(R u82 Z998 82),Z1929,Z3317,(R Z4079 u103 103)⟩⟩,⟨⟨Z261,Z1231,Z2329,Z3722⟩,⟨(R Z534 u15 15),(R u96 Z1425 96),Z2682,Z3882⟩,⟨(R u96 (R u79 Z809 79) 96),(R u34 (R u1 Z1669 1) 34),Z2965,Z4003⟩,⟨Z1051,(R (R Z1984 u47 47) u55 55),Z3422,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),Z2080,Z3546⟩,⟨Z362,(R u18 Z1290 18),Z2511,Z3786⟩,⟨Z613,(R Z1471 u61 61),Z2753,Z3916⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),(R Z3092 u59 59),Z4028⟩⟩,⟨⟨Z146,Z1158,(R u98 Z2161 98),Z3602⟩,⟨(R u1 Z423 1),Z1337,Z2594,Z3817⟩,⟨Z671,(R u96 Z1528 96),Z2870,Z3937⟩,⟨Z961,Z1866,(R u126 Z3223 126),Z4048⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1213 96),(R u48 Z2241 48),Z3672⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),Z2655,Z3848⟩,⟨(R u111 (R u79 Z763 79) 111),(R u96 Z1643 96),(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3325,Z4091⟩⟩,⟨⟨(R Z295 u66 66),Z1247,(R u48 Z2342 48),Z3738⟩,⟨(R u79 Z550 79),Z1429,Z2696,Z3886⟩,⟨(R u96 Z817 96),(R u98 Z1737 98),(R Z2991 u62 62),Z4007⟩,⟨Z1058,(R u48 Z2019 48),Z3439,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4149,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2117,Z3574⟩,⟨Z381,(R u18 Z1303 18),(R Z2537 u97 97),Z3792⟩,⟨Z618,Z1481,(R Z2779 u62 62),Z3922⟩,⟨Z922,(R u34 Z1815 34),Z3111,Z4032⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨(R u65 Z440 65),(R Z1363 u59 59),(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z704,(R u126 Z1535 126),(R Z2883 u55 55),Z3944⟩,⟨Z966,Z1888,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1217 96),(R (R Z2271 u107 107) u112 112),Z3684⟩,⟨Z515,Z1403,Z2665,Z3860⟩,⟨Z777,(R u96 (R Z1653 u95 95) 96),Z2946,Z3985⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z3335,Z4099⟩⟩,⟨⟨Z304,Z1265,(R (R Z2377 u109 109) u112 112),Z3758⟩,⟨Z571,(R u96 Z1437 96),Z2706,Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2997 126),Z4011⟩,⟨Z1069,(R u48 Z2028 48),Z3491,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2140,Z3579⟩,⟨Z401,(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R u126 Z2787 126),(R Z3928 u103 103)⟩,⟨Z937,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R Z4039 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1182,(R u48 Z2224 48),Z3641⟩,⟨(R u65 Z449 65),Z1369,(R Z2643 u119 119),Z3833⟩,⟨Z722,(R u96 Z1540 96),Z2901,(R Z3950 u107 107)⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4060⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1225 96),(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨Z522,(R Z1415 u32 32),Z2678,Z3868⟩,⟨(R u48 Z795 48),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2961 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z1037,Z1971,Z3359,(R Z4108 u103 103)⟩⟩,⟨⟨(R Z322 u15 15),Z1274,(R u48 Z2452 48),Z3762⟩,⟨Z588,Z1444,(R (R Z2726 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1763,(R u126 Z3004 126),Z4017⟩,⟨Z1076,Z2056,Z3500,(R Z4128 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
