import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2397854 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13825253454) (lf 155655) (lf 155655)) (lf 1466531) (lf 7315497035) (lf 876603)) (node (lf 25840603766799) (lf 1062946280693907596) (lf 6241820693) (lf 3473729)) (node (lf 47830836387863) (lf 12416622741) (lf 1827031) (lf 86871082516496)) (node (lf 1286173) (lf 1441187618913386528) (lf 16175177933) (lf 12885426211))) (node (node (node (lf 2617434119) (lf 868448) (lf 2617434119) (lf 2617434119)) (lf 56628540203047) (lf 1504246261309063182) (lf 3326211)) (node (lf 113810124955787) (lf 35737416622097) (lf 122610110881943) (lf 3490127)) (node (lf 118207768879239) (lf 1515577) (lf 958565) (lf 86871619387416)) (node (lf 88521357615255) (lf 1745097) (lf 1657386792259289136) (lf 16644333688))) (node (node (node (lf 110511187435657) (lf 16241279082) (lf 110511187435657) (lf 110511187435657)) (lf 3288670247) (lf 53331750412305) (lf 3440927)) (node (lf 7674638247921714299016) (lf 132503030849681) (lf 136903762043093) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 131407143526567) (lf 86871887822876)) (node (lf 35736342749201) (lf 127007486173319) (lf 134706483585203) (lf 131953610063926))) (node (node (lf 13624500363) (lf 32438747488267) (lf 1080978823360086160) (lf 3506479)) (node (lf 12013723795) (lf 92487031319405306755432466) (lf 122060556353738) (lf 3539313)) (node (lf 7969822190145161560200) (lf 4094124083) (lf 132506789404841) (lf 100066161770526)) (node (lf 106113677910169) (lf 15638012103) (lf 9150688575524852891828) (lf 113262583201856)))) (node (node (node (node (lf 1335431) (lf 131955220676686) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 14027432139) (lf 1999068)) (node (lf 25840603750407) (lf 1360113478899417102) (lf 16443416787) (lf 3178821)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 14967038111) (lf 100065222246416)) (node (lf 121506572181645) (lf 12953518256) (lf 1080994217999302828) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 131405532717199) (lf 3514795)) (node (lf 113811198697607) (lf 62126769446957) (lf 8191327264458147414166) (lf 3342675)) (node (lf 118209782145171) (lf 35737953558553) (lf 2007269) (lf 10201022488)) (node (lf 999887088878043286) (lf 125358554317000) (lf 1085498367919587536) (lf 11677810734))) (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 3825541129) (lf 62128917192777) (lf 3178789)) (node (lf 1812111379) (lf 106114751733905) (lf 136903762026649) (lf 3359079)) (node (lf 101715094462613) (lf 136901614297257) (lf 1071984270166999206) (lf 105563585773596)) (node (lf 53328528777241) (lf 1035945575462789254) (lf 134156727763122) (lf 548922))) (node (node (lf 95118293049483) (lf 94569476931722) (lf 14430150867) (lf 3326259)) (node (lf 14161436819) (lf 1089970077883973778) (lf 120960373571738) (lf 3252619)) (node (lf 32437673631771) (lf 3959840795) (lf 132506789159081) (lf 117658348077086)) (node (lf 106113677893777) (lf 14027399305) (lf 1693419988130267192) (lf 15369502784)))) (node (node (node (node (lf 89070240874630) (lf 15369683030) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 14832771277) (lf 1949918)) (node (lf 113809185431691) (lf 792729753094504590) (lf 16443482325) (lf 3293509)) (node (lf 47832446984199) (lf 101717107957927) (lf 1585320401323098144) (lf 9664462864)) (node (lf 990879889489084556) (lf 581699) (lf 16040911055) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 16241279077) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 8781587041621250719886) (lf 3457297)) (node (lf 44533509398537) (lf 106114751783085) (lf 1777753) (lf 3490135)) (node (lf 118209782145159) (lf 35737953542169) (lf 1612345848116297766) (lf 117657945423896)) (node (lf 1318945) (lf 47834057990151) (lf 1085497268139327664) (lf 12214362166))) (node (node (lf 9597722763) (lf 11342766217) (lf 114912858316945) (lf 3309861)) (node (lf 3422773267) (lf 7084346957107568115856) (lf 1117012018962530456) (lf 3211625)) (node (lf 101715094446217) (lf 136901614280857) (lf 1071983720075411622) (lf 15369207836)) (node (lf 35736342700049) (lf 7047028807) (lf 13724904574675183108148) (lf 827450))) (node (node (lf 112711552966797) (lf 4094042157) (lf 14430134419) (lf 3506487)) (node (lf 99516339658901) (lf 7852171315) (lf 53332555702301) (lf 3506553)) (node (lf 87421711769747) (lf 35738222026797) (lf 9150634525732254580904) (lf 10604068894)) (node (lf 864779649745649808) (lf 8560262142083443769480) (lf 136905641238713) (lf 133053792796736)))) (node (node (node (node (lf 4764803079) (lf 133055269191766) (lf 4764803079) (lf 4764803079)) (lf 1876149) (lf 14832738445) (lf 3227907)) (node (lf 96217938927759) (lf 1071952929991475342) (lf 1540279456911474758) (lf 3195211)) (node (lf 87421443301511) (lf 101167352135830) (lf 106994141370980030466244642) (lf 131951059927056)) (node (lf 17044242358287) (lf 696393) (lf 1974385) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 1712209) (lf 3522841)) (node (lf 114910844559501) (lf 97318524493969) (lf 53332287348761) (lf 3318163)) (node (lf 7896026202252887867526) (lf 94300641405253634983526424) (lf 128108608643239) (lf 126454038577176)) (node (lf 53328528793629) (lf 127008023060679) (lf 7852679219) (lf 12214640694))) (node (node (lf 11476787339) (lf 15637815465) (lf 132505178579089) (lf 3309863)) (node (lf 10403094675) (lf 8855301943827497287824) (lf 14832787659) (lf 3375473)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 66528037642281) (lf 133051376877596)) (node (lf 88521357631641) (lf 5973286921) (lf 16443662517) (lf 16107044922))) (node (node (lf 918828892453732493) (lf 15906218155) (lf 6241820755) (lf 3277117)) (node (lf 1237015) (lf 7852171285) (lf 14832738461) (lf 3416479)) (node (lf 10537361547) (lf 11658617006051033448476) (lf 7181459531) (lf 12214255651)) (node (lf 417827) (lf 13893214411) (lf 1121530463204868280) (lf 868419))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369617486) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 6241787981) (lf 16443613405)) (node (lf 43432789811215) (lf 1433647) (lf 7852433429) (lf 3506497)) (node (lf 47832447000599) (lf 16443187381) (lf 1827023) (lf 9663963152)) (node (lf 33537051025429) (lf 1441187618644951072) (lf 16175177901) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 16107044960) (lf 11208302727) (lf 11208302727)) (lf 88858040197222780681601030) (lf 1504246261309030414) (lf 3350935)) (node (lf 113811198697611) (lf 62126769446959) (lf 119311441649815) (lf 3539279)) (node (lf 118209782161559) (lf 35737953558581) (lf 1876195) (lf 10200834072)) (node (lf 88521357582479) (lf 1876169) (lf 132507192107217) (lf 11677417518))) (node (node (node (lf 110512261177481) (lf 16643981418) (lf 110512261177481) (lf 110512261177481)) (lf 3825541159) (lf 62127843434513) (lf 3473695)) (node (lf 7674638256168252850312) (lf 106114751766673) (lf 119311441764505) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 127008828350631) (lf 10940022812)) (node (lf 53328528793617) (lf 127008023044231) (lf 133605898215603) (lf 133053121708086))) (node (node (lf 7453250302387237781643) (lf 58827831894059) (lf 1728595) (lf 3522863)) (node (lf 14161207443) (lf 133602945179827) (lf 999920077649821850) (lf 3277173)) (node (lf 1269787) (lf 4094124075) (lf 136904835915977) (lf 10603675678)) (node (lf 106113677910161) (lf 13490512009) (lf 2039929) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 133054732320846) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 14832738507) (lf 1933532)) (node (lf 43433863667727) (lf 1360113478899384334) (lf 14832836821) (lf 3195205)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 14966972575) (lf 9664151568)) (node (lf 720662262378037388) (lf 12953518240) (lf 16175194343) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 868453) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 131405532684431) (lf 3547567)) (node (lf 113811198828687) (lf 35737416572945) (lf 999917878962176150) (lf 3359063)) (node (lf 100615985488007) (lf 66524816023607) (lf 1892455) (lf 105563317338136)) (node (lf 999887088878043278) (lf 1630279) (lf 1085498367919587504) (lf 131953073193006))) (node (node (lf 2885804043) (lf 7046897705) (lf 53331750363153) (lf 3195173)) (node (lf 3422724115) (lf 132504104607913) (lf 136903761928345) (lf 3424615)) (node (lf 119307280507029) (lf 136901614297241) (lf 8781695141208057757862) (lf 113260167282716)) (node (lf 35736342732817) (lf 1035945575865442438) (lf 133605831098546) (lf 13825065018))) (node (node (lf 112710479093899) (lf 95668988559498) (lf 133605092925651) (lf 3359031)) (node (lf 29139004497941) (lf 1482805) (lf 122059885199514) (lf 3375481)) (node (lf 32437673615379) (lf 3959775259) (lf 136904835670185) (lf 10603986974)) (node (lf 106113677861009) (lf 15638143177) (lf 1693419988130136120) (lf 126456722931776)))) (node (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 15906513101) (lf 3162371)) (node (lf 87420906365063) (lf 1071953480082866342) (lf 14832803989) (lf 3342661)) (node (lf 87421443301523) (lf 101717107957911) (lf 1585320401323032608) (lf 15369109520)) (node (lf 990878240020267148) (lf 614467) (lf 16040911023) (lf 868387))) (node (node (node (lf 7305658333200028598407) (lf 16242221170) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 8781650092566125297806) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 97318524526737) (lf 53332287348821) (lf 3539287)) (node (lf 6715326495144419672198) (lf 66524816023605) (lf 1612345848116068390) (lf 10201333784)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 1990771) (lf 113261912113206))) (node (node (lf 10403029131) (lf 15637749927) (lf 132505178595529) (lf 3326245)) (node (lf 5570256915) (lf 8855301943827497320616) (lf 1117012018962432152) (lf 3309929)) (node (lf 119309428007061) (lf 106115288604825) (lf 1908841) (lf 126454307012636)) (node (lf 53328528744465) (lf 4899528713) (lf 16712114419) (lf 1876026))) (node (node (lf 918820095555379338) (lf 4094009357) (lf 133605092909203) (lf 3522871)) (node (lf 117108525703317) (lf 4094107701) (lf 1567303803253391388) (lf 3539321)) (node (lf 87421711769739) (lf 35738222026781) (lf 9150666052578913616040) (lf 131951999451166)) (node (lf 864779649611399312) (lf 1663051) (lf 136905574121688) (lf 136352327729216)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 1026919682631073954) (lf 15906480269) (lf 3260675)) (node (lf 113810124972175) (lf 1450033) (lf 1540279456911474710) (lf 3342667)) (node (lf 100615985504407) (lf 828762948696850582) (lf 126459139874978) (lf 133050571571216)) (node (lf 1288047087694594070) (lf 696397) (lf 1657386792527921232) (lf 16241279011))) (node (node (node (lf 92919001325703) (lf 133056342933606) (lf 92919001325703) (lf 92919001325703)) (lf 6715398561535624495238) (lf 53331750412365) (lf 3244315)) (node (lf 114910844690577) (lf 132503030849705) (lf 66526426882073) (lf 3375457)) (node (lf 7896026205551489900678) (lf 106115288719541) (lf 131407277777095) (lf 10201415704)) (node (lf 18144022437905) (lf 118210990497927) (lf 7718199347) (lf 15369420854))) (node (node (lf 13624270987) (lf 15637881001) (lf 132505178546321) (lf 3326247)) (node (lf 12013707411) (lf 8855301943827363070096) (lf 14832787611) (lf 3457393)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 108807456308923179341512744) (lf 136349911810076)) (node (lf 88521357631633) (lf 7047028745) (lf 16712114389) (lf 16241279034))) (node (node (lf 1171471) (lf 11879686285) (lf 7852433491) (lf 3350935)) (node (lf 17044108140563) (lf 12416622771) (lf 1810589) (lf 3383707)) (node (lf 10671579283) (lf 1581121) (lf 7181262891) (lf 12215148598)) (node (lf 811043) (lf 13758980235) (lf 136904768684216) (lf 16241279043))))) (node (node (node (node (node (lf 1138823) (lf 126457662455886) (lf 1138823) (lf 1138823)) (lf 434211) (lf 7315529805) (lf 16376496348)) (node (lf 43433863553039) (lf 26941189316623) (lf 14564368595) (lf 3522881)) (node (lf 30238650327059) (lf 1499191) (lf 1826975) (lf 10939924496)) (node (lf 51131384569883) (lf 106115288670369) (lf 132507057627309) (lf 13825064995))) (node (node (node (lf 13355786375) (lf 16241279072) (lf 13355786375) (lf 13355786375)) (lf 88859811084653856798556166) (lf 1504245711217672206) (lf 3449251)) (node (lf 96217938911367) (lf 62125695688721) (lf 118211661586583) (lf 3162451)) (node (lf 100615985488019) (lf 66524279136309) (lf 1908965) (lf 10939990040)) (node (lf 122606352326799) (lf 1745101) (lf 132507057856689) (lf 105564793733166))) (node (node (node (lf 756688309946753158) (lf 133057014022256) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288670217) (lf 62128917192781) (lf 3490079)) (node (lf 7674638256168252833928) (lf 132504104607917) (lf 136903762043081) (lf 3539297)) (node (lf 84628054252200188107194376) (lf 136902151184567) (lf 131407143297191) (lf 100066027552796)) (node (lf 53330676293663) (lf 963883583378350214) (lf 134156727894226) (lf 136351656640566))) (node (node (lf 86321394720907) (lf 96218878664843) (lf 47834460741651) (lf 3277107)) (node (lf 12013756563) (lf 133602945163411) (lf 122060556353690) (lf 3309941)) (node (lf 17044376608787) (lf 4094124059) (lf 136904835915945) (lf 105563719991326)) (node (lf 88521223381137) (lf 14564335817) (lf 66527500640313) (lf 12885688384)))) (node (node (node (node (lf 1335435) (lf 136353267253326) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 15906480331) (lf 16376496348)) (node (lf 87420906365067) (lf 1360112928808026126) (lf 16443449557) (lf 3227973)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 53332555800657) (lf 105562780467216)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 16175194319) (lf 1335392))) (node (node (node (lf 11208417415) (lf 1876074) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 8781650092566125297862) (lf 3383707)) (node (lf 7600770206283894702214) (lf 62126769446953) (lf 999917878962077846) (lf 3424599)) (node (lf 118208171532423) (lf 66524279136297) (lf 57731273252903) (lf 10201096216)) (node (lf 999887088878010510) (lf 47834058006599) (lf 1085498367919390896) (lf 12214288438))) (node (node (lf 5033287691) (lf 11879653543) (lf 62128917192721) (lf 3227941)) (node (lf 1812127763) (lf 132503030800529) (lf 1117012018962530504) (lf 3457383)) (node (lf 119307817394327) (lf 106115288703129) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 53328528777233) (lf 1646665) (lf 2007157) (lf 14362001466))) (node (node (lf 95118293082253) (lf 1417261) (lf 16309199059) (lf 3424567)) (node (lf 46731190542357) (lf 3825639475) (lf 1810525) (lf 3424633)) (node (lf 32437673615371) (lf 11584825526706189451290) (lf 9150666052579048063144) (lf 15369224222)) (node (lf 725166411895472272) (lf 14564270217) (lf 1693419987324829752) (lf 12885770304)))) (node (node (node (node (lf 1006706695) (lf 14362165334) (lf 1006706695) (lf 1006706695)) (lf 1482925) (lf 14027432077) (lf 3187075)) (node (lf 96216999387271) (lf 1071953480082866318) (lf 1761367) (lf 3162439)) (node (lf 100615582834835) (lf 100617327796375) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 990879889489035404) (lf 680003) (lf 16040714415) (lf 1335402))) (node (node (node (lf 1122313) (lf 16644874360) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 8781650092566125265038) (lf 3424537)) (node (lf 82209907429036952849072136) (lf 132503030849709) (lf 53332287348809) (lf 3244381)) (node (lf 7895918115861830975622) (lf 66524816023593) (lf 1612345298024710182) (lf 10201374744)) (node (lf 18144022470673) (lf 127007486189767) (lf 7852679267) (lf 117659958689846))) (node (node (lf 13624254603) (lf 12416589993) (lf 114912858284177) (lf 3162407)) (node (lf 5570453523) (lf 8855234388183685070992) (lf 1117012018828214424) (lf 3244397)) (node (lf 119309428072601) (lf 136902151184553) (lf 66528037642343) (lf 10469851164)) (node (lf 53330676293657) (lf 7047094345) (lf 136905641320661) (lf 15435874362))) (node (node (lf 918828891648401546) (lf 7315365933) (lf 16309182611) (lf 3211577)) (node (lf 954862087250813074) (lf 7852204085) (lf 1810645) (lf 3187075)) (node (lf 10671595675) (lf 35738221977629) (lf 7315742819) (lf 133051511095326)) (node (lf 319523) (lf 58829174300683) (lf 136905574121656) (lf 13825065027)))) (node (node (node (node (lf 2617368583) (lf 1876064) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 1695823) (lf 3285391)) (node (lf 113811198713999) (lf 35737416622125) (lf 1540279456911376406) (lf 3359055)) (node (lf 118208171548823) (lf 101167352037526) (lf 827491) (lf 136349106503696)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 16241680498))) (node (node (node (lf 110511187370119) (lf 136354877866086) (lf 110511187370119) (lf 110511187370119)) (lf 8486285992611741450374) (lf 53331750412361) (lf 3359007)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 66526963769417) (lf 3440993)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 131407277777063) (lf 131951596797976)) (node (lf 35736342749209) (lf 127008023109831) (lf 134706483716307) (lf 126456051843126))) (node (node (lf 11476885643) (lf 15637749897) (lf 941365585509941392) (lf 3359023)) (node (lf 14161191059) (lf 1466419) (lf 14967005339) (lf 3482023)) (node (lf 7969822186296669536392) (lf 9150418326558640242840) (lf 136905372803303) (lf 10603487262)) (node (lf 106113677910173) (lf 14027399367) (lf 16712114357) (lf 16643981370))) (node (node (lf 17043571204107) (lf 15906250925) (lf 7852466261) (lf 3375425)) (node (lf 17044108140551) (lf 12148170901) (lf 14832803997) (lf 83572547584016)) (node (lf 10671579275) (lf 35738222010417) (lf 1941613) (lf 475171)) (node (lf 1368227) (lf 13893197963) (lf 942187) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 13825294414) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 6241755149) (lf 1999084)) (node (lf 25840603750411) (lf 1360113478899417126) (lf 14832804051) (lf 3547567)) (node (lf 47830836371475) (lf 31339772698647) (lf 14967038159) (lf 95667175669776)) (node (lf 51131384569877) (lf 106115221553312) (lf 15906480301) (lf 13825761358))) (node (node (node (lf 10134610055) (lf 16643981408) (lf 10134610055) (lf 10134610055)) (lf 88859811120682653817520134) (lf 114912858300559) (lf 3482023)) (node (lf 113810124955783) (lf 35737416605713) (lf 999917878962176198) (lf 3277139)) (node (lf 118208171532435) (lf 35737953558569) (lf 1941733) (lf 100065759117336)) (node (lf 8191075032088930599054) (lf 1876181) (lf 132507057660081) (lf 11677728814))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 53331750395921) (lf 3522847)) (node (lf 1204243) (lf 132503030833297) (lf 119311441666201) (lf 3342691)) (node (lf 84122774184073) (lf 101717107875993) (lf 1071984270166999238) (lf 10469457948)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 134156727894194) (lf 12885426234))) (node (node (lf 95117487743115) (lf 95669055742114) (lf 12470512450370236071954) (lf 3309875)) (node (lf 14161240211) (lf 819754100241744018) (lf 122060556288154) (lf 3342709)) (node (lf 17044376608779) (lf 3959840811) (lf 136905372803273) (lf 113260301500446)) (node (lf 106113677893785) (lf 15638077641) (lf 1693419988130267224) (lf 12885729344)))) (node (node (node (node (lf 1335443) (lf 14362083414) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 13758980237) (lf 1958111)) (node (lf 96216999387275) (lf 131403519221903) (lf 14564368533) (lf 3260741)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 990879889489084564) (lf 106115221553312) (lf 16175194287) (lf 1876131))) (node (node (node (lf 13355901063) (lf 16108003440) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 8191291231262545068174) (lf 3293449)) (node (lf 7600842263877932630150) (lf 62126769446929) (lf 999917328870719638) (lf 3473751)) (node (lf 118209782210711) (lf 66524279136281) (lf 1612345848116297798) (lf 113259898847256)) (node (lf 999886538786652302) (lf 56630687948871) (lf 1085498367650955440) (lf 105565330604086))) (node (node (lf 2885902347) (lf 12416524455) (lf 132505178595533) (lf 3260709)) (node (lf 5570224147) (lf 132504104607889) (lf 977398781112287384) (lf 3506535)) (node (lf 101715094462601) (lf 136902151184565) (lf 1071984270166769830) (lf 10469769244)) (node (lf 53330676293661) (lf 5436416071) (lf 66528305913909) (lf 786490))) (node (node (lf 112710479126669) (lf 4094009387) (lf 16309215443) (lf 3473719)) (node (lf 86321931657363) (lf 4094074931) (lf 53332555767837) (lf 3449251)) (node (lf 10404224881745549475850) (lf 35738222026805) (lf 8855486620552901755048) (lf 126454441230366)) (node (lf 864779649745649816) (lf 15638012041) (lf 136905641238745) (lf 131954281152576)))) (node (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 1876141) (lf 15906611405) (lf 3195139)) (node (lf 113809185431687) (lf 1071953480082833550) (lf 48934106488855) (lf 3211591)) (node (lf 118207768879251) (lf 101167352135846) (lf 1859683) (lf 9664544784)) (node (lf 1302559) (lf 811075) (lf 1080995317645164718) (lf 16107044899))) (node (node (node (lf 9740205152083120300038) (lf 15435907174) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127005338427527) (lf 8781650092016033906830) (lf 3490073)) (node (lf 97316510998665) (lf 106114751783081) (lf 66526963769431) (lf 3293533)) (node (lf 7896026205551489900690) (lf 66524816023577) (lf 131407277777123) (lf 15369175064)) (node (lf 35736342749213) (lf 113812943986823) (lf 7852679251) (lf 12214599734))) (node (node (lf 10403045515) (lf 11879653513) (lf 132505178595473) (lf 3211559)) (node (lf 10134659219) (lf 8855301943827497320592) (lf 14967087315) (lf 3285391)) (node (lf 6789122479188201341064) (lf 136902151184537) (lf 66528037642313) (lf 131951865233436)) (node (lf 53330676293649) (lf 5436416009) (lf 16443662549) (lf 868410))) (node (node (lf 918828892453707914) (lf 11879686315) (lf 1744981) (lf 3391803)) (node (lf 954862087519248530) (lf 7852236853) (lf 1810637) (lf 3219847)) (node (lf 10537361555) (lf 35738221912093) (lf 7315742795) (lf 136350046027806)) (node (lf 352291) (lf 12175328511995280900106) (lf 136905573990584) (lf 14362001475)))) (node (node (node (node (lf 4764852231) (lf 15435874400) (lf 4764852231) (lf 4764852231)) (lf 30239724216359) (lf 1504246261309063238) (lf 3293443)) (node (lf 96217938911371) (lf 35737416622121) (lf 1540278906820018198) (lf 3457359)) (node (lf 100615582834823) (lf 100617260679318) (lf 860261) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 1679561) (lf 1657386792527724592) (lf 16643981347))) (node (node (node (lf 92919001391241) (lf 16107044970) (lf 92919001391241) (lf 92919001391241)) (lf 8486322021408760414342) (lf 62128917192783) (lf 3408159)) (node (lf 7674566190327676371080) (lf 132504104607919) (lf 66526963769369) (lf 3473761)) (node (lf 1253401) (lf 136901614297269) (lf 131407143526599) (lf 136349643374616)) (node (lf 53328528793625) (lf 118211393151111) (lf 134706483716275) (lf 12214681654))) (node (node (lf 13624369291) (lf 8560118009301034123400) (lf 1080978823360118928) (lf 3457327)) (node (lf 10403111059) (lf 63225878470707) (lf 14161633435) (lf 3506545)) (node (lf 7969822190145161576584) (lf 9150449853405299277976) (lf 132506789404873) (lf 10940039198)) (node (lf 88521357598865) (lf 14564270279) (lf 136905641074869) (lf 12885450816))) (node (node (lf 17043571204103) (lf 15906218125) (lf 7852499029) (lf 3440961)) (node (lf 30238650343447) (lf 16443154611) (lf 14832738461) (lf 85771570872336)) (node (lf 711654513434574986) (lf 1441187618913452064) (lf 13429720636300764741676) (lf 1335354)) (node (lf 1400995) (lf 113263389532298) (lf 942139) (lf 13825212494))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9a425c46f094d 0x1e923d3c711054a 0x1c323d2c2a5055e 0x1c1e3d287070546) (w 0x1e961c883970a5d 0x21360fa81fb0a61 0x10ca427c3e50751 0x1682428c43707ba)) (q (w 0x1bec36448538e0e 0x18f637d863c8d93 0x1bec33e48558cfa 0x208c25f873c90af) (w 0x18ac3424859908e 0xe0c31486828d0b 0x1bbc376485b8c8a 0x1bca42fc67f10bb))) (q (q (w 0x218632385eb0c56 0x1972431c4c70751 0x1bbc35e48658df6 0x219e28a86ed8dda) (w 0x71428a48698bd6 0x21b62aa85e690d7 0x67c437c63d0d75 0x21ce37d86ea90e3)) (q (w 0x194243ac6c90dd5 0xe7410386910d72 0x1b3631386cc90ef 0x19aa32ec8570cb9) (w 0xc8418c485790e6 0x21e6129857290e7 0xea243dc46f09c1 0xc62228c45108aa)))) (q (q (q (w 0x1aec28a487d85ca 0x191e315864690ff 0x15fc32686e90da9 0x884143457f840e) (w 0x1b5615183828c9b 0x220632f86dd0c85 0x12b2441c0f90631 0x155442948858242)) (q (w 0x7140e0871090a7 0x14542f285a0910f 0x19f435d86d90706 0x1b6609781ae8bcb) (w 0x12b2444c32b0611 0x672445c3dd07ca 0xbec173488d9102 0x224611a8548911f))) (q (q (w 0x67a449c5d30b91 0x6b244ac38110aa 0x1e2c0084897823a 0x226e1a381569133) (w 0x1a0c44ec6c30d81 0x1a7e36e869e913f 0x1a82450c2cb071d 0x189433646a18d86)) (q (w 0x19b643785128c4b 0x4233bc6f90ced 0x1e3400846f98f06 0x1dfe3bf80108f07) (w 0x182c3c6c27d0719 0x13dc1fc84e69147 0x218e2618862914b 0xe02453c2350525))))) (q (q (q (q (w 0x189c32f48a9913e 0x22ae340828b0cbf 0x149c456c5290c0d 0x1e3e3c78010915f) (w 0x17aa458c6fb0cd5 0x22c433e48b390be 0x149c2948604916b 0x1ab637786ac916f)) (q (w 0x22ee24e88b98c82 0x1bac355c6fb0d55 0x22fe3128640917b 0x42460c0df0279) (w 0x18ac331477b8ef6 0x198e158838c8c57 0xea2461c235063d 0x12dc3e248c589ee))) (q (q (w 0x1aea463c7b70f6a 0x18a432248c98d56 0x1f9419588268c53 0x1bdc32546458f6e) (w 0x199233ac2070cea 0x187632782e10c3a 0x1996408878b0435 0x194a3c5c6890739)) (q (w 0x6aa311c2070c46 0x44c0d44653813e 0x232e2e985f69023 0x233629185290b8d) (w 0xc7a467c4710955 0x1842468c1fd0402 0xafc1c448d38b2a 0x235e2e985c691ab)))) (q (q (q (w 0x1a7246cc17b0351 0x1bee35d869d8df6 0x174c2f948db8846 0x237e34f864291bb) (w 0x16042d648e18846 0x2396162838c91c7 0x1382473c8bb033d 0x164c2a748e987fa)) (q (w 0x8d414c48eb846a 0x1f541b9875291db 0x1d641b987da91df 0x23c62aa85328eb3) (w 0xce242dc85b033d 0x234400843398cea 0x1e1e3c380108ceb 0x1712468c2fd01ed))) (q (q (w 0x67a479c5230a52 0x8f2440c28b1102 0x94c2d7423d83fa 0x16ac1f3857091eb) (w 0x5a43a948f78b5a 0x17d247cc7d50ede 0x16ba47dc5250a52 0x1b6a47ec3e507d6)) (q (w 0xf0421a48ff8c4e 0x240e15083829203 0x12a2482c1d90351 0x8541ad446988d2) (w 0x102c1ff4907841e 0x10d2484c4e509d6 0x19f41bf490b8872 0x243e37a8612921b)))))) (q (q (q (q (q (w 0x244610380030c92 0x3da489c4bf0bd5 0x19741c04915891e 0x184c001465d8512) (w 0xf741e446138c2a 0x18b4335830a8c2b 0x19ae01784348c5b 0x17b248bc17b0f05)) (q (w 0x10ca42bc30d10ae 0x9a230ac4370c2a 0xcac39f491984ee 0x184275491b8652) (w 0x247e22983a8923b 0x244a490c32f0bd5 0x88429a4913865e 0x249605381ac9247))) (q (q (w 0x16ac2d683e708b9 0x24a61958382924f 0x24ae22682a50b41 0x189e36d86270d01) (w 0x231236dc5cd0c11 0x24b627088c589ea 0x22d61bf88b50615 0x1b6a497c2ff0c11)) (q (w 0x93414a493189da 0x24d61a083889267 0x162249bc4530869 0x15f430545a78b4e) (w 0x1a9637a86a49273 0x17342f5493b8d12 0x24fe2d787ee927b 0x1c1c3d582a10e31)))) (q (q (q (w 0x250623784ea8f57 0x10da365c6ef0d95 0xea24a1c591077a 0xc421749458916) (w 0xfb41d449478052 0xefc257448d891a 0x252e107835e9293 0xb5a4a6c4bb0bd5)) (q (w 0x15ba16bc2d9041e 0xb662f985f704b6 0x8f24a7c65f0511 0x254618f8319049e) (w 0xc2a392c7250021 0x243c34449538c4a 0x202a344c39d0006 0x223c1c5490f8b92))) (q (q (w 0x255e2c9851a92ab 0x424acc0690315 0x9541ae42098412 0x6aa1aec38d0716) (w 0x145c2e3495b811a 0x146e291851a92bb 0x10e10980430751 0x14424afc3df0789)) (q (w 0x113428a48a99152 0x1b7e36186de92c3 0x22124b1c46f0955 0x12442e2488590c6) (w 0x14424b2c46d09ca 0xf7c25549678972 0x18741034969895e 0x126a30ec2f10b72))))) (q (q (q (q (w 0x14424b5c19b1172 0x13b40cd896d90de 0x13924b7c4e102c6 0x66a205c4eb0816) (w 0xf742a749718202 0x17c1ff497387ce 0x67a4bac4e509c2 0x17824bbc30b117e)) (q (w 0xdfa2f0c2ff0b82 0x15742d748b39166 0x232428a49798c1e 0xe2a4bec49d12f7) (w 0x154c2d7497f83ce 0xe0c2f6829b1303 0x21bc28a4983866e 0x11044c3c19d130b))) (q (q (w 0x5a40cd49898106 0x12fc43385ec9317 0xef425748678aaa 0x24cc14c498d8a0e) (w 0x77c0d649338b2a 0x1b0636f86c0931f 0x107a36fc1750355 0xc2a4c8c5150df6)) (q (w 0x264e0cd88bf917e 0x265624d88b9033d 0x66a4cbc9850335 0x266608788bb9176) (w 0x14524cdc5d70b89 0xb241c7499d887a 0x2686126823c933f 0xc724d1c3430715)))) (q (q (q (w 0xe724d2c22f068e 0x269e21d86938d26 0x1ac24d4c03902ad 0x1a1c33946b18d86) (w 0x129c01784aa8ce7 0x26b612d838e9357 0x129a4d7c2cb0711 0x6724d8c9ab078e)) (q (w 0x10fc2cf49b390de 0x26de2588510936b 0xc5c18c802d0479 0x26ee087819a9373) (w 0x174434886b90dc9 0x155429749bd873a 0x1af4356849a937f 0x270e1a083169383))) (q (q (w 0x1542346c68d0739 0x21e42a849c58782 0x15742f948798a8e 0x27262e98604938f) (w 0x27224e5c2530add 0x1a441ce49cd918a 0x273e37685e68d23 0x274621086fb0a25)) (q (w 0x24ee233893b0739 0xc2a4e9c8db0a29 0x217c1bf49d5821e 0x3840d449d78bda) (w 0x276e19b88b293b3 0xc5a4eec0830339 0x6724efc319005a 0x2342470c08311c2))))))) (q (q (q (q (q (q (w 0x80c28d40db81b6 0xba610082e88a37 0x99a11dc1fd0475 0x7fc134426783fe) (w 0x8fe0fe823e84d3 0x9aa173c20105cd 0x149c2c4426b83fe 0x15b6292856c8b13)) (q (w 0x15ca2b7c5250add 0x14942b845738a4a 0x229628188a48ae3 0x2502447c201111d) (w 0xdec3d548d18a02 0x1236294848c8f57 0x255a48cc1ff1231 0x14a42f049418406))) (q (q (w 0x156e28f855a8bc3 0xfda2e8c5210ba1 0x7e417043938726 0x88e0fa822285c3) (w 0x89a1fbc39508cd 0x7d4112422783ea 0xece1c883b2844b 0x23a20fdc1fb0a31)) (q (w 0x141c4a444678a06 0x169e29385a68a33 0x2552474c11f1349 0x148430e49498402) (w 0x187e30f80028c3b 0xa310c6210005 0x186400146178c2e 0xe30d80028c33)))) (q (q (q (w 0x81a30dc649040d 0x193c10346498c96 0x81e32882068c97 0xe72327c68b0739) (w 0x1bbc31a439d8d1e 0x18c636e86308c6b 0x18ca31bc6c30c6d 0x1a1c31c46338d0e)) (q (w 0x194637a86948c73 0x1a6232ac6f50ca9 0x1bdc30b46878dee 0x192637b86488c2f) (w 0x1862327c6f70c9d 0x1ba434646198dd2 0xe36b80028d17 0xe72325c6d70c95))) (q (q (w 0x1ae4317439d8dae 0x1a3635c86b68c5f 0x1a4230fc6b90c3d 0x19ec32d468f8d72) (w 0x19a633d86688cb7 0x42310c67b0c41 0x83400841fd83fa 0x80e1018010841b)) (q (w 0x420ffc1ff0021 0x82c00842018402 0x19ee3af80108417 0x42348c7910021) (w 0x1e6400846958f3a 0x1ade3a180108d33 0x4235cc7a10021 0x1c1400846c38f2a))))) (q (q (q (q (w 0x26004821a8023 0x86a006c00d0435 0xe5c0fd400f801e 0x148c4a041fb8a3a) (w 0xe5e24485e08437 0x18722d3c4130b4d 0x70c4c445e183f2 0x1b5e189888e8c3b)) (q (w 0x1b7600680090401 0x2542374c37306fd 0x199a377c00701c6 0xfec27346678c3e) (w 0x17ac45e849a8deb 0x1c16339830a8def 0x1d0e2e384890b95 0x10943afc8df0339))) (q (q (w 0x1e562c586108f23 0x67c08681070c41 0x17562ea89c68f33 0x17b23cec8ff0b3d) (w 0x10823d0c38310be 0xb744ae475f8ebe 0xb94092831891bf 0x254629c83169283)) (q (w 0x126c0b1846309c9 0x4044b5495592e2 0x1bde08186f692af 0x126a244c4890c11) (w 0xa40fe495d8206 0x1bde19786f69313 0x1bac36dc6db0bd5 0x156a4f0c6ab134b)))) (q (q (q (w 0x6b24f1c6490da2 0x19f44c149e58126 0x260e320863d10ba 0x189e1c186270b41) (w 0x25fa377c0e90ddd 0xac25749e78686 0x27ae0e788a893d3 0x156a4f6c8c90931)) (q (w 0x47425549ef8496 0x13fc1d449f18a12 0xf9c2d544fd89fa 0x47425649f38b5a) (w 0x27de16785ae93eb 0xbd62f682f50ba1 0x27e62eb846b0b89 0x171a17ac2f50bcd))) (q (q (w 0x27f617189fb8bb2 0x107c026801b0c41 0x33c1fb401b8846 0x1aa24ffc499093a) (w 0x127406783f70036 0x27bc2f540cf8932 0x1ad427949ef8bce 0x1341c9468b8d16)) (q (w 0x2fa026c423083e 0x227c28846b5881e 0x11c3094a0186fe 0x13400d869a9407) (w 0x13606d815c8037 0x1a6e2a883e10a91 0x1442502c40d0c15 0x18043d149c19382)))))) (q (q (q (q (q (w 0xdcc4f547a38f52 0x27ae2a989f68f53 0xc2a4fbc66d0335 0xc62503c67305ba) (w 0xebc24c4a0981ca 0x283623184989417 0x3da507c3ff09cd 0x35e0af816101ae)) (q (w 0xe22508c2cf071d 0xc411d4a13868a 0x285e2c08604942b 0x28562a48a150a8d) (w 0xc7c18e82fb05d1 0x286e09582391433 0xea250ec5670751 0xea2260c4c50982))) (q (q (w 0xe3a264c4cb0992 0x10444274a1f86ae 0x5dc272484f8916 0x288e28086109443) (w 0x28960df810112f9 0x57a513c43912f1 0x161c3054a29807e 0x28ae23a85ca8b0f)) (q (w 0x1382516c7950a35 0x2722517c417081a 0x14042608a2f09ee 0x10441d444c188de) (w 0x28ce2a086109463 0x13b43044a358a0a 0x28e603680bc946f 0x272251dc5830c0d)))) (q (q (q (w 0x11b446283a90b02 0x26c0ed81aa947b 0x290612c856e947f 0x290e2c883bd0a8d) (w 0x2572522c5db0751 0x1644308495d8972 0x6740b38798948f 0x2926360859e8f33)) (q (w 0x1832525c0f9033d 0x1bb42884a4d872e 0x293e2c686108ddb 0x188a528c1eb0715) (w 0x67a156c2a9055a 0x7a41c54a53821e 0x295e23785c494ab 0x174c52cc4d90c11))) (q (q (w 0x297621c850e94b7 0x12aa52fc0e509c9 0x247a530c4730252 0xe94266444f889e) (w 0x1a3c372491f873e 0x2996360851494c7 0x12dc28a459b8b36 0x242e1d5890a94cf)) (q (w 0x8e44e24a6980f6 0x288623a8a20938b 0x29ae11c83c10a9d 0x29b607380df1319) (w 0x21e62a383eb10f1 0x182a4e7c9cf0a29 0x140c5234a6f8b02 0x29ce281861094e3))))) (q (q (q (q (w 0x11344b086c10b41 0x29de2e9860894eb 0x6a24fac86313e9 0x17742fb4a79824a) (w 0x29f607f897694f7 0x160430285ef0b51 0x2a0613e860694ff 0x29262268a4912c1)) (q (w 0x14c2541c11b0359 0x103c03a45178a2e 0x2a162a985a0881f 0x7ea543c3bf0959) (w 0x1f122bac5b50aea 0xf7c46245b5866e 0x2a2e02e81fe9513 0x280625f83371401))) (q (q (w 0x2a360b5816d0c41 0x2a3e14e829f0c35 0xcc61b7833106fd 0x81a471c45911c5) (w 0x1dea548c29d053e 0x243dd800f001a 0x2a4e04a82968ef7 0x21aa54ac0a3086d)) (q (w 0x246414c4a979192 0x4044734919852e 0x2a66160829691cf 0x144254dc0ab0869) (w 0x1bec2104a9d89da 0x13441d084d2953f 0xbd653182f489a3 0xe3a269c7bb0ef5)))) (q (q (q (w 0x1eee164877b86a6 0xe32531c34d0715 0x15543d04aa18586 0x21d429947a18546) (w 0x2a8e2aa88758bda 0x2a960c880d90329 0xa4a11fc253047d 0xed41d44aa7845a)) (q (w 0x1742452c8a51553 0x1d02372c2f10dca 0x25c2174aab839a 0x23142724aad877e) (w 0x2ac610e828a955f 0x2ac2229c4530859 0x15f42cf4ab38c56 0x83c15a88f6956b))) (q (q (w 0x12ac1ef8aae91ef 0x3841004ab7895e 0x139c2438a309573 0x2af61ee8abb89d6) (w 0x172c2e282ff05cd 0x236609388d8957f 0x12ac560c3df078d 0x11bc2e54ac3895e)) (q (w 0x171417f85ca958b 0x9bc4884ac788de 0x2b1c17385ca9593 0x8d418e4ac788de) (w 0x2b3625284ea9597 0x2b3e0ff81fd0531 0xefc28c84850959 0x245e0be8916890b)))))))) (q (q (q (q (q (q (q (w 0x6a2480c5911201 0x2af42194ad1824e 0x5f40d54abd886e 0x2b5627d819095a7) (w 0xc6256bc3b90751 0x8f4108824f05d2 0xa943854ad99432 0x2b7647d883495b7)) (q (w 0x148c2928a431051 0x2b7e16283889487 0x2b861f583e10959 0x2b8e33e88b10611) (w 0x12bc255802b1581 0x2b640148a189583 0x2b9e02c826a95cb 0x2ba6014802b0aa1))) (q (q (w 0x2bae0ba84fb09cd 0x2bb609581251131 0x4e6002800b0271 0xc7418b812b1571) (w 0x2bc6110881e95df 0x24de2c683b7126d 0x2bce1d4846d155d 0xe8427a8489155d)) (q (w 0x260621c89808913 0xf22480c0a71201 0xf7c1e44af587c2 0x214045870095ef) (w 0x1d9c040870e95f3 0xebc2114af995f2 0x2bf622185a095f7 0x1eda2cdc43f0b35)))) (q (q (q (w 0x2a7c28a4af195e2 0x43c24d4a9f887e 0x1d940e1870c95ff 0x5a43a54b018fca) (w 0x1d5a581c7cb0ece 0x2c163ec877302d2 0x1d92583c10f12ed 0x1a52584c7e10116)) (q (w 0x2c2e419800d0012 0x2c362be84ed0c15 0x2c3e15b82b10db9 0x1f4c00680090efd) (w 0x2c4e05281ac9623 0x5ec4084b158232 0x7fc0fe82929023 0x262258bc00d0012))) (q (q (w 0x262614a829300ae 0x2492588c00f1621 0x3c58b49258a16 0x24006867a962f) (w 0x2c663b6800f0eda 0x24006800f0df1 0x47c18f4b1b8fd2 0x29437c4b1d8466)) (q (w 0x2c862c78292963f 0x7fa58fc09f163d 0x163c14b8265014a 0x6b2591c2b51642) (w 0x55628489f102aa 0x8f24f8c6ed0bd5 0x6b449280ab8156 0x2ae01480aa964b))))) (q (q (q (q (w 0xf121e0c3c10065 0x93c1494b278d36 0x77c4f24b2984aa 0x1bee37d85149657) (w 0xc7a596c03d02b1 0x163c47b4b2f81ca 0x93c14848f78b06 0x11344044b3184aa)) (q (w 0x46c0aa4b338882 0x294174846f02ab 0x2cd619e8007163a 0x15c259bc21b0b8d) (w 0x164c3084ae195c2 0x2cee22688669673 0x2cea59ec58b11f9 0x164c5614b3b83a6))) (q (q (w 0x2b460b88ad0967f 0x425a0c4731585 0x2d0e0528099013e 0x225a2c233063d) (w 0x14525a3c34f06aa 0x2bc0d74b498882 0x162c28d4b4b9572 0x2d3e2e98606969b)) (q (w 0x2f4061841500ed 0x57c48a8156817b 0x162220ac1190076 0x24563048607082e) (w 0x292212bc25702ad 0xa5a5a8c4bf03a6 0x183c5a9c027005a 0x2d5618e83171572)))) (q (q (q (w 0x272a518c4911461 0x272e2fa85f707d6 0x117e22f839f08c1 0x183c13c827d0525) (w 0x2d5e21f851288c3 0x2d6614b805904d1 0x954127820f1652 0x2d6e2aa859c9653)) (q (w 0x2d760f5804102b1 0x1afc47f89390b3d 0x28c430549398a2a 0x162c2d54a318c0e) (w 0x18043b84b5f8aba 0x5fa5b1c76316c3 0x162c2b84b6580be 0x1dd22b8c5ad0b62))) (q (q (w 0x231430447758bfe 0x2da622d83a896cf 0x1bda5b5c3eb0ae5 0x183c21846f78976) (w 0x16342d7442f885e 0x2db61a283168863 0x2dbe2c685910add 0x17ea5b8c3e70ae5)) (q (w 0x12ec3994b73868a 0x12e44134b75896e 0x1cc25bbcb750e7e 0xe3a407c80f097e) (w 0x2dee15b8b798682 0x2cbe0928b2f14f1 0xbfc2e080e905d1 0x5ec0be81fc8b83)))))) (q (q (q (q (q (w 0x2ddc407881a96fb 0x23b62c988ec96ff 0x26c625383e11361 0x2e0641084b90e75) (w 0xe225c1c51b0b95 0x1641494b858562 0xc5c07082e880b3 0x16414b4b87863a)) (q (w 0x14c20d807480b3 0x1d60c781950c16 0x2e2616582c51631 0x2e2e12c8253052d) (w 0x2d1c006800f0d85 0x2d1e1aa834f105a 0x148c28d822d162d 0x149426785f2971b))) (q (q (w 0x2e3e1d18529074e 0x221c38081d70ed5 0x1f0421f87b2910f 0x177e2ef83a88f83) (w 0x2b525c8c0f102c1 0xd445c84b9382ea 0x9f42d34b918992 0x103e02a840e8b4f)) (q (w 0x2bb2425c5011095 0x142436c4aed825e 0x250e28389428db3 0x2baa443c8871601) (w 0x79c5314aeb8a0a 0x2e560f587ba9603 0x203a480c50b1201 0x142c51f480f96ea)))) (q (q (q (w 0x1b7e28286de947f 0x2ab246cc50911b1 0x3c36e4aad8a0e 0x16e62dc86e48dbb) (w 0x2a9a242c5070909 0x46459546e58b26 0x20462828810954f 0x2d1247bc21711ed)) (q (w 0x183c59f4b2b8262 0x286e0038a1a967f 0x27d2512c4b91449 0xe9c24449f58a12) (w 0x2c962858b248913 0x10524e5c8fb1395 0x8645c844158422 0x2af62818abc968b))) (q (q (w 0x4de09b80070275 0x105209dc595167d 0x7545004415800e 0x2cfe13c85889403) (w 0xebc22080850845 0x2c463e98b1096eb 0x5fa4f4c02713d1 0xe325c8c005000e)) (q (w 0x13b42724b97857a 0x16ac209845c9733 0xcec1c4445d8b5e 0x1bfc220874a9737) (w 0x2e7e1d78532973b 0x16aa5d0c5050c21 0xc725d1c5250a4e 0x174c2fa4ba5804e))))) (q (q (q (q (w 0x2ea62e989ca974f 0x272a5d5c17114f1 0xb9418f49cb846a 0x18430a4bad824a) (w 0x272e4e5831c975f 0x26225d8c1c90e91 0x1a6c2b94bb380ba 0x282453c469b8a92)) (q (w 0x231437a4a09824a 0x46c0d446f595e6 0x2ede0ee838a976b 0x24da5dcc5410b8d) (w 0x8cc0fe4937814e 0x110c3ff4bbb95de 0x15544214bbd8e22 0x3c5674bbf906e))) (q (q (w 0x3400786b89783 0x15425e1c8350012 0x106403c4551964e 0x1da031c06309c6) (w 0xb2c49a40798836 0x106e09183188833 0x182a271c5cd1475 0x1cc14049358b06)) (q (w 0x34007820280e7 0x7f2593c5230012 0x2f1e0068bc5801e 0xe22325c64b0cf1) (w 0x140c2754679856e 0x2f2e23789aa9793 0x25125e6c2c10529 0x2f3e25584af07be)))) (q (q (q (w 0x16225e8c59112e9 0xa45d24a2f945e 0x2f4e11a8316974b 0x15425ccc4631731) (w 0x10e42114bd58462 0x33e1d780ce97af 0x215a4dbc9b70bf5 0x215e19784bb0206)) (q (w 0x2c9a5ecc12f1595 0xf125edc33f0692 0x23425eec5010a06 0x1c925efc05d00c2) (w 0x2439b800d001e 0x92443b4be18e6e 0xe0c289840704e6 0x1aec05980b50702))) (q (q (w 0x12d425986310cfa 0x277430e86430c7a 0x21da4eec0830882 0x9cc12483d90966) (w 0xe0c4358513080e 0x1aec05980b50702 0x190c31e86310cfa 0x3400486c28167)) (q (w 0xc72124c82d001e 0x7fa139c3470452 0x1e1a0ffc00f0012 0x200c007800d0012) (w 0x101e300880687b3 0x18043e546318f96 0x2f8e51885ac90ef 0x2f962ed83a90b02))))))) (q (q (q (q (q (q (w 0x2c445f3c6010491 0x2fae2fe87da97d3 0xe2430385a50be9 0x2fb62fe82488b4b) (w 0x2fc60078bef9616 0x169429485d30bba 0x16961c482c5135e 0x26be30085ff1081)) (q (w 0x26bc5f5cbeb0fad 0x1b7446b8bf0935f 0xd542c18b270a4e 0x2d1a5f8c5a5069e) (w 0x80446b8b0b0bfa 0x16941a78355164e 0x2d1c4568008968f 0x2fc42d28355069e))) (q (q (w 0x2d1c456800c968f 0x16941a7835517e2 0x17f452b8832915b 0xe9c2678b270492) (w 0xd5c1d185250be6 0xd54456800f0a52 0x28ea1a7c5a5069e 0xb142d285ab0be2)) (q (w 0x1e8a1aacbf1069e 0xd561aa88ad8b1e 0x1ca5a3c45b1189 0x214405407384d6) (w 0x1f6c38d8263051a 0x17f43eb426b9082 0x197c1358bf38bfe 0x9ae110830d0cde)))) (q (q (q (w 0x1f545fac5ff1075 0x17fc3e1426b84d6 0x6bc07c826b0f5a 0x9aa3e1c05104d7) (w 0xa0c3e1828115ce 0x16ac2c6858b0c1e 0x78c0ee807302fa 0xe342d884110506)) (q (w 0x3fc398426b858a 0x13ec0f64281821e 0x16c41c6826b168e 0xd1419086070be2) (w 0xb1410b85a506ae 0xd545f8834f169e 0x1e0a135cbf10c16 0xd3e006800f0012))) (q (q (w 0xd560e681c90df9 0x1ca43b181010f99 0x1c9c08087b48b57 0x6fc38842818502) (w 0x3400841bb8376 0xd3e40e834e8be3 0x2ada398c00f1615 0x212a3dac50108de)) (q (w 0x212a3e1c3e107d6 0x21c255bc3dd07ca 0x1092573cb570116 0xc32212c3af0116) (w 0x12c5644b0b821e 0xe32025c28b050e 0x173446f4b4783c6 0x1b2c2f488890a62))))) (q (q (q (q (w 0x6a246fc85d0c4a 0xa8c1c04bf1804e 0x2fe6045888097ef 0x2fee150808110b5) (w 0x1822334c6690dcd 0x14942f94bfd89f6 0xd641ec4bff8a52 0x2645e643d986a2)) (q (w 0x252e10a894a979b 0x1b9a600c23508c1 0x12f44ce42ad855a 0xa2400e8226897b) (w 0x195630d8655050e 0x6aa4cec07b0869 0x2ba42a84c038132 0x2a4119829695d3))) (q (q (w 0x301e0b9895a980b 0x302604883fd0865 0x1d32605c55d0be9 0xabc57e474d82d2) (w 0x303603d829695fb 0x1b92607c58f0c21 0x17541d446e596b2 0x25e422c845b0992)) (q (w 0x25e617d88d48bab 0x22742cf8b0d0a25 0x2c36340868311fe 0x2d3c30484170991) (w 0x2052608c5d30bee 0x62a609c7cd0c02 0x27cc4624c1584f6 0x306626b85c8982f)))) (q (q (q (w 0x146a014c029047d 0x8fe5d388d70aba 0x66a60dc63d0339 0x254a60ec63d06d2) (w 0xd940cd864106c2 0x307e60e867c92a7 0x1f3440cc5ff1031 0x17dc27b84c89843)) (q (w 0x7843bd4c238ba6 0x309621f88668ef7 0xea25f1c9f317c5 0x105e2d688fd082e) (w 0xc2247ec307033d 0x6ba613c32d043e 0x1b8c2e84c298a0a 0x2d9e2b18b668dc7))) (q (q (w 0x1da2615c0e905cd 0x122c20b47698502 0x171423a82e6882f 0x16bc2c28a1c985b) (w 0x11645b445858b5a 0xc722c2c58508b3 0x19f407c88651562 0x2ae250ec381112a)) (q (w 0x2b2c18b805916a6 0x176460c4ab1846a 0x1645aa4b6985c6 0x226608a889896ab) (w 0x232c5d383eb1481 0x29dc1f584fc9483 0x1742617c8cb174e 0x11f62f485ed08fa)))))) (q (q (q (q (q (w 0x157e2af845b0b5d 0x1674276857d1391 0x2e9c25885531152 0x177448a459d9196) (w 0x158c26585fa9393 0x12c44654c318696 0x28ae1728a2a9867 0x87461ac0f90639)) (q (w 0xcac1bf4c37833e 0x30ee19587449873 0x21fa333c66705c1 0xa84494487f8882) (w 0x30fe4388514987b 0x26ec288818506fd 0x22c4314889d0cfa 0x140c3d94c418ce2))) (q (q (w 0x41c0b3861e9887 0x31160cf819d021a 0x5be30c863b02dd 0xeb425e843d11b5) (w 0x1c242208c428c33 0xe441ca849e8c77 0xa1414b87a291b7 0xa1614d807b043a)) (q (w 0x3460fc80d10ccd 0xfcc3558a0d09d1 0x199e28a89910d76 0x22fe08788bf1375) (w 0x22521bcc64b06f1 0xebc491464b8102 0x190c1be894e9247 0x311e3558afe9887)))) (q (q (q (w 0x294a624c4c90bed 0x43c04589771886 0x12d421e897c9887 0x13c14643ad875a) (w 0xa843254c4b843a 0x1d6c5ce8a668c97 0x1c3c21f8718973b 0x12dc4234b339666)) (q (w 0x31362898511089a 0x294a627c5650a9d 0x40c45a4285850a 0xfac2674c518652) (w 0x133e2fb85f50916 0x314e4038a9f107d 0x16d648d85b50e4d 0x125414081030e41))) (q (q (w 0x246e045819e8e4f 0x340ff4c558202 0x17741a885f683ff 0x3166137828898af) (w 0x22742f589310a21 0x316e33f868310ba 0xcd41998377040d 0x317615186d50702)) (q (w 0xe0a62fc2f101a1 0x183c3428647050a 0x173427689f0850b 0x231453b4c618c16) (w 0x20fc2fe884498c7 0x1cc6419873098cb 0x1fc63f885fd0fd9 0x209641285fd1041))))) (q (q (q (q (w 0x20ce151843f1271 0x118c2dd85cd121d 0x1acc3798aff0bd6 0xc34185828505ba) (w 0x43c19584b71882 0x1d9c3d9880d0e96 0x16ee3ce8642850b 0xa8c21f8b0d0da9)) (q (w 0x243e15189b48f3b 0x3449cc1fd062d 0x1b045ab49b58012 0x227c36a46c1921e) (w 0x23f4145489f96ae 0x1a1431586471206 0x9bc1bc48fd8542 0xe0414483350666))) (q (q (w 0x9be342862b1206 0x42c183862b0095 0x144c57386c5020a 0x15f42dd404b887e) (w 0x13b40c2860b033a 0xc8c19383810096 0x10fc045879d161a 0x305c49a404b8546)) (q (w 0x4163078583058e 0x1a4a085c60f17c5 0x144a183c4f109de 0x14140f845bb89da) (w 0x1b14559831c9207 0x18f435d84bc9567 0x614548819d0d1e 0x13bc278808b06ea)))) (q (q (q (w 0x9be150826e95cf 0xd1c16688f50639 0xc8c05948f58c1e 0x190c1b1894e97c7) (w 0xa845f18bfa929f 0x1c2c0878a530882 0x1f2c3be87c90fa2 0x65c57c87ad0f9e)) (q (w 0x192c1b1828897c7 0x180432f87170542 0x2be40878a530c86 0x18043df465f832e) (w 0x2f8c620c65f182f 0x319e60981b117c7 0x2d82634c5050ec5 0x319c6348c6b8a0a))) (q (q (w 0x26da633c7a30a06 0x188c3ea83070aba 0x216c10f82210642 0x1f443e4877d1102) (w 0x144c51387d4843f 0x188c58583070442 0x87c14d829f06fa 0xdd41bb804b0fb2)) (q (w 0xeb43e887c90efa 0x1aec3208625021e 0x12e0458a530c7a 0x144428984b3134d) (w 0xa7c1918623060e 0x12c44a837f053a 0xeb431e867d0d76 0x1d1c045810f14a6))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c3be87c90fa2 0x310a025c7ad0f96 0x210210fc36306c2 0xc8e1d789991866) (w 0x20fc42085d5106d 0x23ec3aa81690646 0xdfc14d82a30642 0x18f433e821f112a)) (q (w 0x22c52986010bfe 0xc8e5b0810f080e 0x6c402583ad982e 0x17560ef81e50f46) (w 0x17543db83230f9d 0x77c0f287a30362 0x1756609850318ce 0x17ac57f80d50bc1))) (q (q (w 0xa7414f885d0d5a 0x294c42d8b070c82 0x1f7404584b70656 0x210a2f0c10f0f96) (w 0x18f433e837f0656 0x22c529821f0c02 0x243210fc5e1050a 0x22c5838953183a)) (q (w 0x87c3ff86450f9e 0x188c183421f821e 0x144419a8333053a 0x19f435d837f0702) (w 0x5a430c819d0c7a 0x231c3a2808b06e6 0x1edc3d987ad0f8a 0x87c3dc87790f62)))) (q (q (q (w 0x77c2818b631826 0x6c42ea8c6703ca 0x18043f6421f8f46 0x87e10f82858f8e) (w 0x12c40a68ab310d5 0x17dc2e98bea8bab 0x1104150834b0baa 0x87c28187cb010a)) (q (w 0x14143b187a30e16 0x108c3cc89a68bab 0x198424b86290d42 0x12d4045828b17f2) (w 0x16143ec44b58966 0x2c4425a829b0546 0x176c5c3821d04a6 0x17ec2fb88cb18ae))) (q (q (w 0x23ec3d1860f0962 0x1f443e4877d0696 0x144421e8306896b 0x18a444e879910d6) (w 0xddc12183388b0b 0xe041c1828b06ea 0x2e7a19cc6610d06 0x15745c387d5043a)) (q (w 0x17ec4658c570aa6 0x145c3ea455d8696 0x28f460585530b8a 0x2fac47d85d3174e) (w 0x534265831d043a 0xce415187d90aba 0x4fc25a85850d9e 0xd2c2f183050362))))) (q (q (q (q (w 0x1d1c3e887c90efa 0x77c3b1808b03ca 0x175428187cb0f46 0x2f9228bc21f1826) (w 0x183c2fd85f70ace 0x30ba2aec34b11f6 0xd944ee45d591f6 0x1c6c3cd87fb1062)) (q (w 0x17fc1b78a771016 0x1a860cb8af9143a 0x132c22e85ef0c11 0x1a8414d87ab0aba) (w 0x6c430781f109f6 0x140c3d181970696 0x1176609821f0a2e 0x132440485811399))) (q (q (w 0x202c465859d0996 0xe0434088ff0bfe 0xd2c47d874b06e6 0x17fc60887588abb) (w 0x23ec2ae808b143a 0x22c203455d8696 0x1aec51b85108b3b 0x232c2e9863d0962)) (q (w 0x1a065828845033a 0x1a860cb834b0362 0x10e42768a7f1891 0x174c258886b0a22) (w 0x23ec0d8860f1196 0x18f435d88410696 0x6740b487548d9f 0x180435086cf0e37)))) (q (q (q (w 0x1574151859d0bfe 0x6c4281845d03ca 0x31ac28b821f0f46 0x1804410445d8a2e) (w 0x1174350c7cf0a2f 0x19f41b58c1a88bb 0x27fa367c3810cba 0x18843548307079e)) (q (w 0x1d663238c448d53 0x604435826f0d89 0x6c438581f10882 0x22c3e8877d032e) (w 0x3e4438851083e3 0x874311831d060e 0xdd41bb8321066a 0x9be1c083830516))) (q (q (w 0x16bc1d7869d17ad 0x1b442a9855b0d76 0x2b9c32485ed0a22 0x1864307837506fa) (w 0x12dc04585850de2 0xa7c14e82a30536 0x14443ac86c48f33 0xccc5488623060e)) (q (w 0xa7c3ec879906fe 0x198413782a3053a 0x7943a385850d06 0x12dc045861903e2) (w 0x1df43e487d10f96 0x7c660981b10fba 0x1d664a783650339 0x6c4367819715f2)))))) (q (q (q (q (q (w 0x1c5a3cdc19715f2 0x1e6c15087b18c02 0x87c22e850303e2 0x22c3ac479b8f46) (w 0x1aa23dcc3730e96 0x21ac27781070bfe 0x1d2c25b87a91316 0x20343fa87851002)) (q (w 0x1b3c044808b010e 0x1a0c31e86ab113a 0x21e3dc83810cfa 0xdcc354c6010ea9) (w 0x1f1630088428f73 0x1a94347839113fd 0x179a1c8ca8f1522 0xdb23fdc5210a3e))) (q (q (w 0xe440fb81f902d2 0x18643aa84ef0ff6 0x21ac1998403100e 0x19f435d837f0a22) (w 0x18f433b885d0d5a 0x1c6c25b863f0c82 0x16743e285ff0c02 0x1e6c0f280870f72)) (q (w 0x304c3d181b103e2 0x1a84281845d043e 0x7c62828766810f 0x31a448181d916c1) (w 0x77c5b041f9810e 0xa140438c6903f2 0x874190831c810f 0x21a0fcc28b0706)))) (q (q (q (w 0x71450e40878a02 0x144210fc0810542 0x112c183868f0966 0x2cc3118207088e) (w 0x1b141ba8377064e 0x43c47e864b17f6 0x1d2c3d98a530542 0x1e144008af90e1e)) (q (w 0x7140cb87fd0fea 0x143454285fa8167 0x31641bc43278962 0xe4642f86d486db) (w 0x47c04b82390781 0x1b40c843c18072 0x55c24780da88bb 0x13c0b744b382be))) (q (q (w 0x41c33e863d033a 0x197444a8381021a 0x3c2f8450d838a 0xbfc36e45f18012) (w 0xc7401184b28c7f 0x1a0a259c11f13be 0x24d440b46778b0a 0x1042ef85f68e37)) (q (w 0x18222efcb450992 0xd442ee85df09fe 0x57c004813c86a3 0x176c1d480410ad6) (w 0x177e26485fb0bee 0x1d9e34a85ff0efd 0xb9c44985ff1015 0x1e6e3e5817709ba))))) (q (q (q (q (w 0x644077806f0bbd 0x1e6c22e83d9031e 0x200c27d8c4106a2 0x65c04385030f96) (w 0xf6660981c50f46 0x31923cdc1c517c5 0x15f42c187f5921e 0x15f43fa48038c16)) (q (w 0xd645f747f58b02 0x200c30587f50bbe 0x190c47f82e71126 0x58c0bb84dd033a) (w 0x1e8c04581c5032e 0x137627d88b706a2 0xd442ef806f0321 0x65c27d845d116e))) (q (q (w 0x1bc26481608bbf 0x3bc007818d007e 0x117445b83510bbe 0xb7c34a45df89f6) (w 0x24087897711ae 0x2c9c00786dd001a 0xc841ac8b1109a6 0xd4426e845d0bbe)) (q (w 0x22c27d88b70f36 0x1e8c04383d9083a 0x26e216fcc13038a 0x23ec618856b0dba) (w 0x3c40ab43d98696 0x26e418a815e883b 0x176c1d48c3107de 0x23ec26485fb0bee)))) (q (q (q (w 0x13fc2c343ef8696 0x17541f78b8689a7 0xd2c10a820f09a6 0x17dc1ec8a4487df) (w 0x23ec2648c570bf6 0x94c5c343d98696 0x1d226ec5fb1196 0x240fe456b81e2)) (q (w 0x232c26e8b87001a 0x1b744da44dd91f6 0xba41298ba68bab 0x6340a58319063a) (w 0x1754474820900d6 0x13fc1a588fb09ba 0xc741288156831b 0x6340778115001e))) (q (q (w 0x1376078818e831b 0xc7400480230839 0x24e22edc11f11d2 0x5e40bb85df8402) (w 0xd2c47d818c8bef 0x6341a8856a831b 0xfbc1ec85db0bee 0xb7c27d834b11f6)) (q (w 0xc8c059418d810e 0x7140cb87cb0f66 0x187424b88e08167 0x18ec1b981690c96) (w 0x71432f87450e12 0x140c059804b075a 0x304c0e287a3032e 0x614289404b831a))))))) (q (q (q (q (q (q (w 0xce41ba889d13ba 0x1d1c1508441043e 0x1f243e887cb0e16 0x2be418281c50efa) (w 0x8f45c340b3832e 0x160c4f98b5f139a 0x23ec3078215041e 0xf6427b8a6e830b)) (q (w 0x1eac0c2c34b030a 0x4fc059855d0536 0xd2c2f181c50f46 0xa8c0c287d88167) (w 0x12d42c283390536 0x1f443e587470116 0x71409f877d0f92 0x1e8c05983050bc6))) (q (q (w 0x7140cb86808167 0x16742ff81850546 0x140c059855d0536 0x634025834b0966) (w 0x304c0e287a3010e 0x7142f087ac8097 0xdfc60f88b4810f 0x1804421832b12a6)) (q (w 0x21c60b81c5021e 0x21e60987a30a06 0x1822059cc5b0705 0x9bc1b641858c7e) (w 0x6360e286850c56 0x1f6c16685d91621 0x1f5c2a985fd0b5e 0x1f642c185cd0bce)))) (q (q (q (w 0x10fc30586090e16 0x21ac27684390882 0x63436286f30a22 0x183c0598333066a) (w 0x1f443e4877d038a 0x19dc1c040b38116 0x186425b80b30a1a 0x1f243e881c50116)) (q (w 0x292c47a40b38efa 0x1bcc21c8b110c8e 0x182c2f588690b06 0xde427d82eb05ee) (w 0x7143cc837d0e8e 0x22c3e887c90efa 0x1f6414f829d096e 0x636150870b0546))) (q (q (w 0x41c18e8c4b0c3d 0x6740cf80f9021a 0x179a10fc62b0c8e 0x16bc347855308fe) (w 0x144443584390876 0x2a4410f86c50de6 0x12dc30783210666 0xa6c0e2808b0c32)) (q (w 0x17b44c0886a84df 0x19fc341885d113a 0x1f640c6826f06fe 0x12dc059829b0546) (w 0x1f243e887cb0fba 0x2ce0e2860f0efa 0x2ca0c6c1c50eb1 0x1b3a137c7a30f8a))))) (q (q (q (q (w 0x1e8c203808b031a 0x11fc345418d838a 0x21840ce42df8876 0x13ec30483650b9a) (w 0x12dc0e287b906fa 0xebc4f743238116 0x13cc23c847f0932 0x21ac288843b060e)) (q (w 0x1b4435986c50de6 0x1924311868d043e 0x12dc19083331522 0x186414f829d0546) (w 0x144210fc1c50116 0x22742c2886b05be 0x87c1bf88b30d06 0x7140458619096e))) (q (q (w 0x18043c987f91056 0x9bc0c684070646 0x12c04385030166 0x28a2025c7a31826) (w 0x183c4714087868e 0x1a84280804a8167 0x63628181f08097 0x10820f8c60f15d1)) (q (w 0x75c37f421f8af6 0x12c634426f839e 0xb7e08a867a853b 0xc8e28d82390405) (w 0xce634e86ab019d 0xd4619584b70bd9 0xdb6245849302b1 0x20321bccc3b0eb5)))) (q (q (q (w 0x20ca1d6c7b30656 0x1ada1ecc89f09da 0xfbe0068009001e 0x314061805100f1) (w 0x13ec30540798b5a 0xa740258b60880f 0x2400786988097 0x73c3a5429d801a)) (q (w 0x12e282804a892f 0x12ce2e28c2b0b8d 0xa1225ac5010fc5 0xb1c386404b8096) (w 0x183c21c84410b5a 0x156c06a8c2689e7 0xbd435386d107ee 0xc3a286c39d0c9e))) (q (q (w 0x16fc2fa455d85ba 0x16160dc87488ad7 0x10fc3f7858309e5 0x9de13b81fe89e7) (w 0x6722cec1b90e8d 0x15ba2d6c1b902d2 0x2e9c26584b30422 0xd5c13588cb0ba6)) (q (w 0xd4c1628be88bb7 0x2c040f3897f071a 0x1d5404585ac8bc3 0x16b63eb88070ee2) (w 0xd4c1a688e517d1 0x294c3b145f58716 0x17de2d686010f5a 0x17f641b8b750e2d)))))) (q (q (q (q (q (w 0x18663ea8b750e15 0x18c42fec5fd0c02 0x304c2fb86430d3e 0x6c40f58af90a02) (w 0x2fa22f0c5e10bea 0x13ec1a986499146 0x192e58081e712fe 0x12dc0dc8169132d)) (q (w 0x1dc43aa810f087e 0x1f5c3df883f1086 0x10fc25b897c8c9f 0x1d8c08783af0372) (w 0x1f543a387d90fba 0x18c432786010f5a 0x17842808c130c96 0x146c2ed87a30a0a))) (q (q (w 0x8ea2edc04b135e 0x1786307869b0012 0xe3c12c824d0a91 0x2afa327c60f06a6) (w 0x8ec451800709ae 0xd5c1a6869b0bc2 0x193c50a85250716 0x1f143ee423b8c1e)) (q (w 0x14941ab88ca8a4b 0x1bfa2f0c4b1096e 0x17da327c1b90386 0x2be4599864f130a) (w 0xb0c593465f96c6 0x1eec1c5838d069a 0x1e8c2fa823b0cbe 0x8ee2f085050c96)))) (q (q (q (w 0x236c24e83cf0a19 0x100c277810f15fe 0x14542888b9d0c76 0x189435686bb0ff6) (w 0x190431e852510ba 0x197c2fb859904d6 0x8ec0d881eb15f2 0x141460985e116c6)) (q (w 0x1e8c025864b0a02 0x176c29589af0b66 0x1a7410f82888477 0x87e36286bb0c56) (w 0x1f3a286cc170f59 0x8ec35045db8c02 0x12dc0b4861c8477 0x1dc438b88150eaa))) (q (q (w 0x17d63eb88071086 0x3c2ea45f78a02 0x48c026841a8bab 0x8ec1a18388809b) (w 0x2da4304463b8096 0x26bc5f4864b8bb2 0x8ec31d82c50596 0xc9c5ab463b8096)) (q (w 0x18f430e88ff0d76 0x17dc15281690c86 0x1dc438b87550b5a 0xc9e3eb8807107e) (w 0xa942f0821f0a29 0x1f2c3ec870b0f9a 0x6c419389af0c02 0x7ac57c863b1666))))) (q (q (q (q (w 0x25fc3d189a303c2 0x140411d804b0686 0x84410a82d48097 0xc9e2dd860a8477) (w 0x1c022f0c1eb1421 0x1d8a2fbc64f1556 0x1f6231dc7cb0116 0x12c350465f95b6)) (q (w 0x19de0dc898a8097 0x7f20dac1b50e9d 0xc6418b89df022a 0x1a363a687cc8d03) (w 0x2452025c5030095 0xc7234ac2150bb2 0x133c30446cf829a 0x1caa384c5dd0da3))) (q (q (w 0x1c823a6c1c5037e 0x2f823acc1c503aa 0x70c0df86fd0586 0xb0c38485d48eb7) (w 0x284c1c581ed0592 0x6fc0dc871e8e13 0x1c840e487408f33 0xb3c0f647998f32)) (q (w 0x2a723cdc38b0712 0x22bc2ea47b98d76 0xa76417829c8f8b 0x31543edc43f1309) (w 0x261a3fac8070fc7 0x1ca4045843f02d2 0x200e38f873d0e5e 0x87407c8bf910ed)))) (q (q (q (w 0x175417f83170632 0xe2414d89150a52 0x200c3fa8c64905f 0x20bc3e2864b1842) (w 0xe240f682c30592 0x12c5bf879b0716 0xebc41c479b8506 0x1e6c5c78708905f)) (q (w 0x1fd2384c2830096 0x20fa3cdc80910ee 0x1f8c3fac7d90c02 0x12c401879b8f36) (w 0x160c08548038506 0x200c5f48217058a 0xd04141804b16fe 0x42e384833b068a))) (q (q (w 0x1454276843f0e35 0x67431e86bb0a22 0x1ff4332808b0d1a 0xd141a08b7f0216) (w 0xa0c02587090676 0x1cbc25f880c8217 0x42e280810a8e13 0x2d8a38dc7750ec5)) (q (w 0xa0c02587990216 0x1dd6152859e8217 0x1922401cb3310d1 0x18242e6880303d2) (w 0x206c3f188468c93 0x2dfc3248b7f0e7e 0x192631882830096 0x182c324858317d1)))))))) (q (q (q (q (q (q (q (w 0x7a4550464989f6 0x160c16289268e7f 0x134e30784d30e7e 0x1922401c4bf0fb9) (w 0xcec1a283410a02 0xa2a324c10b0642 0x20c63158647186e 0x134c13e8b33064d)) (q (w 0x1c7425f86fc864f 0x144428987090882 0x20ce2ec89ae89a7 0x211e27688418c12) (w 0xb5413587c509a6 0x1b1419382830096 0xc9e1c4838b03d2 0x17ec3058ab510b1))) (q (q (w 0x145428984b109da 0xc9c16582591666 0x2be441886c50dc2 0xe2c1c481e90536) (w 0x42c141804b0c92 0xcec1a0875a8217 0x42c0d8838b071a 0x42e5b182830096)) (q (w 0x12d2193c55514e9 0x17ee32384d398aa 0x29dc3f846498d8a 0x13cc324851309da) (w 0x1d343958b1b06be 0x24fa370c2830096 0x1f163078439087e 0x12fc3e286490a29)))) (q (q (q (w 0xd2412a825b0fe6 0xa0c025874d0e56 0x1b841818bfc8693 0x42c3b287e10692) (w 0x174c3f843498a06 0x13b425f86090fe6 0x13cc32485130a2a 0x1d3439587e109e7)) (q (w 0x12c281810b0eca 0x211c28846498506 0x12fc53d87f28dc3 0x18f435d86e10962) (w 0x1d3439587e109a6 0x12c281810b0eca 0x1a2a1a4c3490506 0x2cc2b483a908ee))) (q (q (w 0x1fbc38682cd0f8a 0x10ec21f8441087a 0x1fa43f085150a22 0x1d943a687e70fbe) (w 0x12e425a40b38096 0x17ec36280b308ef 0x60432483491636 0x1d943a6872b0fc2)) (q (w 0xa0c02585030216 0xd2623b85148167 0x12c3a684f30e55 0x1aec37044778506) (w 0x1cac3a684d30c7a 0x1d943f082830096 0x29ea25ac5030216 0x12fc3f9833f867e))))) (q (q (q (q (w 0x42c39584b50962 0x12d6141804b0a06 0xb343e2825d00f1 0x10fc22087ef0e1a) (w 0x2c6c1a4860f0872 0x134c31e86bb096a 0x1d3405981ef08ee 0x42c3b287e10e56)) (q (w 0x1e6141804b0a06 0x1452059c2c3168d 0x1c4c2f8410b9666 0x1c7c0e986fe84bb) (w 0x141403c434986aa 0xd56401872880f3 0x2162000c00107ed 0x14442898709087e))) (q (q (w 0x70c0e9872088ef 0x1c040df86fc896b 0xd0445044b5896a 0x13ce120822689a7) (w 0x17ee0f482c3070d 0x192657c8b33187d 0x6fc40587e31089 0xfac5b746e18972)) (q (w 0x1f163088ba71196 0x1f7e2e984cf14ed 0x17fc3e587e30fb1 0x4fc2d287df0dc2) (w 0xd1425c8495037e 0xdec03c87c48b4b 0x16964d785a5068a 0x12e40df87950f35)))) (q (q (q (w 0x2fa2370c37b00f2 0xb8c2cb879b95be 0x184414186e11372 0x1bb23e2c37b00f2) (w 0x182c4a686ed89da 0x2fa451d85830b9a 0x1b842cb84b90a4a 0xa0c3e283210676)) (q (w 0x1e430885a5037e 0x101c0f647c586f6 0xe2c1c482c304fa 0x191c35589548fc7) (w 0x17344a686f30dd6 0x23e23f3c1010c12 0x25c42f68b050aaa 0x1b1435e864710ba))) (q (q (w 0x1f9c27684fb0a22 0x14945f487e30642 0x27f425c81bf027e 0x1f1452785910a36) (w 0x16941bd80790c22 0x11d409a45a5935e 0x270c18c85cb045e 0x180441b47c58682)) (q (w 0x239c1d787e78faa 0x1fc62c586310116 0xa0c3f886e10b2d 0x1e430884b9037e) (w 0x28bc30546e186f6 0xb242e081ed09f6 0x83c1c58389122a 0x163428d87c50fe3)))))) (q (q (q (q (q (w 0x125409f86e10b22 0x1e430885a50682 0x2b0a2d2c9af06f6 0x1b8618e84af0062) (w 0x13b40cd886f08ed 0x172a3e2c4e102c6 0x202e5b688038a82 0x212a2b5c5370ad5)) (q (w 0x12ba29dcb730a76 0x15322a2c31d0a8a 0x14ec2f783150946 0x11bc405856b14ae) (w 0x14ee40183168947 0x2c0a2b5c7c509d5 0x17be0cf819b0116 0x12ba1c2c3851829))) (q (q (w 0x21e425645438a86 0x26341de8a430b86 0x1a40c947c58a56 0x202e1d284d49007) (w 0x80a418c5410a35 0x25ba422c1290262 0x2a7a423c40b07f6 0x8e433a48598116)) (q (w 0xc456c485f9432 0x30fa018c6ef1432 0x218604586ef887e 0x304a435c8170ffa) (w 0x1e6c189886f958a 0x1e43088b4d13fa 0x222c518487186f6 0x2b842c182c50b62)))) (q (q (q (w 0x9ac41a881b1786 0x160c6308a3a9037 0x206c3cd8be90642 0x2d344fe858b10e2) (w 0x1e6e1bd80790c22 0x1e6a40dc46f0dc1 0x245e244198832 0x10644d7479b801a)) (q (w 0x149220cc1bf0b4a 0x106425f883584d6 0x1f7c251831c8833 0x2ae2251cba70a7a) (w 0x14ec2b584e500be 0x13b409880f908de 0x17bc31e86bb0a22 0x3e4435864914aa))) (q (q (w 0x1e430884a3148e 0x1f8c332453b86f6 0x151623785448ccb 0xc6417186110cca) (w 0x1e429d831d0462 0x2adc060453b86f6 0x17c02d8af3091a 0x129c2e482c300ce)) (q (w 0x2114593856b108e 0x2b1423785230a7e 0x19e07c8a470c22 0x1922246c43f0c61) (w 0x3e4189886b00ce 0xcec1bd8079148e 0x19e29d8341068a 0x196414684f30511))))) (q (q (q (q (w 0xfd4362861f0c56 0x22c21f88590a2a 0x1ff407d80fd04c6 0x205c43587cd102a) (w 0x3f60df87890fee 0xf7c29f89f909a9 0x11bc131c4ab095e 0xd1403380fd051b)) (q (w 0xc142958a470a76 0x10642d281bf027e 0x19e1bd80790c22 0x23cc3f187f10db9) (w 0x245207ec46f158a 0x3f460943f59502 0xdec03c851b13fa 0xc4c28d886e81fb))) (q (q (w 0x10642d2813f01fa 0xf7c26a40fd80ce 0x174c20cc4ab095e 0x304c52b846f13f2) (w 0x1e42d2813f0a36 0x19e07e806706f6 0x1f543ec8b3b0e15 0x11bc20c40fd8fba)) (q (w 0xd1429244a793f2 0x12c4465852489ab 0x26bc03384bf09aa 0x13565f6873080cf) (w 0x7f2279c5ff1091 0x7a40c7453b88ce 0x169645784fc8a7f 0x2582033c06716c5)))) (q (q (q (w 0x1c5c0b480811366 0x17c2324c7d70eaa 0x70c32787131602 0x193e13e82d48be3) (w 0x8f2332c5551255 0x9440264713877e 0x48c255831d08d6 0x1ca4300873a809b)) (q (w 0x1cc23c4c0670e63 0x287a033c06713ce 0x232c5208ba90d9e 0x48c40d46cf8686) (w 0x1fc6258804c8fc7 0x2e9c367856318c5 0x20d429286cf8686 0x1fde3c4834315ba))) (q (q (w 0x178c30087e30be9 0x17f425b86fa8beb 0x1a3409187b48df7 0x1fc430e468d82c6) (w 0x110437d868d0f9a 0x1f4c38587cb1622 0x16342fb89fd0bea 0x178456f858b169a)) (q (w 0x18443c4834300ce 0x17863fb837b00f2 0x18441a181230a89 0x201c25b87da8a8b) (w 0x1804609883f0b5a 0xe3c0f5870a8b5b 0x145410f829b054a 0x18ec3e6843f096e))))))) (q (q (q (q (q (q (w 0x16b43ec87d70f96 0xd0c0338a470a8a 0x1fdc1bd80790f12 0x294432445458bc2) (w 0x19c25b8601107e 0x17843fb87890686 0xa9453a45ad9826 0x17d4528870a8beb)) (q (w 0x1f543e68555096e 0x1e241a185ad0fb2 0x16b62a285e10fee 0x12bc2558a890a75) (w 0x1804416846f0a32 0x13438984ac8c93 0x14ea026c123063a 0x1f4c23788c50a32))) (q (q (w 0xb9402684c70c92 0x16b4091841b063a 0x19c14185450b2e 0x1e430887890686) (w 0xe2a026c5e106f6 0xd0c02680678362 0x13cc3ee404d8f12 0x2d8c02689ae8837)) (q (w 0x13ce3328776809b 0xa2228cc1eb133d 0x1d441f7453b911a 0x15161fe85de87df) (w 0x1f2a2cbcb811029 0x2e822d6c7cd0c32 0x23456945e19772 0x177c11c8aee8c33)))) (q (q (q (w 0x199609589e48c93 0x1ed207ec0fd0e51 0x1a36237817d11e6 0x15c0578a6d0ce9) (w 0x1c11e8b2e8e27 0x1f6e0bd8a788f13 0x4bc3c48ae50359 0x1c74042880c8fc7)) (q (w 0x1fde05081ae8fe3 0x24da3fec5011795 0xc1439348178a16 0x206e2858a9a8e4f) (w 0x2f32416c5931121 0x162c2af48358b1e 0x211e0ed8c068abf 0x2ac230cc5050c31))) (q (q (w 0x183c5aa48498b26 0x1d6e3ad874c90d7 0x412437c21b1719 0x7045fd4105842e) (w 0x1f8e28487e290e3 0x225a17ac7fb05e9 0x77436f48778a12 0x206e2ca881a90f3)) (q (w 0x1f1220bcba3082d 0x110421047c58a0e 0x7fe13c81fe911b 0x22463ec8a490e15) (w 0x1c2c193c2a5064d 0x22563ec87d50fba 0x16b43e5869d10fd 0x8ee11d8b9a8b5b))))) (q (q (q (q (w 0x1c5c41f8327106d 0xc9e44a86010a4a 0x7845bf81e30362 0x214446487f809a) (w 0x314a446c70b0f96 0x180438b8807010a 0x118c03183f3111a 0x1aac609849b0bbe)) (q (w 0x4ac28a86bb0d3a 0x2ccc07c81a30342 0x21fc1188a47063a 0x6c4141820f04ce) (w 0xdec03c81e303ba 0x1344a081e116fe 0xeac1f84063935e 0x154c21180450463))) (q (q (w 0x214002817d0dea 0x1f643e586490bea 0x117c4a087d30e16 0x2ccc28a86bb0d3a) (w 0x5f411886f4808b 0x19242a98423006a 0xa6c2fa8085016a 0x85c38b883f100e)) (q (w 0x1145f486010712 0x1b1435d86330d3a 0x291c599845f0a2a 0x6c44a0806310fe) (w 0x26bc1bd807903c6 0x1340f08b7f09a2 0x1cec59d8836806b 0x14943008717107e)))) (q (q (q (w 0x18e5bf8895008b 0x1c2c3ec82a51121 0x1c5c3ba883e816b 0x181c2be80b50c02) (w 0x23fc29288690b9a 0x291c59985150d7e 0x6c401a832100c6 0x2dfc1bd807903c6)) (q (w 0x1c2a01ac04d03c2 0x110437d40638b5a 0x14946098717100e 0x1e5452780630c02) (w 0xdec03c81e30362 0x18e02681e116fe 0xa0c031823b0069 0x1f7a01ac04d03c6))) (q (q (w 0x1340f08035068a 0x15dc4464035935e 0x195a031c7d7016a 0x89c13083930d0e) (w 0xa2c14484010762 0x292404284210846 0x201c2fa82a50ab2 0x18c3008717107e)) (q (w 0x18ac34e85251826 0x2ccc28a86c50d76 0xc14193852b148e 0x2dfa031c37b00f2) (w 0xb245bc40b59346 0x8c619d838a844f 0xe3416a827b1725 0xe2c1a083430692)))))) (q (q (q (q (q (w 0x13401a80b500c6 0x134c5f440638506 0xd4118806311ca 0x2cc1138be880c7) (w 0xd4118804d00c6 0x1b3c2518a4080c7 0xd1413588fb071e 0x26bc308803500c6)) (q (w 0x129a01ac37b00f2 0x1340f0812f0a36 0xd41bd8079135e 0x1340f0812f051a) (w 0xdec03c89af0c22 0x10ac3084063806a 0x3a436c8b4b095e 0xba4003800b01ca))) (q (q (w 0x8ec09783450632 0x2ea205ac1e304d6 0xc7405a86110946 0x784031834504d6) (w 0x4bc1bd80790506 0x2822031c04d006a 0x6b43f18ae50682 0xe9c00740b5825e)) (q (w 0x2cc11383430832 0x217c3898a0901ce 0x15c11880b51436 0x2d609781a9035a) (w 0x15c5048ba50ce9 0x3a609781a9035a 0x19d4113c46f13d1 0x4bc0d481ad00ae)))) (q (q (q (w 0x11cc13187888477 0x4bc05a86110476 0xd1407483430682 0x13401a806301d2) (w 0xd61bd828300f2 0x2d92026c5ff0e15 0x172c27284e105ca 0x1e634f8afa80c7)) (q (w 0x1a8205ac12b1249 0x164c34d4035806a 0x12dc3e740e9846a 0x6d43b5423b8f9a) (w 0x1d3a0dac5f70e22 0x113437e41b38366 0xd43d14261897e 0x177c231891c806b))) (q (q (w 0x68c095849b0522 0x1aac18e80f90342 0x2fa435d82b70452 0x6c459985151826) (w 0x7845bf86a103c6 0x18442ca8941170a 0x26bc01a851b13fa 0x6ac0be8bba8343)) (q (w 0x25040d0838f051e 0x68601a89af0c22 0x78c350804501f9 0x1160d083430642) (w 0xd04022866317d1 0x11601a81a10676 0x8ea07ecb590525 0x209420d84b71032))))) (q (q (q (q (w 0xebc21f897c8343 0x98e3e787cb0347 0x180440381a31041 0x8a45f441a384c6) (w 0x1cc41a18b85063a 0x1f9c0d180f90202 0x27f40d88c1316c6 0x1f72131c7f50a36)) (q (w 0x12dc410428d8476 0xa342928c130c02 0x26bc308859504c6 0xe3a022c045006a) (w 0x2dec5f44263856e 0x8c401a82938cc6 0x78c0314045808a 0x144459984ed03d2))) (q (q (w 0x227435081b10a2a 0x15542e685e70de2 0x14943f3846f14ae 0x18442ca80450a36) (w 0x18e3fa8035135e 0xd403182310525 0x2c3c12f86dc80c7 0xf1c5c287c307c6)) (q (w 0x23cc2558313062a 0x11bc56287fd1096 0x18442ca8a6113fa 0xd4022851b135e) (w 0xd2022c0630962 0xd2022c045181e 0x162022c0451672 0x4a446740638452)))) (q (q (q (w 0xb5619b87a08527 0xba63a687590ec9 0x1c3211ec2510479 0x75c5a141d383a6) (w 0x7543924251963e 0x1f1c0ea8728864f 0xe3e0ed8a788713 0x6c408d82510359)) (q (w 0xe9e04c898e8727 0x10ba04cc09903e5 0x139c25288c508aa 0xec604883fd1792) (w 0x1e842fa83370df9 0xcdc43843c78aaa 0xf1c39c87150ede 0x100631e819e878f))) (q (q (w 0xa8c21f808b0bca 0x106c1d8872e8837 0x1e8419b87370e42 0xec4402442181f2) (w 0x1084414876f0836 0x15f430643c7878e 0x179404084008843 0x12fc15182610dfa)) (q (w 0x1c2439b83b084c3 0x98639082610836 0x3174288847f0d1d 0x217433e86bb10da) (w 0x190431e84450892 0x2262200c19b132e 0x46c16f441b8246 0x1e8419b873085bf)))))))))) (q (q (q (w 0x4bc5bf82850fce 0x1bba224c7a3008a 0x1c341d887e11612 0x1d942aa84bf0bea) (w 0x3e43f487eb0e56 0x3e425f82608763 0x112409a83b1078e 0x3e400587a3008a)) (q (w 0x13ec3d486fe84c3 0x1c3c1fe84e709da 0x13b44e043b18e16 0xf1e27584e708c6) (w 0xff43f384b70345 0x48c60984b7078e 0xe02130c0f904c2 0x23fc42987eb11de))) (q (q (w 0x144c36286bf0d0a 0x2ccc57584e709da 0x234050805b0e0e 0x1682224c045035e) (w 0x27b4609445594ca 0x13b41d588d10a22 0x139c21789af08c6 0x18c41fe80911792)) (q (w 0x115421c843f0762 0xec62aa82a30bea 0x12ac256846f0061 0x12c425b8c130063) (w 0x1d8c7a30762 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,55497418957532510145617503549334413330),(20,1049465169229701263),(24,69521425955105633880883350),(26,12953510062),(33,954875282531164297),(34,136354341593271),(37,14966702233),(38,9664618512),(44,1071953480082833547),(49,8781474434586324050059),(51,12953518113),(57,584369360253537471239447249034),(58,8117342099539577962640),(60,15680196381248863199246),(67,65288746528717261354746001),(76,58034896427094960380248207),(85,8486434611399444652175),(89,106114483216529),(90,932345738918355079),(94,435806883542358030672054009992),(103,465561775529117575319551556915063255744546),(104,282270278373146871828672757766),(107,534854176828936409132123234440),(109,116560246309013),(116,74962256293718160435437736),(126,1071953480082882726),(130,132506117841041),(133,106394327491063442544721952),(155,963870386419859607),(156,963870386017198219),(157,8818512056613516525702),(170,64987511270063823201181838),(183,163425615864559321056148537350),(194,1026941673333424296),(198,14965915678),(208,136355683942489),(209,62263849138233206825549846),(217,702614320642777113),(218,86871888756769),(221,79167052046361),(233,7084198295981418356761),(248,69823805015486530030190735),(252,6491118844266153468700924303376398),(253,194621209395299),(254,91819019944070),(255,1067478468093370536),(256,98416089710726),(257,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,16040878255),(271,106691651544554202632413198),(273,10846928735012546469894),(274,10847144907794660253702),(275,1094496769671291015),(280,106115154485408),(285,117655865073722),(286,1035923583015133318),(287,1121529914052772018),(292,98967590600810),(296,58034896418080613427060769),(299,55617118610871343442477204),(302,810742502202146832),(304,22655840266527977699535929230342107097265586577440),(305,869295894897696928),(307,11678351531),(308,11544125578),(309,16712081601),(311,702640713217089569),(313,824254950418882710),(315,1026919682966642856),(320,963870386016215063),(322,1572928),(326,136353803870266),(329,999917878961954963),(334,1080962878159519856),(342,112736502093620529255030818),(362,299615645461891771488432029721),(363,1080969475564880016),(364,75264635363109006095352008),(367,6752197464743073595422),(368,11289920815357093109778),(371,100067639189650),(372,864778000075071521),(378,7626485626920758319577906935300162),(387,123314123386407213708361757),(401,1022417731935420554),(403,45944568216195854194188321),(408,11806208973589042167833),(412,68623707732133345900019043124610875426),(415,136903694672053),(420,702645114417979425),(423,98967590600800),(424,113643491624268673533354039),(426,1116976276981882938),(430,9150454355355659141272),(438,8154420235271450837128),(444,9150404801458388541468),(450,58337496888945382551404692),(452,864774697848881185),(455,67102135213101559642742929),(456,13909353974072781168672),(457,4503170356300569744093397325193249),(459,136355885244595),(462,14794739153262386675778),(467,8191142586083274047633),(470,9150512902143969075257),(472,21011561668464372767244460099230414827233842044960),(473,12027736546106405347334),(480,8523328107792261324935),(483,549706433878633453079281008662),(492,279803768576604373966018437152),(503,810742502202245148),(506,16376529073),(507,1522279351851835410),(512,741812407827351583786470832701467325308099484462560264214),(515,1933469),(517,122059885224090),(519,111611974123661),(522,55616823422433217888854151),(523,8892402621749917253808),(524,74961592138866218084008086),(525,6752197464743073595478),(526,55617266144289887205113992),(528,16376365165),(530,100949106358957323512569887),(535,936862535504150670),(536,1085495067505451184),(548,185597556991176591468071531786104229738820468816486432),(551,1085492868750647503),(552,1026937277300465809),(553,72846562281873423809978566),(554,34155991763778153507848224),(556,1085492868750647441),(558,8117346603139205382289),(559,131955422773392),(560,1067475718978773158),(563,120960373612683),(564,8191327264458348740758),(571,871584749913088801011032358944),(574,113652751966364216383176756),(578,968391031765778567),(580,14899912858),(582,113257281757265),(587,7600761173241754034209),(601,1099011914909270196),(602,711652313672720417),(606,12987052816778052313120),(608,1121529913180627159),(612,1121521666105114777),(615,9187577548526832779416),(616,136354006220952),(618,133052987965608),(622,8117382631936224346265),(625,16174653557),(633,7464540800160039567491540285898769),(638,125359158263965),(646,1490998),(651,786491),(652,869295894494912657),(653,1884387),(658,2031736),(669,14508844018487257410519054),(671,8117436673482283974801),(673,69823841904471627846181014),(674,7637866378407462453382),(680,71939609680763667063554182),(685,13282160193960348811304),(686,1396214294466838550),(687,1085494517279621265),(693,337599989328659432326158297975522871992342),(694,1117024664621465768),(695,1080992019110232232),(696,74962293209714411527602344),(697,1117024664621220008),(698,194621410746467),(703,269902968788123804504984715298),(706,7084252339176946802719),(707,14765629613),(708,131957301805228),(715,117657945587801),(717,34156139369260888915304480),(718,702614872076328991),(722,14832697501),(723,15906513073),(725,963857191876902935),(730,1116992773347090489),(732,222109201236019),(733,1585388571379499040),(736,16443400371),(744,1675403390463148084),(746,8412544060560386654376),(749,876640),(751,828762946549137542),(752,9003105609685251973279),(759,708163967980821385319555522582),(760,477896845173195353846318374943),(762,34155991763778151293124625),(763,711654512695975969),(765,869295894763380881),(766,100953792088667120976125999),(777,14351864145614343323654),(778,589328980125787104889837568134),(779,14499438098204019736582),(780,87971601719435),(781,14315123789751604543522),(782,3579064710499651502097),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,3449143),(787,34155991687204313848217632),(788,3514655),(789,3547439),(790,1860017436120989718),(791,3318025),(792,1687630),(794,3449113),(795,3514649),(796,3547417),(797,927828388549615631),(798,3383583),(799,1103507265045233832),(802,1116998272918749241),(803,3547423),(804,8523224525001234464906),(805,133605629550773),(806,11142297321521979711530),(807,8855504605810728960144),(808,3187015),(809,8191142586633432547467),(810,411078048925814595148352666896638757109794),(813,3350823),(814,19647258394225192691040270),(815,1080943079298834479),(817,106114617548960),(818,8191178615430451437703),(819,4462511427655165534861947929411616),(820,3055923),(821,71939277558301695017074823),(822,1292586425543950368),(825,3547447),(826,824241204979908742),(827,10551974491763392094230),(828,106115221545129),(829,711649014735487006),(832,828762948696744074),(834,3547457),(836,2028448957264014187361744988487686),(837,30226576963107594317611036),(838,1094492917622554763),(839,14942313105852063088706),(840,1035908187906162790),(841,15052993570294320398402),(842,16309420213),(844,1080944184179867760),(845,74962256325246109491724454),(846,3383631),(847,3481935),(848,96),(850,3187027),(852,10469466140),(853,3383639),(854,3449175),(856,3514711),(858,62871706699349633019265160),(859,702641815480746012),(860,1116972981198831736),(864,279807093454708262015361998880),(865,80273610948714),(868,3383655),(869,3449191),(870,3481959),(872,1121530461996646552),(874,11806425149669892284448),(875,101716839293074),(876,968374535870169230),(877,1693474414291255352),(878,1026919683100868776),(879,87971601817742),(880,569519521387309359251695526038),(881,1801504180029521972),(882,71939609455562242936610982),(884,11806208973589243494429),(886,1697978562063826976),(890,8966144562597096276107),(891,4464634531228745654297),(892,864771402066083904),(898,1950089428668399638),(900,9150512885652569923662),(909,16241639454),(914,684627416971264024),(915,711652309847171095),(920,1245208),(927,106114483200145),(929,133605831123122),(934,864774697848676383),(940,711652310518341665),(941,54408192786748712834834463),(943,24181431311140196295327758),(947,133050705985670),(948,7896026205551489368087),(957,869291496448450713),(959,80273610948666),(961,80273610948704),(963,927821796849270862),(965,14315123807345938333762),(966,130305081319584),(967,125903880405126),(968,23879015370781403396653070),(970,16175128798),(972,711654513232846881),(973,1026919682631073959),(974,34155733428283682287116320),(976,299615645461891771489036132384),(977,1425454),(978,196819561537603),(979,783705507583754289),(981,1080959577744744497),(984,9664159760),(986,1094500068206264470),(988,1855604549021794336),(989,869287647553724561),(992,8855364996965891448886),(993,133606300901577),(994,5030639293109037827459080837816470),(1005,999899733328912531),(1011,1884262),(1016,9150512881256066572303),(1018,1966192),(1019,8191286701271417012363),(1021,206716307021912),(1022,133605160050823),(1025,8117346601489736564875),(1029,1117012018358452376),(1031,117657945710681),(1032,87971601784979),(1035,1085481323139948679),(1037,936862535235526815),(1042,1982560),(1046,1044962122311065775),(1047,8855473044873370263623),(1048,16040878247),(1049,2007221),(1050,1085463728873529489),(1056,1802421),(1058,1022435325195247754),(1059,999886538987937931),(1060,1040432681274704047),(1061,133605160050886),(1062,196819561537571),(1063,125359158403281),(1064,8781650092016033931406),(1066,2629919),(1067,4464580488031405129753),(1068,279803768576604378913216659487),(1069,19647110820264355939139598),(1070,3449209),(1072,279803768576604364068803043350),(1073,1026940026482163865),(1074,3383599),(1075,299615645461932312132019552281),(1076,36574286124865180886564896),(1077,8228076619823022727334),(1078,13872496542763753201752),(1079,8375632554165831827623),(1081,100617260548153),(1082,36573843430029008950460454),(1083,968361891486441614),(1084,106113543676046),(1085,1094496770007425226),(1086,1094475876802936979),(1088,14508844000472858901004302),(1089,101167352135703),(1090,68916963040788673358667911),(1091,105563720646689),(1092,11437526296992653131814),(1093,999917328803635350),(1095,101717040849042),(1097,136905506832562),(1098,5030631862443018974702822054289440),(1101,55314591967526261657600136),(1102,3514721),(1105,120959232483488),(1106,8523422699330979029146),(1107,8781690611216795689130),(1108,29319845722916825407553568),(1109,1445681871819423758),(1110,16175194158),(1111,229),(1112,3383607),(1113,36574286084320138514333728),(1114,19647258430258388293386262),(1115,1876188),(1116,2810143),(1117,26599578080260235488083990),(1118,3088727),(1119,26296202859679909463449626),(1120,7896026205551691227270),(1121,1040432131183337622),(1122,15302631624),(1123,1117010367546597430),(1124,2892119),(1125,136905506881720),(1126,16309330098),(1128,133605092835482),(1129,14899863727),(1130,132504104665263),(1131,136905506963634),(1132,118208238706835),(1134,136905507012824),(1135,8539496118570289373311757392994342),(1138,132504104575136),(1139,26599578080260235488075790),(1140,100616656593031),(1141,1044962120432017583),(1142,1040432130981970062),(1143,1035913683047817277),(1144,13208413754460270542886),(1145,16309330130),(1147,1117025214175502509),(1148,1035914786183626779),(1151,3481969),(1152,1040445877024710791),(1154,8191070527389791625366),(1155,1116998273120780461),(1156,999914579822854282),(1157,8781650092012006416455),(1159,111225344855148633803726895),(1160,2028404384168011861222355525255174),(1161,13872496542762679066649),(1162,16376529068),(1163,87421577379936),(1164,1071952929722843274),(1165,10551893420373096783894),(1167,136354006221005),(1168,13872496542762075086873),(1169,108202661326189092844003375),(1170,932333094467453063),(1172,11806461178466844147744),(1174,1026942774925672648),(1175,14765433011),(1176,958557),(1177,932341341543014542),(1181,282280555201983913344918634514),(1182,1693488158186602552),(1185,1040449725315760270),(1186,1026942225639637192),(1187,8191291231262544814215),(1188,869294795654430866),(1189,1116998273120706712),(1190,13872496542762007986201),(1192,8597223194669492920498),(1195,26599578134303431016529945),(1196,6383294111765882896523),(1197,8191075032088930558091),(1198,12618009843415447429145),(1199,977398780709625990),(1200,12987016787981636993041),(1201,1094496769738989718),(1202,1094498969164882074),(1203,12986944727638752886809),(1204,999917328870744214),(1205,26599578134303431016529942),(1206,1292586425544015904),(1209,1071983718934585510),(1210,999920077649854668),(1212,1085473625216540847),(1213,1544788004408262688),(1214,29319698144468883111936022),(1215,106115221397657),(1217,5821648315285725622554399351242777),(1218,1292586425275514912),(1219,29319698112917294823981070),(1220,8781442908838840983698),(1221,10551803340134145040406),(1224,29319698112943136233275424),(1225,16926990841650492131721238),(1226,26599578134303431016497166),(1227,29319698112917294823981078),(1228,26599578080272879938953242),(1229,133605831123154),(1230,8781650092566125264911),(1232,1035925232752582790),(1234,1855604000876593208),(1236,55616491349509745386070151),(1237,999917878962176135),(1238,1049444827861950624),(1239,242),(1240,70428415494743934782554318),(1244,8486331036855090659496),(1245,10551929453568162258970),(1246,289712427268365160154757873716),(1247,13208413754460270772294),(1250,8781690634858376126599),(1251,1121530463808970968),(1252,136905305268396),(1253,75264635363083714307678358),(1255,36574286156395326617550880),(1256,29319845686895725909377038),(1257,29319698112943135964528654),(1258,11437373169657520209951),(1259,36573843362462369485094944),(1260,8191160601031942029459),(1261,36574286084320138514137113),(1264,1544855626588028984),(1265,2271889873848535090615370251567138),(1266,8191075032088662122631),(1269,8892402614601480544361),(1272,36574286124867380446691360),(1273,1085498367919333552),(1274,8412683683694915084441),(1275,29319845686869884500394006),(1277,133605830860978),(1278,133605830877365),(1280,4464548965583463874585),(1281,14352192925980401221638),(1282,14765629643),(1283,1950157048700657686),(1285,12618036865563303231567),(1286,1540347076943732806),(1287,8191345273908451557514),(1289,136902151168176),(1291,134156593627341),(1292,1089971726278901906),(1296,1094496770006950035),(1297,1949911),(1298,3579060207452397232153),(1301,133605830877331),(1302,16175096030),(1305,127008828539047),(1306,127008828088479),(1308,53199119357155448965939336),(1310,9187573055923261432008),(1311,932332544577454225),(1315,15503966415),(1318,1117022464725639347),(1321,10551929453568162258958),(1322,106115221397649),(1323,134156727894231),(1324,16376291531),(1325,136905506840779),(1326,1585381974309830744),(1327,999920077649633427),(1328,8966117537701804040339),(1329,106115020095641),(1331,12987052816778589241376),(1332,8781650092007912693775),(1333,8781695141206782566535),(1336,1892559),(1337,1949903),(1338,34155991763778151360233489),(1339,16712098012),(1340,8191178615430451511443),(1342,16926990841650492131713038),(1345,8191178615430451503246),(1347,8191327264457945694343),(1349,94018647244934),(1350,123615100291544634567647238),(1352,122105197422654854925770786),(1353,8781442908838572466311),(1354,71939277553795349765021835),(1355,12654903332112488210463),(1356,8892402596457726746766),(1358,1585388571379564576),(1359,34155733468823776722681870),(1360,106114483224721),(1361,36574175471422335722389542),(1362,990879889489027212),(1363,999886538719502471),(1364,8523422699330979070151),(1366,7933036814230610911367),(1367,1026942774925656218),(1371,133605092892873),(1372,98416425255046),(1373,8412715211641354518682),(1374,8781677113613797769358),(1375,1094498968359321746),(1376,69521425950599287017750671),(1378,133605831139506),(1379,1094498968694866066),(1380,16616688737389691836617105506075492358),(1381,1040432681274695830),(1382,8191322753710955905175),(1383,8781438389294415822982),(1384,8191322730618527391891),(1386,87971467575436),(1387,8523422700980582056135),(1390,15369437304),(1391,132504104665261),(1393,1445686270402904102),(1396,71939609680763667063554191),(1397,13557293213),(1398,824246153117778006),(1399,828762947891486858),(1400,1035927976296177703),(1401,8966144562597365088410),(1402,1049465171377447046),(1403,1035947225669755014),(1405,12322888959833724805134),(1406,13577312602188029632529),(1407,12617969311018801094687),(1408,106115020071065),(1409,927828395126538267),(1410,1080950782457413659),(1413,11437373169657520111647),(1414,11843318655411108053024),(1416,98967590600762),(1417,8191142586633432514695),(1418,8191142586633432539271),(1419,71939498793112749145948328),(1420,810742502202261534),(1422,824256600088977543),(1424,1085464278964977830),(1425,8892118868581690892434),(1426,69520872336584250657857686),(1427,124806650757288),(1428,130854300278953),(1429,968374537145409671),(1430,65289410570967669760229511),(1432,833262149740863630),(1433,1080977169931051089),(1434,64986588923848540422348935),(1435,1099011915781652655),(1436,15503966383),(1437,36574175471427282584936465),(1438,1085494518353567920),(1439,131957301805227),(1440,601708380518645410685210747014),(1441,788217355763310608),(1444,12986944725439192760337),(1446,16175194339),(1447,16712098028),(1448,36574175493945280184918033),(1449,1071953480082710663),(1451,12987016787981905813536),(1453,13577348635934797389872),(1454,65289410719586457463455889),(1457,1294366),(1458,914317596245057682),(1459,1121530463272100068),(1461,1117024664621359272),(1462,1121502422369714342),(1464,1117024664621293736),(1467,136349643120727),(1470,91819892498566),(1471,136353804386393),(1473,133606099534002),(1474,106115221545133),(1476,8892199937224012447774),(1477,1071984816164249742),(1480,86871888846983),(1481,87971601817740),(1482,106114214731921),(1483,106114617442449),(1484,122056126210131),(1488,1949855),(1489,132507124932784),(1491,136905507012792),(1493,8191178615430451536019),(1494,1094475325906346131),(1495,4827783005190447963240506927964294),(1496,7084252339176946802713),(1497,8781442908837834277003),(1498,8191178615430451511449),(1499,106115221414045),(1501,6789226074074862731402),(1502,927820695659610193),(1503,1117019159009247337),(1504,4827778040735130712100415426609286),(1507,8412526040113757872262),(1511,68916963067816319242567830),(1512,8818584120807644610764),(1513,1040432681274720431),(1514,589329282504815960585776996486),(1516,8523364137141049614495),(1517,1121521114201645228),(1518,122608969900166),(1519,133605092581515),(1520,810742502202212376),(1523,98967590600763),(1524,12081004712),(1528,8191075032088930541703),(1529,115),(1530,133056342835259),(1531,11806425149670160719904),(1535,16711983320),(1536,8744797145060078903469),(1537,8191142586633432547473),(1538,8781582524825738797191),(1540,8781650092566124830859),(1542,1071953480082833423),(1543,16175055023),(1544,1121529913180356761),(1545,1753174),(1548,1099011914708263090),(1553,9187573048775965868185),(1554,299615645461932311582263738393),(1556,87421510402190),(1558,9003105606936741445811),(1562,101167352037399),(1564,11806461178467179749408),(1566,96718529974000387191210001),(1571,15237406969485557424159),(1574,871584749912597875665628561425),(1575,9187550532425552830630),(1576,26296534923593984359268377),(1578,86441406191725022686732313),(1579,136903694655641),(1583,289712426013869455805281026054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397854,get4 s2397854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b427d88ef1151 0xff442c88048947 0xa8c25184e707e6 0x12ac2378bf4894b) (w 0x129425884b71826 0xa141d887d50ede 0x1e8c02282610892 0x2ed44ad86fc84c3)) (q (w 0x74e0e9872a8763 0x11260d88bb512b6 0x7140ea83b116c5 0x9840d8828503ae) (w 0x1141424261808a 0x3bc0f281568763 0x82c1068be6894b 0x454253c77f0412))) (q (q (w 0x8040fe831a89a7 0xc6c43e89ae8637 0xc8419b873109a6 0x1352269c7a30f42) (w 0x82c106841b0f6a 0xa4c392878f0412 0x12c425b84bf1826 0x2984609429389a6)) (q (w 0x139425184b1096e 0x1a442ff883b08ea 0xa8c13082930faa 0x6a2149c7a30762) (w 0xb7e392867b05be 0x29e438d84fb1441 0x75416f8a790e82 0xa4c0d881cf038a)))) (q (q (q (w 0x304a130c2610762 0xa4e25884b70956 0x1d2408d81c90e55 0x15c0d88173035a) (w 0x128e2c287648763 0x1cb439084010e3d 0x1e8419b87350e46 0x18f43dc84e08803)) (q (w 0x2d8c4b5819b08c6 0x3e420081231826 0x134e3d888948803 0x3064d0823d0181) (w 0x10e420084d3063a 0x1e842fa84550642 0x17c15181630aaa 0x15c0bc817d00a6))) (q (q (w 0x98402287a3050a 0x48c39840538fce 0x12dc25f8c130062 0x129a018c0530962) (w 0x5ec18d405381be 0x39c5c189ae847b 0xc6a0bfc17f01ca 0x14c11e817f02ee)) (q (w 0x1e8c3f387a10642 0x5ec576867480a7 0x37c20d872482ff 0x39c2378766847b) (w 0x12fc609823d0526 0xa140188053096e 0x1c7a018c04504c2 0x1d02029c1730236))))) (q (q (q (q (w 0x14c0d6423d82f2 0x1ada11ec23d00ae 0x1d0218dc17502f6 0x8f418d867b02ee) (w 0x6c40e781c503aa 0x11413082850062 0x68c3f340318fea 0x2dfc60983c707fa)) (q (w 0x6bc36c80f90236 0x11f211ec031013e 0xdfc1c182f7055a 0xc742d983210bd2) (w 0x26fc10e851d1432 0x9862aa884d11e2 0xc6e1e383fd0345 0xaa4298857516b5))) (q (q (w 0x186c32b86c70446 0x185c31083350666 0x1fec43685ed0c26 0x23fc42e87a5109a) (w 0x1aec35f86bd0d92 0xff431844018aaa 0x144421f84ed09ce 0x41c200441b8a2a)) (q (w 0x106c023831b021a 0x11f623789ae8637 0x48c13083ab095e 0xcdc18d8c130e62) (w 0xa0c18285550bda 0x1b2436286850016 0x106c35e885d0d76 0x9861428b630fce)))) (q (q (q (w 0x1cc4091847d0525 0x98425b84bf1826 0x8f60188045047a 0x68a130c46b0b91) (w 0x123428a42938b2a 0x2d8c08681070802 0xa4e14185950526 0x2fa420082b30215)) (q (w 0x68c4fe810d020e 0xc1428d8b63135e 0xa6430a82290506 0xc1460982931312) (w 0x3e4091856a8217 0x2d8c4d7846f0276 0x5f402f86110b2a 0x42a086c23d0062))) (q (q (w 0x5f40868c13096e 0x11c0058045050a 0x8f402e805700be 0x26ba02ec7e70062) (w 0x1f2a085c51b1456 0x42c253410d8bfe 0x7143a0405d80ba 0x139209dc4a3039e)) (q (w 0x75416f41a389f6 0x73c0ea871e847b 0x2c1c983b102e6 0x29e432984a68527) (w 0x1be41c9832685bf 0x6c416f829302f6 0xa140e28b628527 0x11402e829305bf)))))) (q (q (q (q (q (w 0x64a018c7f50062 0xc4292405d85fa 0x64e0ec8bb48063 0x16c2031c2bb00c5) (w 0xf8c0ae42938872 0x30d424e42fd87be 0x17f41d7845b0182 0x1aac42e85eb0642)) (q (w 0x144435d86bd0d3a 0x3063f387a3096e 0x1cc42f784bf12d9 0x1b6407c812316c6) (w 0x18c40608c130f6a 0x173402d805507fa 0x13b427d8af30402 0x23cc27585cb0b8a))) (q (q (w 0x1e8c28d84e50816 0xb445d140c18216 0x2bcc22b8213042e 0x18c42c68453085a) (w 0x1aac24c83ab075e 0x13b427b85110d76 0x10c1f842d189ce 0x160c52640438ad2)) (q (w 0x10c5f4835f1372 0x2d8c0d7811b09a2 0x1abc34f85fd084a 0xebc33384990872) (w 0xfec37a86310796 0x1e8c4fe805b07fa 0xb4426c88b707e6 0x1f9c231846f1826)))) (q (q (q (w 0x146c4b28031008a 0x82c1048be88087 0x11bc60984b70086 0x27f4018810b0182) (w 0xc4607851b135e 0x306227842c8087 0x5fa168c2fd0791 0x13820bfc49502fa)) (q (w 0x1264288846309da 0x190431e86ad0d76 0x5f45b1808b033a 0xebc253816300be) (w 0xc42c687e70c62 0x304c30884b70086 0x39c2e5431b8f46 0x66c5b140e781ca))) (q (q (w 0xc9e28886c50c8e 0x48c19384bf0e61 0x13b427b8bcf01f2 0x23cc100805f09c2) (w 0xc6c2378ac502fe 0x26bc28d80e702c6 0x10e0188c0f0086 0x48e0eb81d50df9)) (q (w 0x6c4224811b12b6 0x5fc11e86f882ff 0x6c40cb8a790352 0x73c0ea805282ff) (w 0x6c402b83b1035a 0x8f60e786b680a7 0x5fc02986f902ea 0x10c16f81b10fb6))))) (q (q (q (q (w 0x7343864043808a 0x1fa2029c26f0e92 0x30220bfc76d038a 0x2462137c58d08ae) (w 0xb7e11980a90b2a 0x98218dc17d0fed 0xfec27042618bae 0xc7c08d835e864f)) (q (w 0x8240fe82010bbe 0xa8c4554393841a 0xc9c4ba43b18daa 0xf2e3938768864f) (w 0x1bfa200c12d13c9 0x249220dc1c703a2 0x240410144498232 0x82434d44578a36))) (q (q (w 0x2404101890103fa 0x123656b884a88b7 0x3da06ec0dd01e9 0x57e0ac815f0602) (w 0xc0601580270959 0x12d439981bb0ed5 0x20840e287ec8377 0x12b60eb87168947)) (q (w 0x1cea25ac4a30ee1 0x2ae2268c7ed03aa 0x12b441044d3825a 0x1ccc0e88710895b) (w 0x38436b41238246 0xb665ff82d889ab 0x2c9c131c35304c5 0x14760f38b010cc6)))) (q (q (q (w 0x20821ddc3bb1109 0x6dc3b544d189a2 0x4ee09d87e50e9e 0x186a0dbc2c10abd) (w 0x74c3f245318666 0x2e5c0dd41d38246 0x7a45cb45598362 0x125e24b87e083d3)) (q (w 0x15a62b889ad0b61 0x1c922b5c2371525 0x8b46274571908e 0x3fc48d45758b26) (w 0x16b619588de8b0b 0x1ffa2efc6350cfd 0x2640d74497892e 0xf2c3b040998352))) (q (q (w 0x22c47342818502 0x179645c849e8797 0xa659080290529 0x67a2f4c083033d) (w 0xe9c3d145ef8102 0x185603d885a8bfb 0x2a1a319c8550339 0x108a32bc5070262)) (q (w 0x2c341c146678116 0x1b2612182868d0f 0x120624080c90d11 0x177e36a85df0281) (w 0x13c01082431591 0x6741458289019a 0xbcc323862b033e 0x13e36486548043))))))) (q (q (q (q (q (q (w 0x1a141c180210701 0x504064819a8043 0x18ac0fc40c981f6 0x2e40ca40cd8d0a) (w 0x3ee0058bb28173 0x7e6320885d0db5 0x11fc17c84451379 0x17ac28a85110aae)) (q (w 0x1a0c42e889d0bda 0xcdc36a85df0cfe 0xa2e21f89d28487 0x1afc47f8421121d) (w 0xb8217cc43f0a2a 0x6a2170c5d10cd2 0x1aac24d442183c2 0xc62222c6eb08c6))) (q (q (w 0x5a445f4557867a 0x340048bc08bbf 0x140518bae8cab 0x1e8a051c26704d2) (w 0x26c42f94267905a 0x1a262c089748cd3 0x2abc1f981630f21 0x1ba43a746c989c2)) (q (w 0x1812367c7e50f9e 0x12e41e346898d12 0x1b66114886a8daf 0x15221d6c3ad0fc1) (w 0x183c34d81f11716 0x19e61a0867883e3 0x1b6e01d811f1135 0x1bbe2b0858b0b5d)))) (q (q (q (w 0x232a015c02b0789 0xfe455446fb8992 0x10ce2288433086a 0x2bf237ec43f0a29) (w 0x8544e447078aa6 0x91e12389e28e1b 0xa5c2a583dd0055 0x163c2b0822d0dde)) (q (w 0xf7603d819c8057 0x126423d85b70ba1 0x12e428a447b8dce 0x15862ff87ac8a97) (w 0x12641cd84650035 0x180434e86ab0672 0x6e1d785150d76 0xdfc15382ab0a61))) (q (q (w 0x112c3c542a78702 0x2d942724339888e 0xcac3e3439b89c2 0x82416944478fba) (w 0x1d343f242098416 0xa1e15182868897 0x15ba01bc245006d 0x9fc305424587d6)) (q (w 0x14ec1b2865c87d7 0x14c6319838088cb 0x22c232836306d6 0x16de02880768adf) (w 0x17fe01f80c3018a 0x1ad22b7c2a30add 0x25ec24d46338812 0x1b9e01e815c8d6b))))) (q (q (q (q (w 0x25121ddc39f0775 0xfb60ab815b07da 0x2572377c5cd13e1 0x2ec05c47138d56) (w 0x2ee0f580c48173 0x179608785e514a5 0x1b7220bc84f082d 0x6fc1e546dd856a)) (q (w 0x6f422543cb875e 0xba617487330ed6 0x4d602585010269 0x208a0bfc17f1039) (w 0x181a225cb33177a 0x2e142ea47279066 0x1cde3078a228e5b 0x1d0639683210ddd))) (q (q (w 0x2dfc3a085050ab1 0x1c9c39683430e6e 0x19e4303860b09da 0x135c2e24559915e) (w 0x8a41a0886a8e5b 0x2d445f04341856e 0xaf41a1829d04ba 0x2c5c2ea829b057e)) (q (w 0x1a544d7429d8c1e 0xa7419d88d50d2b 0x1564293857d0cf2 0x180c07a8802853b) (w 0x3ec4d785c70e86 0x7b428d82150016 0xac413c8295034a 0x2b207ac6630c1e)))) (q (q (q (w 0xa540d280f50a06 0x198c30782b104f2 0x1a64612878681eb 0x23c08586910e4a) (w 0x8cc14a80f5013a 0xc841a181b10622 0x11842c18c0104f2 0xa745c286630562)) (q (w 0x23e292860f0ab2 0x51204ec2e30aad 0xd145c240f58c72 0xd3a07dc6a1011e) (w 0x209407d86790c96 0xbfc4e5808e8217 0xcec085831912f2 0x696047810a828b))) (q (q (w 0x1774250814d0da1 0x51419d81a5067e 0xd042ea41458462 0x23c2f1834515ba) (w 0xd40a2810b01f6 0x23e2218422806b 0x3ee25c81030939 0x3f201ac0350089)) (q (w 0x10d2085cb170452 0x1daa0a2c4370812 0x53641187a71102 0x12ba0d2c5d307e9) (w 0x4a61de84730252 0x21b20f6c8310c21 0x2b8c36a4229896e 0x9e61cb86088463)))))) (q (q (q (q (q (w 0x144214ec8d31211 0xebc50642ff896e 0x5040c3837e8677 0x3062c680c0830f) (w 0x4d627385050269 0x304a0ffc52703fd 0xcfe33e86ab0936 0x9ac129853d0489)) (q (w 0xd145b688cb174e 0x9162828ba1008a 0x14144d781ed11ad 0x172c222894c84a7) (w 0x17842a083418b9a 0x75412144099742 0x1f243e887d90f9e 0x304c07c84088887))) (q (q (w 0xa1419b812f16fe 0xc6408d8731048a 0x26bc18b82530a4a 0xd061a085c68813) (w 0x2dfc19b84090a36 0x304c39882530a4a 0xc6407c812f0236 0x26bc1228285062e)) (q (w 0xd7c0f689fa8633 0x26bc1228505049e 0x102609f85e30632 0x120c2e882ad048d) (w 0x5041988371055b 0x1e4c268837f0706 0xa144d785b30fae 0xab2198c3cd027e)))) (q (q (q (w 0xe0c0a0827105ee 0x256c38542ad86fe 0x1df415681b103a2 0x1fec2f683310c02) (w 0x1a1431c86eb0bd6 0x26bc2d986b30d56 0xf340be82850a0a 0x110c4f8851683a3)) (q (w 0x2ce40d587a30362 0x1734276805b0f2a 0x118c2e484e509d6 0x5f437a81d10936) (w 0x14142d985230406 0x4ac18c8321050a 0xc7c0978c13024a 0x14ac4d782450812))) (q (q (w 0x4bc60983410a36 0xc844d78409063e 0x2bac0f941d18632 0x6bc0d4805b011a) (w 0x11d411c832316fa 0x17644fd85c90a36 0x141418f824f06be 0x7ce18c89af048a)) (q (w 0x3e40978b7f03a1 0x4fe2f1813f03e6 0x304c25b85170519 0x26ac33a41d18bc6) (w 0x744346846f14c2 0x46c28289af0962 0x11bc2a1851a83e7 0x28d428d42ad958a))))) (q (q (q (q (w 0x171a191c9af0b96 0x1bac2f585cd03da 0xc6419085050d56 0x1cc408d831f03e6) (w 0x208a0f6c9af027e 0x171c2e689f10f2a 0x139c1d884ed1466 0x6a403d805b0362)) (q (w 0x1e8c5be8393035e 0x91428282350472 0xc7c10e85e30642 0x3043d542398236) (w 0x1a1411984df0706 0x7f40d781b103be 0xc6c0558b250de6 0xebc2e686310bd6))) (q (q (w 0x8e428d87e70b8e 0x11b40f684990756 0x304c191846308ea 0x2fa410b81f3055a) (w 0xd1c08d833d063e 0xa14282813f0e62 0xc6419089af048a 0x4fe4b386ce8157)) (q (w 0x4fc0d8895b0835 0xcfc24d86ab0d76 0x23741018c130962 0x136c27d80f90256) (w 0x118c23a846f09da 0x1724304831f0a6e 0x94c39886110a36 0x14941a588d70ba6)))) (q (q (q (w 0xa1418c83210156 0x2ae4d78505048a 0x1df409fc7c902dd 0x1240d7c0150306) (w 0x3240a1814106ca 0x191c31c837f033e 0x25ac24d86b30d0a 0x5ba0f6c101037a)) (q (w 0x12400a81830efa 0x3240a1814106ca 0x191c31c819b033e 0x14942f588b30de6) (w 0xe542e485cd0ba6 0x26bc08081ed08c6 0x560558b63037a 0x6ba0c1c5010831))) (q (q (w 0x50c0a0804706ca 0x3e4422819b033e 0x191c31c80c90306 0x14942f588b30de6) (w 0x9842e485cd0ba6 0x546098ac508de 0x2d8c4d78285037a 0x60e19087310156)) (q (w 0xc9a0d7c3450069 0x80c1de83b9118a 0x1ff442585230a36 0x2b14237850114c2) (w 0x2d9c28d41f3935e 0x235c2e988dd17fe 0x60c25881f316fe 0x146a0c1c9af035e)))))))) (q (q (q (q (q (q (q (w 0x6be5d388d712a2 0x520fec183135e 0x304c5bf8015866e 0xd414285250e62) (w 0x1b543fa423983fa 0xe0c14d88490f46 0x17342f586f30d0a 0x7cc28d85c90962)) (q (w 0xcdc11c8ac508de 0x149401a8285037a 0x2ac5b189af03fa 0x28b20fec1830e62) (w 0x546098ac50a02 0x5639881fd135e 0x8e625881f316fd 0x8e400a80350509))) (q (q (w 0x60c0fe823f0a4a 0xd2c0d74015935e 0x17220c1c015135e 0x12a0d7c5d708da) (w 0x28cc18b41fd97a6 0x8e628d801503fa 0xa1425181c50bb5 0x9163d8870a847f)) (q (w 0x148c46285870751 0x12c40f981d084a7 0x91a0f9c1830a4a 0x17b436a82f70f2e) (w 0x21743d1838306fe 0x1b1435e88c30d0a 0x304c1e3851101f2 0x11bc26d84d909da)))) (q (q (q (w 0x14842e685c90c12 0x1e540f9826d0a56 0x1a8412983cd0a36 0xcf45f48b63047e) (w 0x541a18285068e 0x14940d782390642 0x9b64d780ab0306 0x16441da83dd0869)) (q (w 0x16f4272897502c6 0x13b421c860903f2 0xe7c13689f110d2 0xd0c350823f04a6) (w 0x2d8c0c185250642 0xcf45f481f30156 0x146c11c8015068e 0xa620f9c9af035e))) (q (q (w 0x164132829b0c2a 0x2c7407c81150416 0x183c02582351186 0xa145f4823f03e6) (w 0xc841a18347067a 0x2ac5b1851b0472 0xad42d741f3802a 0x1fd42a98063178e)) (q (w 0x179c34083170872 0x1bac19085150dfa 0x173435589e10d76 0x135c30785c70a52) (w 0x14940e886a10b96 0x12c58e8ac50306 0x27f42818631002a 0x1f9a031c9af03e6))))) (q (q (q (q (w 0x126407c83af1186 0x74431880630936 0x149400a804b0a06 0x304c2e584630306) (w 0x18e4d781f3158a 0x2c7446180430d41 0x7e60c18525002a 0x1fd42a9858b0a8d)) (q (w 0x1aec37586fd0bce 0x94e2c187f48473 0x1bcc342860b0daa 0xc841a385eb17d2) (w 0xa142e689fd1106 0x3e40e881f90f46 0x2b1429280150b8e 0x18c02289af03e6))) (q (q (w 0x21cc4f840458306 0x1a840e8804509da 0x1734562852501f2 0x60c4d781f30b8e) (w 0x1bac43985ea808b 0x14940e8849b0d56 0x172c23185c70b9a 0x26bc0f98ac51826)) (q (w 0x67a0fcc0450306 0x58c32388a5133a 0x126c4b585910d66 0x149435081d10086) (w 0x99a136c11f1826 0x8e448d83c507c2 0x126c35986ab0c8e 0x18c435081d10086)))) (q (q (q (w 0x47c609852504da 0x1a840e886b48473 0x8e421c82679826 0x2d8c031804503f2) (w 0x60c29280150156 0x14a42e68ac5035e 0x7cc2e584630b8e 0xd411f4015935e)) (q (w 0x2ac5b18183002a 0x11653b89ae802b 0x1842031c1af135d 0x35c39840ab8b46) (w 0x228c142890703aa 0x311a06bc1b11726 0x25d4375818388c6 0x91419084510bd6))) (q (q (w 0x2d8c11f81c3070e 0x2ac2c4827f01ae 0x12dc30485cd0bb2 0xf941f48ab71826) (w 0x26bc20985a70752 0x1494350850d0362 0x129a055c60b116e 0x6be55380d78c32)) (q (w 0x5402280630155 0x7ce35487468157 0x7243988811035d 0x6e45b181cd048a) (w 0x13ec05541af8362 0x2ae35081af03e6 0x1cc41228b970095 0x7e611f81bf0386)))))) (q (q (q (q (q (w 0x1a84055850516c6 0x7e435040ab8362 0x7e60d8850516c6 0x17ec05d81510329) (w 0x1eec5f482c304fe 0x26bc30586090bb2 0x28fc1ff423989f6 0x822037c06f00ca)) (q (w 0xae41668093011a 0xfc03780c5017e 0x2bac22e84dd17d2 0x8e411f8b6302ea) (w 0x13ec4d78a210362 0xfe0fc81af03e6 0x5d403a81490351 0xa145b18bb71146))) (q (q (w 0xfc12281d70386 0x6bc0f984fb0362 0xc0c1ae403f83f2 0x2d8c5db860914ee) (w 0x1cc40ea81bf050a 0x6bc0f984fb007e 0x1a840fc81b1135e 0x1f6a01fc0150156)) (q (w 0x140c13740758a0a 0x75e280887a8157 0x114a104c5d30b89 0x165454a42398b1a) (w 0x9b6281831a847f 0x15aa0b8c171071d 0x119c193426f8b26 0xad65d18416855b)))) (q (q (q (w 0xa2166c5910f89 0x147c12340298b1e 0xae15d802a848f 0x61a17bc59108b5) (w 0x12fc1214187838e 0x10e2f180428487 0x14c218bc3a30775 0xeca18cc0810542)) (q (w 0x14b4112855b10c2 0x19441fb80d5061e 0x1e2c32d86d30d4e 0x11e4183868f073a) (w 0x3561e8851109e2 0xc6e1a9834d0011 0x27542f5801d18bd 0x294a00ec0491616))) (q (q (w 0xea20b7c16f0092 0x32c170431f876e 0x50418582f10906 0x12ec081832f1242) (w 0x1bac35986730c72 0x12dc1e342e18d56 0x14140ba89048647 0x182454e86a0864f)) (q (w 0xcfe2f585cd0663 0x1c07b815d0962 0x1bc20743418232 0x13ec0ec8aeb0322) (w 0x83c1a0806f82ea 0x19fc341885d113a 0x149414d82550706 0x1be107806e8683))))) (q (q (q (q (w 0x1a0c318889d1691 0x9140198c3d014e 0x247c26685ff07be 0x83c29281190d42) (w 0x93c2828b150f46 0x1332053c4b1082a 0xfc0ac80a707ca 0x18c08c80150a1a)) (q (w 0x2941158290814f 0x217444e833e8457 0x1e8c61e867f0d06 0x77c0e882450456) (w 0xd0403780f7014e 0x1401f820f04d2 0x14941958063000e 0x94a037c0150a1a))) (q (q (w 0x247c44e807312c2 0x3dc61e815d0d06 0x76435081d1048a 0x464003800503be) (w 0x2e4a039c2830a4a 0x55c07b84fb07d6 0x1ce08c800700e6 0x23dc1d78aa30fe9)) (q (w 0x87411b86310fce 0xbf41f280331036 0x3dc0e8815d099a 0x1c24a80a5064e) (w 0x17aa053c5250232 0x77c25882d709c6 0x2e4a0aec15702ba 0x21740ae80f703b2)))) (q (q (q (w 0xa6c13d83830cfe 0x2fa405387a300e6 0x125401f806f06b6 0x18c08c800706f6) (w 0x5428685250656 0x1a844b087f480df 0x23142f585cd142e 0x1a0c44e867f10ba)) (q (w 0xabc59187f480e7 0x1cc61e83830f46 0x9145f482170752 0x8c01e80390076) (w 0x18c003803f00de 0x74400a850d0656 0x1832011c4950a4a 0x86446289af0bb2))) (q (q (w 0x1f9c480863080df 0x2622039c7a105f2 0x1e8c1d38b3705b6 0x103427386a100e6) (w 0x285c3fa806f0826 0x141401f88c50752 0xcac08c800706f6 0x86410880150a1a)) (q (w 0x85413489af0bb2 0xebc123406f800a 0x12642f683770efa 0x21741bf83830dd2) (w 0x1aec35e86850d56 0x2bac0f983310d8a 0x166440b863107fe 0x12540e880050b12))))))) (q (q (q (q (q (q (w 0x26bc2ec82eb042a 0x16e2039c3cd073e 0x1cc39340a78d1e 0x17642e4846300de) (w 0x18c19581d10046 0x125401f89af0a4a 0x115a011c0150a1a 0x1bf428a86310872)) (q (w 0x1436a8683113a 0x132c4e34063800e 0x3042037c5d3147a 0x1e8c01f80630642) (w 0x1bc3fa85051672 0x174c2e488d70a36 0x2372031c9af119a 0x18c037c4b116ce))) (q (q (w 0x174c466851b0d42 0x8e4d7802311ae 0x18e35586bb0661 0x143439884b912ba) (w 0x1a844d784630ba6 0xfc4d785d30b92 0x7ca039c0150046 0x18e4272818702ea)) (q (w 0x1bcc23184ed0d0a 0x14144a686f713e2 0xc2a08cc3290206 0x1a14339837f06c2) (w 0x118c24d86b305c2 0x1a8408c85cd0b92 0xca4039852516fe 0x16cc01187310206)))) (q (q (q (w 0x143424a803f135e 0x1f243474023802a 0x100c23f83d5040e 0x7d4120836105de) (w 0x14443fd85eb0bda 0x1aec375830d0616 0x126c35986ab0ce6 0x9c425b849504ce)) (q (w 0x466501861a80e7 0x1b0a0aec77d0efe 0x57430087930232 0xa7c2fe82448233) (w 0x69a0aec5050556 0x5e40ec8aeb00b6 0xdbc1ba877f03e6 0x18043e841878a0a))) (q (q (w 0x1cc1c141d99056 0x126c359868506fe 0x1f22039c4b70656 0x26f210cc7f90c02) (w 0x14541e7840308fe 0x227424c85eb0a22 0x19fc34186ab10ba 0x462115c4b70cfa)) (q (w 0xdfc1c1827102ba 0x7644d785b30456 0x11c10141198432 0x1f9c349854d0c42) (w 0xeac1e785530806 0x144428a821d0a5a 0x227418484990bda 0xbc445886ab10ba))))) (q (q (q (q (w 0x19f433f86830b9e 0x8140c3837f1166 0x42408887310232 0x11d403980f90206) (w 0x8640ec89af08c6 0x1dfa023c4b70656 0x5d40bd81f306e6 0x27c427682ad09ca)) (q (w 0x11c2e485cd1166 0x141401f89af096e 0x1434292832b0046 0xf1a023c6a1002a) (w 0x1a84398810314b6 0x158c46e84b10992 0x80c0be86f5073e 0x23342e4851b08ea))) (q (q (w 0x8c02388d70ba6 0x54286803f135e 0xf5405340238a0a 0x1bdc2f6830b08fe) (w 0x100c0228525065e 0x1bac288851509da 0x1acc35586730d76 0x8640ec803f12ba)) (q (w 0x12e400a850d0206 0xf4c065893a808f 0x50c0a0830b01f6 0x1bac31c86730d56) (w 0x17ac20184790de6 0xcbc2e6886913e2 0x26bc2d985250b92 0x40c10c81d9007e)))) (q (q (q (w 0x118c25c80150a1a 0x11c2318893014f 0x23346114047935e 0x32e4d78357008a) (w 0x11c39881e10715 0x181a07dc023050a 0x27c45f485cd0f1a 0x3ec1908353069a)) (q (w 0x12dc0f0803f09da 0x11c39880cb0a4a 0x2fa207dc023050a 0xe2c084c353069a) (w 0xa140f080fb1146 0x1a8402387310046 0xda433989d48047 0x2bfc4ab86b305c2))) (q (q (w 0xfc4d785b3014e 0x8c5b180150a1a 0x1bbc1fa40478bc6 0x228c472838d09da) (w 0xfc02387310212 0xe3207dc3210d42 0x4264d7826b034a 0x42429284b701f5)) (q (w 0x13641e340fb8d42 0x26bc2e4860909b6 0x133a084c4b7007e 0x26bc2e980450196) (w 0x11e19780468197 0x27c207dc0fb0715 0x30640844111896e 0x26bc29281110b9a)))))) (q (q (q (q (q (w 0x8c5b1810f007e 0x1a8427680150a1a 0x135c36b41098642 0x172439884db09b2) (w 0x26bc08485d306ae 0x8c5b1810f007e 0x42635080150a1a 0x91429680810449)) (q (w 0x7ac32c830f0bce 0x1cc430f80d10b9a 0x7c192832d0b92 0x743be8463014e) (w 0x2bfc24e816702ca 0x21744dd8a531316 0x1af432386730d56 0x12dc28886c50d76))) (q (q (w 0x7cc08480cb0a4a 0x16cc27684fb0d42 0x3ec24a803f135e 0x8c5b1810f0432) (w 0x139200ec0150a1a 0x17a40b186310a06 0x352053c10f1376 0x1a942f5824b0002)) (q (w 0x144428a84ef0672 0x1aec2f38aff093a 0x18f442e86250d5a 0x9140f980a70c82) (w 0x26bc2d981eb03ce 0x12dc087821903b2 0x54023850c8003 0x740228525096e)))) (q (q (q (w 0x13bc3098338808f 0x294c288851500fe 0x1aac3be86470d76 0x5a40b381650d66) (w 0x29e087896b0936 0x118c2e485cd0001 0x79c12281f3014e 0x12dc023873103d6)) (q (w 0x143407d803f135e 0x2d8c10c81d9002a 0x7402285250046 0x12ec0f640018d42) (w 0x118c03986a0803b 0x8c5b1810f007e 0x414280150a1a 0x1ce24a81d0808f))) (q (q (w 0x7c0fa82ef1221 0x9c412080d30092 0xc341858aff093a 0x1aac1c189bb14a6) (w 0x1bac34286470ce6 0x1cc45985eb0de6 0xcac02385c90b9a 0x8640ec803f135e)) (q (w 0x2d8c0878001050a 0x600a850d0046 0x174c08780630935 0x146c231806f135e) (w 0x235c2e988cd0b92 0x14345b180010a4a 0x8c01f8015135e 0x8e28188d28003))))) (q (q (q (q (w 0x97a023c60f17a1 0xf0c10140638076 0xfec06f820280df 0xee42468aaf125a) (w 0x1ff442584ab0a36 0x984280846f158a 0x26bc0008c13119a 0x32e14d8c0c814f)) (q (w 0x1ed4257817b00dd 0x1be23785010d1a 0x11bc0eb8a05008d 0x1cc419789f0808f) (w 0x13b427b88630d42 0x17342868611008e 0x29c2e4851b0962 0xfc280846f158a))) (q (q (w 0x540008c13119a 0x224c2924015935e 0x26bc0008c1308de 0x284c01a4015802a) (w 0xd40d289ae807f 0xd601a826b007e 0x1f3a01fc4d50b91 0x6cc39940478712)) (q (w 0xcdc3ee40a78f32 0x79c33140d58e52 0x1c00580ac81bf 0x3ee22387ac815b) (w 0x2cea084c33710cd 0x45c2524119865e 0x596157868682bb 0x1cbc406870905a9)))) (q (q (q (w 0x1b920b3c8051012 0x83c307851b10de 0x69615d86dc830f 0x222419588b11349) (w 0x7b60ed86648367 0x8160be817b0df1 0x592112c82f1011 0xcec2e24165889a)) (q (w 0x2cf45a687cb0faa 0x1ba414d82b50862 0x1aec34286ab0706 0x7544b381f30d8a) (w 0x1a843988c1309f6 0x213c26584c5050a 0x9ac46e83210962 0x13b44d78ba70ba6))) (q (q (w 0x2312115c5670746 0x9061158237915e 0x5943d18b430521 0xb9418882850daa) (w 0x4042868b63006a 0x1a14355849b12ba 0x12e44b386c50d76 0x2f3a0b2c321002a)) (q (w 0x13540b28c1308de 0x1fd400a83a309da 0xe7c59f85d307ea 0x7cc0d78241046e) (w 0x5964d78b4f0d42 0x174c5d387c3099d 0xa940598244848f 0x1e742cf8b63050a))))))))) (q (q (q (q (q (q (q (q (w 0x18c43d1843f18aa 0x2d3c2be8a711672 0x1afc32388ff135e 0x146c60989670d8a) (w 0x5942318209179e 0x1cc4123832109aa 0x16243fa83a309da 0x5411b839f0482)) (q (w 0x2d3c35081f3035e 0x146c1044165935e 0x2374173856308ea 0x59426586fb0696) (w 0xe7c12080150e1a 0x13ec4d782370746 0x5428d8c2c82cb 0x72c38841af935e))) (q (q (w 0x14e029874f0fca 0x72e3f7843f0fc1 0x1b142d587050f59 0x2d5c19084cb0622) (w 0x1f645d388dd0a9e 0x1f3c11585630c62 0x8dc281850505ba 0x183c27681f9002a)) (q (w 0x9064d781650a02 0x1f541d785030f95 0x140460983ab0482 0x10fc3ec424182ca) (w 0xd2c2b181ae848f 0x132c37d88dd18ae 0x1f6421f8a250e52 0x1f3c11587cb0ec6)))) (q (q (q (w 0x13dc11b85030a0a 0x5942808c130482 0x6be4d785d30fa6 0x27dc26481010e61) (w 0x158c21f816911ba 0x2d8c410883f03e6 0x8ac0fc851b0c62 0x13dc11b85030a0a)) (q (w 0x174c396852309f6 0x5942808c1309da 0x29dc0d78601135e 0x23245054165935e) (w 0xaec36c41af8dfa 0x12dc3fe8c128457 0x1e643b542418962 0x11cc0948b828497))) (q (q (w 0x210a094c50105ca 0x93e3f687bf1252 0x52129c5b70185 0xdcc3f0425f85ba) (w 0xd41ae42618e96 0x9ec05f82d684cf 0x9ee025819284e3 0xa4600385011681)) (q (w 0x140423584c30955 0x1ccc0e7872a854b 0x71c3a742ab8e3e 0x20c03c8642838f) (w 0x120203cc5e90882 0x44c54542b587ae 0xe9c6018835162a 0xb5650b8a0e8227))))) (q (q (q (q (w 0x1b7a113c501044d 0xb6e0ba850517e2 0xba2170c59114d5 0xbae01a81b1016a) (w 0xc72177c5911389 0x10bc01782f1928e 0x61645b818485f3 0xd40d880b5110d)) (q (w 0xbe401382f085fb 0x20f4533881e85e3 0x123c18f42f99026 0x1b6c0438033123e) (w 0x9c41698213049a 0x25c01c811f0186 0x9c33540c3806a 0x11443198aac84e3))) (q (q (w 0x25c1df8507110a 0xd4332817f0072 0x47c24285070362 0xc4619e841c85a7) (w 0x3cc0ac848b0171 0x28e403680bf08a2 0x3cc1db84cc8173 0x8bc36d80870066)) (q (w 0x5fc18880b90012 0xe416980b50276 0xd40d882fd012e 0x82019c11f02ca) (w 0xd940fb87d10f92 0x67431588a90512 0x21e28886c50c8e 0x2d61b583630631)))) (q (q (q (w 0xb5a05cc5951809 0x1f9a04bc0970152 0x1fd429281d10f42 0x2fe00282de8153) (w 0xbfc3ee84650eed 0x3ce1448661113a 0x1c743ee80b50eed 0x21c1b18762816b)) (q (w 0x3cc05a84b71152 0x84c10b8be8810f 0x3ce2c68a72816b 0x2bcc1d484df1335) (w 0xb8c4748be882ff 0x2dfa109c9af002a 0x17b4144c4b10cae 0x6f436a867f10ba))) (q (q (w 0x2d8c1098731066e 0x142a9825b15de 0x5942928035050a 0x2fa411780f30fea) (w 0x84e4d7801505c6 0x1e82144c1650511 0x1cc419b828905d6 0x5942928035050a)) (q (w 0x18a169c0f30fea 0xb843f382d3068e 0x8bc05c87a30426 0x26bc00a82e317d2) (w 0xb4c49987a280c7 0x25c17087e711d2 0x9a45f4806304b2 0xb8c0798005006a)))))) (q (q (q (q (q (w 0xe42031c9af002a 0x154c5b185ed037a 0xb4c3f382e10c92 0x252c3988289066e) (w 0xd41428007000a 0x3cc3fa81650a4a 0x25e05f87a300c6 0x1b9c30484fb01ed)) (q (w 0x2e61d0811f000e 0xc84313844d0d41 0x9145b181c10172 0x2dac5b884570b7e) (w 0xbbc1e085530ae6 0xb8c003800505c2 0xa8c031820f02ca 0xd414280bf0f46))) (q (q (w 0x3cc4d780150fea 0xf41f840b9812e 0xcc05441bd876e 0x1e8c01a82850cae) (w 0x3cc05c8097017e 0xcc3d041c182ca 0xc840e083210962 0xd414280bf0f46)) (q (w 0x149405c87e7012e 0x70607987f502ca 0x10e435081d108a9 0x84e3fa82850546) (w 0x6f417883f902fd 0x140c01a86570426 0x15b428d80bf0f46 0x2e43f38555041e)))) (q (q (q (w 0x3cc3fa81650a4a 0x85c04b80330382 0x17120bfc9af00c6 0x1bb427241bd94b2) (w 0x6f42e683970452 0x30c0ef81e51722 0x1a8460985f5048a 0x140c17883f910c6)) (q (w 0x1f9c2aa80bf0f46 0x3cc3fa81650a4a 0x85c04b80330382 0x5fc258801500c6) (w 0x18e05c851b135e 0x18c21c84550d41 0x1554019817f0962 0xa8c04b80b90fce))) (q (q (w 0x14943fa80bf0f46 0x3cc0b28035050a 0x18e15184548067 0x5204bc80f13b5) (w 0x2e601984a705ca 0x26ba05fc89d05fd 0x9e400a40b98172 0xff4281816509c2)) (q (w 0x1eac0438c128187 0x24405082cd0f46 0x2144060823f00f6 0x73c0218591076a) (w 0x231427d81f30d42 0x54142852509ea 0x140c0b28033006a 0x26bc06184ed07fa))))) (q (q (q (q (w 0x10b2043c8af0172 0x10c2c883b512e6 0x140c06188c50d42 0x151418a81650a4a) (w 0xb9401980870626 0x2d425389af002a 0x26bc00a82e505c6 0x186435b40338066)) (q (w 0x152412d869a810f 0x1bc0bd8ac6816b 0x2340d340b98f6a 0x47421040c182e6) (w 0x49c0be82028187 0x11bc05c840b025a 0xb9a05cc5230a02 0x76c060405d80ba))) (q (q (w 0xfe01f85f88183 0x3ce10180a51231 0x209a093c50915a1 0x5fe3db873310ae) (w 0x6f61d784b70939 0x13941f984ed13a1 0x16ec27041c189d6 0x1d7c31e83f30d76)) (q (w 0x7060e08163033a 0x194a109c4050afd 0x163c54c417382e6 0x8be17d88c28453) (w 0x8ce11982350085 0x1aec24e890b0a29 0x8fe320863d0d5a 0x9a410581151295)))) (q (q (q (w 0xb8c0d24115806a 0xa120d2cbd31092 0x5bc0cd425b806a 0x1ccc282875882df) (w 0x1004093872484f3 0x4e40604127908e 0x19945d585708183 0x1c9407181a28273)) (q (w 0x48c09c80c105b6 0x1d640ba81b10352 0xdec15582790e66 0x1d641558279024e) (w 0x1ccc0d8837b0246 0x48e56289ae8183 0x182418182c90eb5 0x6c427d8a55071a))) (q (q (w 0x1ccc0d881270e42 0x49e28080c10e56 0x5d4392805115a9 0x6ec16d88d910f2) (w 0x6c4060872b024e 0x100446c8724824f 0x49c3cc83490c32 0x49e39981b10a02)) (q (w 0x4e638e80831019 0x209a0d4c6a30845 0x5fa0ddc71d189a 0x2bc440f88230aaa) (w 0x11044be417f904e 0x2040a64279875e 0x1edc5788711021e 0x12dc3628960829b))))))) (q (q (q (q (q (q (w 0x20452986470d42 0x1fd40b28525048a 0xaae294863e8513 0x1caa148c291135d) (w 0x183c45340c18182 0xb365df883e8593 0x17a2115c3470455 0x1c2a169c4410cda)) (q (w 0x1f2c31d808503c6 0xb7e17189ae85af 0x26ba170c5c7135d 0x17244d742e38b8a) (w 0xbbe2df89ae85d7 0x26ba178c5c3135d 0x174c4d742fb8b7a 0xc0e23689ae85fb))) (q (q (w 0x26ba188c475135d 0xb944d7431588e6 0xc6646889ae85cb 0x26ba18fc84b135d) (w 0x28844d743258982 0xcb656389ae8653 0x26ba198c7fd135d 0x2d3c4d7433994ae)) (q (w 0xcf65d389ae8677 0x26ba19fcabf135d 0x2adc4d7434197be 0xd163da89ae8687) (w 0x26ba1adc7c3135d 0x27f44d7435d9196 0xdbe25989ae86c3 0x1c6a1bdc68d135d)))) (q (q (q (w 0x16cc0d043898b66 0x39e07389ae8343 0x26ba0ebc1d7135d 0x8244d7438f8b5a) (w 0xe4646e89ae8413 0x26ba1cac72d135d 0x9044d7406f80de 0x4a609489ae8483)) (q (w 0x26ba01fc03f135d 0xa944d7439792c6 0x2e605c89ae854b 0x26ba1d0cbad135d) (w 0x6944d74227844e 0x27604e89ae834b 0x1dc21d1c43f1321 0x202a1d8c7550372))) (q (q (w 0x12e44c243b5873e 0x124c1f643b798aa 0x118c17143a5874a 0xd6c1a185a88777) (w 0xd0c0008c128687 0x160c5a6860705de 0xa121a1c217118a 0x149435081110656)) (q (w 0xb1402986070b9a 0x13ec2768583058e 0x173408886a0858f 0x2b7c0d886070642) (w 0xd6e609858311ca 0x15e42a98293083d 0x1a7c36689230a66 0x416e83090cde))))) (q (q (q (q (w 0x1ffc578881f075e 0xa4e18286451042 0x154c44e8a5d0b61 0xcac44488750ce2) (w 0x13b400082dd050a 0x163c3d18221096e 0x85c462858313e6 0x138c0884309875e)) (q (w 0xeb61d68497077b 0x1fac19581cf0779 0xa4c1d683090ea6 0x162c292835b0f46) (w 0xb1c4f9858d0b1e 0x13b42c183051826 0xa4e10b88c509f6 0x2f3c09180e1067d))) (q (q (w 0xd0c149850108fa 0x85e27b8217060a 0x149435081d1139d 0x160c10b860a8527) (w 0x1f3a10bc5830676 0xb1e3e38747039e 0x1d42184c5530bd9 0xd0e40e876d0372)) (q (w 0x11641d480410175 0xd6e27a80bb859e 0x15a21d6c00b00ee 0x9ac1cf85810822) (w 0xeb405343bd859e 0x6c40da83bd0686 0x4ec01a850d042e 0xd6c3cc43ad89f6)))) (q (q (q (w 0xef403b83ad0ed6 0xd428682170686 0x2c27d813b036a 0xe40b0435b8362) (w 0xd4c00643ad8636 0xf061c383bf869a 0x122c24983ad0cf6 0x2ec0208252875b)) (q (w 0x1e641d684590752 0xb3c1a1835b0ed6 0x85c0d881b5077a 0x10609d80350a1a) (w 0x94e3c181b90d6d 0x2ec1b680270179 0xf0403b82530072 0x143410b8041014e))) (q (q (w 0xd0c01a82cf077a 0xd6c0d8813b036a 0x1e0c0e180108083 0x10627d804080ef) (w 0x29a05dc2631631 0x7540e340a7832e 0x2f45d887e4817b 0x3841a240bd8182)) (q (w 0x386196812301ce 0x19520e3c4791415 0x9443c142539716 0x1be2128c09f014a) (w 0xec0ab423d847a 0x5ec0be877e8077 0x9c05084a682af 0x1144217432d81c6)))))) (q (q (q (q (q (w 0xc0c1d443438122 0x140c138814512e6 0x51645780270b22 0x1c5a1a1c8af0685) (w 0x1121adc7710bde 0x9c017843709b2 0xcc28180e3027a 0x2d4c2d3860c86db)) (q (w 0x1f1c07d80a8875b 0x18042e083ad0f46 0x9c4181844f002a 0xbc281843709b2) (w 0xcc071813d004e 0x2a6457888706da 0x210c41084b70d69 0x118c07c88870152))) (q (q (w 0x4f413884391826 0xdb4019850301c6 0x542e083ac8153 0x2060cf80810f46) (w 0x10dc26c876b0e22 0x9c017850304e2 0x3e401980e3027a 0x1c721d6c6c50c8e)) (q (w 0xeb425b87770102 0x1aec32386ab0936 0xdb421b84d90d8a 0x9c017850304e2) (w 0xcc60980e3027a 0x1a82040c0f908c6 0x20429280730a2a 0x4f413884391826)))) (q (q (q (w 0xdb4019850301c6 0x63c0a4838a8103 0x2a404081b1036a 0x10dc26c84df026e) (w 0x4f4013802f0a06 0x1142013c03301c6 0x4f413880270606 0x22bc281803301c6)) (q (w 0x4f4017802d028a 0x1822013c03301c6 0xb626c80150b82 0x163434a82e70029) (w 0x9e019802701c6 0x19ea017ca970935 0x6fc394407780ee 0x11f401340818ec6))) (q (q (w 0x2a617d8608804f 0x4de0c5814912fd 0x1a840b283230a49 0xb407c847d1826) (w 0xb9a016c0270a16 0x38c0a2c015125e 0xb601684db0066 0x512138c32d004d)) (q (w 0x9c40d582fb89b6 0x6c4013850b01c6 0x4da013c033005a 0x5e4275402d83ce) (w 0x4f4013850707fa 0x62a071c035000a 0x22bc431806b03ce 0x4cc09e814b02f2))))) (q (q (q (q (w 0x25fa035c035000a 0xd40028133029e 0x5844ac83be826f 0x1409981e7026e) (w 0x4de457806b006a 0x1a60f3806915a9 0xb20a5c47d0345 0x62409a402d80aa)) (q (w 0x2b341f84055800a 0x1540c884fd08be 0x9645ca8147005a 0x3c400682b70096) (w 0x22bc0f38149070e 0x1ac071813d00d2 0xd40028133026e 0x23941df402d82f2))) (q (q (w 0x4cc0f3802d12fe 0xb64578035000a 0x218a02ac8af0751 0x22bc0074069915e) (w 0x36457800c801f 0xc92004c8af0011 0x22bc427406b915e 0x4ce45784c881c7)) (q (w 0x2aea09ac8af13e9 0x22bc55e4137915e 0x51e457892c827b 0xd120a4c8af162d) (w 0x22bc22c414f915e 0x62645786c882c3 0xfb20d5c8af04ed 0x22bc0854271915e)))) (q (q (q (w 0x9de457879a8217 0xc6a037c8af00dd 0x22bc21942b7915e 0x69645781a48637) (w 0xefa191c8af0749 0x22bc0704325915e 0x94e457825281c3 0x100c0a082b50285)) (q (w 0x37c58080ba856b 0x5dc0c740bb83ce 0x46c193432d8b4a 0xe0c065819e868b) (w 0x1be2065c6850c8e 0x7b60b881ed108e 0xdb6255848b0831 0x97e312825f0615))) (q (q (w 0xf0c100805f028d 0x53c4b484af01ca 0x17e280801508fa 0x20f447c84b7130d) (w 0x1aec5338524874b 0x2bec1d243a98d3a 0x5a400d88ba874b 0x1c0c37f84b7075e)) (q (w 0x20c09c87150e16 0x1f8209cc219074a 0x43c15787b3006a 0x12dc2aa899714ea) (w 0x2c0c387880d1012 0x304c1d48139100a 0x112c28281b50a02 0x6c13c41398a06)))))))) (q (q (q (q (q (q (w 0x1ddc3ae8701096e 0x4e43b7818d0ec6 0x14140da85011826 0x4e610c85030896) (w 0x4341d280830099 0x187438c410d8712 0x1c1c12d418d960a 0xeac2b0827991d6)) (q (w 0x134041808f14a6 0x1afc32388ff031a 0xe240d085150d8a 0x304c0da844b021a) (w 0x96c13082a6809b 0x1a1430987b3006a 0x1fc03e810f020e 0x25844c389970d8a))) (q (q (w 0x1c3c4068809096e 0x20043c287cb1606 0x304c1c483a9009a 0x12c28281b50a02) (w 0x864281844b0d42 0xeac13c850c809b 0x191c47f808f14a6 0x1b1435f80830752)) (q (w 0x14541228b630fea 0x18c409c804b096e 0x6d4350844b009a 0x140c2808c130a0a) (w 0xc84184404d8a4a 0xeac28681a511d6 0x191c52983a50846 0x217435d869d0d8a)))) (q (q (q (w 0x1f625b85150d7a 0x2d8c03e80830489 0x1340258505036a 0x140460985250d42) (w 0x1342208244809b 0x59428186310d42 0x77c04d81a6809b 0x1fe11a83a080fb)) (q (w 0xa047c1db1805 0x86430f40038432 0x41e10c868a8137 0x1a3a086c2190739) (w 0x86430b41398432 0x68610c8a8c831b 0x33a0d3c21905e9 0x86418340cf8432))) (q (q (w 0x34610c80d083b7 0x90a010c2190041 0x86400d42438432 0x5be10c816e8037) (w 0xd7210cc2190569 0x281c175425b86ae 0xe5a130c5cd0d8a 0x2c01642798a02)) (q (w 0x29e053824a805b 0x1002125c0351291 0x70c16942a78a12 0x7b601a81ec856b) (w 0xeda0c3c211030d 0xd41c94211837e 0xbd625c83ca85a7 0xa040bf8b77078d))))) (q (q (q (q (w 0xf8c1c8815f02ff 0x13ac2438af715ea 0xc1e60984e709f6 0x38e57b80e3085d) (w 0x5363d1814d0ed5 0x10bc16c83e10be5 0x144c17f84390376 0x12dc08787768377)) (q (w 0x126424f85f3118e 0xb6660983ab15ea 0x1dcc38084f30edd 0x14341f385f30512) (w 0x23fc16c842f026e 0x6ec35d86bf0d56 0x38c0a680010b82 0x1e8c002847d1826))) (q (q (w 0x13b4231858d0046 0xcc09e859109ce 0x140c275802704da 0x13ec0da413787fa) (w 0x9c13684e7026e 0x4de1fe850309d6 0x36c16889071229 0x304c0f780010b82)) (q (w 0x36c0f5817e81b7 0x304c2758303060e 0x139c27d83190792 0x6c40af80a681b7) (w 0xf8c27d839101b6 0x9b41a183c915ea 0x1644013830301c6 0xc6409e84eb09ce)))) (q (q (q (w 0x1428181370156 0x1e8c01983fd0016 0x2b540da40278046 0x9c05080510122) (w 0xff418c40518362 0x17941d582388157 0x14345b182370512 0x24403d80230f46)) (q (w 0x304c02880270142 0x118c27380330156 0x9e1fe850309d6 0xcc00582fb067d) (w 0xbaa028c51b004e 0xab42488323111e 0x6d4053831b0606 0x16440bc800b0a06))) (q (q (w 0xcc02b89431182 0xff40d8800502fa 0x2d8a048c051004e 0x2662050c02702fa) (w 0x14340b2852500e6 0xcc4a18c1302c6 0x1442c884370756 0x9c02b83fd0a06)) (q (w 0x32a013c0a10122 0x11f42724051846a 0x24601c863280e7 0x28609281290521) (w 0xeea04ac0950451 0x2e6428840ab8b9a 0x1a0c355889d0936 0x640b740db8cfa)))))) (q (q (q (q (w 0x1ac40a180c9093a 0x275433886370c52 0x2c401b401981fe 0x14141d3403787ae) (w 0x1f1c0e287628163 0x38e03681948193 0x17aa092c43f0381 0x12dc4c24129917a)) (q (w 0x4f61178aca826f 0x16920a6c4391305 0xac4443415f898e 0x17c405d416f8566) (w 0xe3415e816f0bee 0x1d8a05dc1b104c6 0x2104133416f8b3a 0x1e640d8817f89f6))) (q (q (w 0x38402d82028377 0x5d443c82db09d6 0x236423e80350a02 0xa9c46c808680b7) (w 0x6ec0e481b10692 0x5940dd81b100b6 0x2e5402dc6a1024e 0x3bc071800e810f)) (q (w 0x6540a9830081c7 0x49e280806d0416 0x54e01a8b2701c1 0x6c41c3834d010e) (w 0x169409341bb80b6 0x82c01c83171472 0x222c06240398a02 0x6440c585a502a2)))) (q (q (q (w 0x1b401c802d02f2 0xe1c02d85010376 0x131c5ae40398362 0xe408b80ef065a) (w 0x26a201cc1b100b6 0x13fc552406d8242 0x5740ad80b700d2 0x65205bc0f1022e)) (q (w 0xb4032815b02be 0x3c403680b7041a 0x6c402d8153069a 0xe601c82c3010e) (w 0xfbc58c81b9069d 0x6c401c8b951542 0x8dc1cd403980b6 0xc7c13c83b9022e))) (q (q (w 0x2082032c50108fa 0xd34033406d8762 0x16a01cc05b0072 0x19e01c81b51602) (w 0x48415b803b0011 0x45c01680768077 0x21e01c81b500b6 0x6d40bc817700ed)) (q (w 0x942348054816f 0x1c40348159007a 0x65405b81210076 0x16c0d88501031e) (w 0x960338039036a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1458263),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,178),(12,119793849687142923019997385145995940298777),(13,155185875094005305429377127042839549837335),(14,36573216146142265327476761),(16,8782530966035846037480816169443342),(17,1695919),(18,8117535772465563861025),(19,1695883),(20,72846377850447738093035690),(21,72846304045474638944657577),(22,869281600038428811),(23,240186967199498103152007438358),(24,74962256289212361784475745),(25,1695927),(26,1581239),(27,1188994835135143942),(28,968380033361125409),(29,532372554205112497706848387207),(31,9187577554574281162903),(32,132505983500321),(33,8486502173637977514081),(34,2040028),(35,105563317288993),(37,14966702233),(38,122606016733328),(39,411078048925822023393198867443441444667426),(40,71949293057327853681225703434213384214),(41,105563586428961),(44,1071953480082833547),(45,118210453241889),(46,66497635499878090183688332),(47,15503909014),(49,279805884528870633537433624608),(50,8523368657781429338265),(51,968380034904735777),(52,119311441690777),(53,16711885015),(54,86871888445473),(55,1040456322922045590),(57,122060556394650),(58,100616052662419),(59,5829828732011913723937),(60,255044967754003262176997064721),(62,67103020656815448366694545),(63,1040432130981879955),(64,711652310518284321),(67,7932969233294742831137),(71,8191142586083542515857),(72,61964938354003734032400519),(74,1085463728604979335),(75,529884280459922632698105167897),(76,549703412339126928166935003286),(77,1823976541990764550),(78,100617461899414),(80,1035946124077424787),(81,71939572769261121202127019),(83,86871888822305),(84,15235514579),(85,15167561811),(86,927828394523099279),(88,788217356233130129),(89,106114483216529),(90,74962256325246109491863718),(91,711653962940465185),(92,8523418197380484743327),(93,7121231429258363805729),(94,105563586494497),(95,15827851404130195791904),(96,105563317084184),(97,8191322748760469225625),(100,864777996383764513),(101,8782872670736502354517274006904854),(102,1072111387911702669827462397966),(103,56831271426894235268499945912483307554),(104,34456525915544701768908806),(106,1116976274834145337),(107,720663361352769670),(109,794824606286236820655181135894),(110,954879131560116373),(111,869290946961055897),(112,15168364726),(113,544748025146276650297196699793),(115,15167873171),(116,74962256293718160435437736),(121,71939461877101104957898890),(122,130869466852459754039705608),(125,1116998272918437945),(126,1071953480082882726),(130,132506117841041),(131,3689767695691845009436),(132,299615645461932312132623532057),(133,8781474436785414463660),(134,1805998431794724936),(136,36574286124867380379582496),(137,72845971774368041208586385),(138,74960226935667031553425542),(140,36574175471427282517827601),(145,15168364722),(146,549708850217639663341953867790),(148,1544801200426909752),(153,136903761952921),(154,968386083359547545),(155,10588976087196347531296),(156,1824012830304206920),(157,105563720744993),(158,1040432131384664214),(159,17530678889124769464139782),(162,14765441170),(163,122059885199560),(164,8781460923787441963176),(165,122060220375194),(166,5821648315282515740462937895338009),(167,14429667478),(170,64987511270063823201181838),(171,87421577379898),(176,132505379938449),(178,249),(179,41210936217151951820151936521968410656),(183,711654509541539873),(184,8191178614880561422481),(185,8191142586633432572043),(191,1116998821198667928),(193,15237960912789815353375),(194,120958292951208),(195,1022439722772193449),(196,4503239689103940984657616509853710),(198,1769933346462318598),(201,8191178614880561479833),(208,15089702383366206349318),(209,122059884830874),(210,1085494516138827951),(211,930967483754975380807849967688),(212,1945599024791339022),(213,98967926169768),(215,279805582297415733729571758112),(217,66495384587222947348234278),(218,86871888756769),(219,1085494517279613073),(222,103367622153040725921095702),(224,549708849627267291789582917646),(227,103366958025213128301256783),(229,8855365002463449587776),(232,14362288217),(233,105563317993505),(235,14765711562),(236,101),(237,15052993577442286829597),(244,106114617417873),(246,8191178614880561406016),(248,5030631862748276263157399928823974),(249,1277980),(252,1826849),(253,194621209395299),(254,8523400165938068603033),(255,130304208887976),(256,98416089710726),(257,124804368777350),(258,864778550032515136),(259,14905419600110310195234),(260,16711958738),(261,95117554827398),(264,29319661219454987001913369),(265,269902968788146322503121567778),(267,16174653495),(268,25577393817150391245278141298661327990851740188678),(269,16040878255),(271,106691651544554202632413198),(273,10846928735012546469894),(274,8855473096552094556231),(275,14429577351),(277,8892335046861966876825),(280,279794095989347741577211330592),(281,8191178623677325320289),(283,1810632),(285,117655865073722),(286,58034195383254618657792033),(287,47690882111977470631171091330083586070),(288,74225155842137),(289,20106885910746344471045829746059583510),(290,1179664),(291,1080917242319331386),(292,98967590600810),(293,106114885877906),(295,96723216019022085041291296),(296,7084337941660231131169),(297,8781699616766715854990),(299,55617118610871343442477204),(301,136903694753945),(302,810742502202146832),(303,231450956193814),(304,13024347136285880016918),(305,869290946692645017),(307,1116998822540869784),(308,11544125578),(309,16712081601),(311,1040428282691068039),(312,66800678634040638034854036),(313,824254950418882710),(315,98967590600871),(316,14497276054),(317,6752292044734570119321),(320,963870386419859479),(322,1572928),(323,11142342363015744405542),(325,34155733468823776454246414),(326,136353803870266),(329,9150548894658849275936),(334,999914577742479498),(338,118211795427478),(339,968361891486376071),(341,134702188298408),(342,122060556353675),(346,3579082724898160951313),(347,869296444452053127),(355,105563585724449),(356,8523400165387843002538),(358,1117024664419123305),(361,9150409306712719835270),(362,73753367327055985041948810),(363,7600927841610996506639),(365,87971601817735),(367,12282405043),(368,16376414386),(369,16376414418),(370,12282388627),(371,100067639189650),(372,105563720712225),(373,16376283314),(375,16443531443),(376,15235440819),(378,31133418915283602346598425),(379,614090803558058118686878875786),(380,106394622747093496196890656),(382,2040053),(383,12987052816778924843040),(385,1745107),(392,1728659),(394,14430134419),(402,869296444452053131),(403,87421711753366),(404,122060555919507),(408,14497276039),(412,16376414423),(413,2040044),(414,16712007864),(415,124258908291218),(416,14429806731),(418,100615985537177),(423,98967590600800),(424,113643491624268673533354039),(426,1116976276981882938),(429,86444025922149901821804566),(432,15168102581),(438,74961592165889465115672726),(439,134155586683060),(444,9150404801458388541468),(445,118208171524235),(450,58337496888945382551404692),(455,127243907094936548807204902),(456,16712007896),(458,134155587018973),(461,8191345276104387821714),(465,34155733468823776722993184),(473,12027736546106405347334),(474,136354006147224),(483,549706433878633453079281008662),(492,279803768576604373966018437152),(507,1522279351851835410),(515,1933469),(519,111611974123661),(530,100949106358957323512569887),(536,1085495067505451184),(548,932333094467477639),(549,131955220938833),(571,871584749913088801011032358944),(573,123323051700608133906350132),(574,1761491),(580,14899912858),(598,79171951271969),(602,105563720335393),(606,12987052816778052313120),(616,105563317682209),(617,968372336846889098),(622,8117382631936224346265),(646,1490998),(652,869295894494912657),(653,1884387),(654,1022423230030520473),(658,2031736),(669,14508844018487257410519054),(671,8117436673482283974801),(677,12986944724889504055321),(680,71939609680763667063554182),(686,1396214294466838550),(687,1085494517279621265),(695,34155069282443334821085215),(698,1121523314097250473),(706,86441110935733452277014553),(708,131957301805228),(715,117657945587801),(717,34156139369260888915304480),(722,14832697501),(730,1116992773347090489),(736,16443400371),(751,215419400557778545337688121373),(756,10551893412126692392977),(785,15089887040847405711394),(786,3449143),(787,34155991687204313848217632),(789,3547439),(790,1860017436120989718),(791,3318025),(792,1687630),(794,3449113),(795,3514649),(797,927828388549615631),(798,3383583),(803,3547423),(804,8523224525001234464906),(806,11142297321521979711530),(807,8855504605810728960144),(814,19647258394225192691040270),(815,1080943079298834479),(817,106114617548960),(818,8191178615430451437703),(819,12322785372643577421855),(820,616567892525618061064776859854),(825,3547447),(826,824241204979908742),(827,10551974491763392094230),(834,3547457),(836,9003096597541013831886),(842,1966261),(846,3383631),(847,3481935),(848,96),(853,3383639),(854,3449175),(856,3514711),(859,702641815480746012),(860,1116972981198831736),(864,279807093454708262015361998880),(869,3449191),(870,3481959),(872,1121530461996646552),(874,11806425149669892284448),(880,569519521387309359251695526038),(881,1801504180029521972),(884,11806208973589243494429),(894,12987016787981637378080),(905,15237447501882203758617),(920,1245208),(927,106114483200145),(957,869291496448450713),(961,80273610948704),(968,23879015370781403396653070),(970,16175128798),(977,1425454),(992,8855364996965891448886),(1011,1884262),(1016,9150512881256066572303),(1018,1966192),(1032,87971601784979),(1049,2007221),(1056,1802421),(1059,999886538987937931),(1060,1040432681274704047),(1070,3449209),(1072,279803768576604364068803043350),(1074,3383599),(1076,36574286124865180886564896),(1077,8228076619823022727334),(1083,968361891486441614),(1091,105563720646689),(1092,11437526296992653131814),(1102,3514721),(1105,120959232483488),(1110,16175194158),(1112,3383607),(1114,19647258430258388293386262),(1117,26599578080260235488083990),(1119,26296202859679909463449626),(1121,1040432131183337622),(1123,1117010367546597430),(1129,14899863727),(1132,118208238706835),(1140,100616656593031),(1142,1040432130981970062),(1143,1035913683047817277),(1147,1117025214175502509),(1148,1035914786183626779),(1151,3481969),(1152,1040445877024710791),(1156,999914579822854282),(1161,13872496542762679066649),(1163,87421577379936),(1164,1071952929722843274),(1165,10551893420373096783894),(1168,13872496542762075086873),(1176,958557),(1182,1693488158186602552),(1189,1116998273120706712),(1199,977398780709625990),(1200,12987016787981636993041),(1203,12986944727638752886809),(1204,999917328870744214),(1210,999920077649854668),(1212,1085473625216540847),(1214,29319698144468883111936022),(1220,8781442908838840983698),(1225,16926990841650492131721238),(1226,26599578134303431016497166),(1227,29319698112917294823981078),(1234,1855604000876593208),(1245,10551929453568162258970),(1253,75264635363083714307678358),(1255,36574286156395326617550880),(1259,36573843362462369485094944),(1260,8191160601031942029459),(1264,1544855626588028984),(1269,8892402614601480544361),(1280,4464548965583463874585),(1285,12618036865563303231567),(1297,1949911),(1315,15503966415),(1321,10551929453568162258958),(1327,999920077649633427),(1329,106115020095641),(1331,12987052816778589241376),(1332,8781650092007912693775),(1336,1892559),(1342,16926990841650492131713038),(1345,8191178615430451503246),(1352,122105197422654854925770786),(1359,34155733468823776722681870),(1363,999886538719502471),(1372,98416425255046),(1376,69521425950599287017750671),(1381,1040432681274695830),(1383,8781438389294415822982),(1396,71939609680763667063554191),(1397,13557293213),(1407,12617969311018801094687),(1408,106115020071065),(1409,927828395126538267),(1416,98967590600762),(1417,8191142586633432514695),(1427,124806650757288),(1428,130854300278953),(1429,968374537145409671),(1430,65289410570967669760229511),(1432,833262149740863630),(1434,64986588923848540422348935),(1436,15503966383),(1453,13577348635934797389872),(1457,1294366),(1467,136349643120727),(1471,136353804386393),(1474,106115221545133),(1476,8892199937224012447774),(1482,106114214731921),(1483,106114617442449),(1488,1949855),(1493,8191178615430451536019),(1498,8191178615430451511449),(1499,106115221414045),(1501,6789226074074862731402),(1513,1040432681274720431),(1514,589329282504815960585776996486),(1516,8523364137141049614495),(1517,1121521114201645228),(1518,122608969900166),(1524,12081004712),(1529,115),(1531,11806425149670160719904),(1536,8744797145060078903469),(1543,16175055023),(1545,1753174),(1556,87421510402190),(1564,11806461178467179749408),(1576,26296534923593984359268377),(1578,86441406191725022686732313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2397854 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf626381211659 0xe3403b83850649 0x5641f184a908e2 0xf404380b704e2) (w 0x14042d284f9098e 0xe40da805b0362 0x70c1a74025804a 0xb2c1628b8904ba)) (q (w 0x240068076807b 0x6c410b838706a6 0x19c01e80350a1a 0x6d402d802501de) (w 0x193c203400d8072 0x6c41c5838d06a6 0x6d435080bb001a 0x12ba006c05b0072))) (q (q (w 0x11242158011062a 0x4608e88770a02 0x1ada012c227015d 0xc543c181cd09fe) (w 0x10ac00884af026a 0x30c43b80570892 0x1404006811d1446 0x382008c1b100b6)) (q (w 0x4401280398436 0x6c443b8057006a 0x288c02d85010186 0xa3c1c64011801a) (w 0x2edc07b40258362 0xee003803b056e 0xec057842903ad 0x444518841004a)))) (q (q (q (w 0x15c08e82a51446 0x3406181b110ee 0x95a008c05b0a02 0x364007877b06a6) (w 0x80c1738122801f 0x4415380b3001e 0x15c08e803514c6 0x3406181b110ee)) (q (w 0x14a006c05b0a02 0x4b4049800d064e 0x4b40d88501035a 0x6c415381d2801f) (w 0x1a2007c00f001a 0x75c17488870122 0xcc4007800d0362 0x131c1744011844e))) (q (q (w 0x4ec19880110b4a 0xba2007c00f001a 0x3243e74011801a 0xa6412a81aa804b) (w 0x8f448b403b852e 0x5d40a5403d82ea 0x342808011017a 0x53c1bd803c8023)) (q (w 0x3c00681b111b2 0x12d2007c011023a 0x3c008c0250c02 0x5ec4ec400d801a) (w 0x6c40fc800f8496 0x2e54124403d802a 0x1c5c39d873f1602 0x1dc403681c3037e))))) (q (q (q (q (w 0xca40a24055807a 0x204416d80d680b7 0x134425681cf0eaa 0x6c402a87ed096a) (w 0x93412c854e80ab 0x54408824a80cf 0x146c070406983c2 0x192038c03500db)) (q (w 0x5140168237098e 0x17c09081171572 0x1c40348035002a 0x12dc12d8842805b) (w 0xd4025805a80e3 0x98c124407789da 0x21040f380770cc6 0xc8449e407789da))) (q (q (w 0x210c5c28609096e 0x13b442080450492 0x1d5433b864110ba 0x205408787d700ee) (w 0x1dc401a87bf005a 0x234c403408780d2 0x2ce441b80790123 0xd4c28c8717009a)) (q (w 0x43c03b8055010e 0xd43df802d102a 0x512043c0690ee2 0x126c231801514be) (w 0x19dc32086ad09da 0x43c3eb80770eaa 0xd43df802d102a 0x21c02580690ee2)))) (q (q (q (w 0x12dc022884280ef 0xb440a84ed00ee 0x21e0f58b9680ef 0x140c40382b50e2e) (w 0x1efc0168815021e 0x1dc0348771006a 0x2461d780908127 0x24c0488b39106d)) (q (w 0x144435d86ab093a 0x1efc087807700aa 0x20540348771006a 0x157400a4091805a) (w 0x1e8c48d83b30442 0x1a9c1fb83990122 0x34c0c680030d2e 0x126c24e8049003e))) (q (q (w 0x19cc3558a531376 0x144436286bb0c8e 0x205408780550f26 0x1dc401a87bf005a) (w 0xe03b8bf300d2 0x12c401680711029 0xe430840038006 0x7e0018597006a)) (q (w 0xb628882610221 0x154c16682bf0861 0x152c2f688070872 0x1ac444e86eb037a) (w 0x40c18586711162 0x7c02a80e1102a 0x1cec0b28843065e 0xb7401a87bf0006)))))) (q (q (q (q (q (w 0x2ce441b851b002a 0x20c0f48716803f 0xb7453e85df0eaa 0x594421832f002a) (w 0x20543b888070fae 0x7c28085050a06 0x1cec01a87bf00aa 0x774133401f8006)) (q (w 0x1a620181068073 0x17b4288847f07aa 0x18f442e86bb1226 0xcbc4cb819b0c82) (w 0x862038c0ff097e 0xc3428a8511002e 0x18d431286bb0286 0x12fc19786410c7a))) (q (q (w 0x122406e853e802f 0x201c28181a309f6 0x5b400b858506b6 0x20ac3c9807102c6) (w 0x210c00f87a300aa 0x1dc407f875502ca 0xc39d80350f7e 0xc0b280390fae)) (q (w 0x13ec42040178eaa 0x5e3aa8017003f 0x11f428d80e7067d 0x40c40a805f029e) (w 0x1cec01a87bf01f2 0x43437140398006 0x3b407583db0806 0x145428889210bda)))) (q (q (q (w 0x227437581410286 0xc2c33888b10c6e 0xcbc00a8bf305ba 0x5c01c8071897e) (w 0xc39d81651086 0x15441580350f7e 0x14040b28b7e8007 0xe442b18236802f)) (q (w 0x15d43d14039808a 0x20e00d897c80ef 0xd7a048c5011825 0xd430781a51652) (w 0x534108409385be 0x183c04987a318aa 0x1443d14093802e 0x1fd437e82430d8a))) (q (q (w 0xcdc00b860f0126 0x146080801503b2 0xb8c0de85cd0251 0x118c028851b0fce) (w 0x2d8c3188101003a 0x14142818017066e 0x2fcc2928091050a 0xba200ec6a1006a)) (q (w 0x7600e80350a0a 0x1c4a028c25f0d79 0x144401686bb08c6 0xb7431689a48123) (w 0x246048801509da 0x242049c01d0a19 0x24c29282810b6a 0x140400e8c130a0a))))) (q (q (q (q (w 0x1df400c4091802e 0x1c400182dd0c02 0xa145b1801503b2 0x24c2928091065e) (w 0x14141408c13002e 0x5e350801d0a02 0x1414174817f014d 0x59439880170362)) (q (w 0x32c10e830c802f 0x76043804c8033 0x183c00482770aa1 0x8ac00b40098a02) (w 0x246600860a810f 0x1aea01dc03b1595 0x62016c02d0306 0x1a200cc60f0ce6))) (q (q (w 0xaa034c3cf08f2 0xae28082bb030e 0x24e41983950c11 0x5840c2830305d5) (w 0x183c2d782371066 0x14e404940a7842a 0x6dc16080fd014e 0x13402582150c1e)) (q (w 0x230a049c695002e 0x29e105811505ca 0x25408580590592 0x183c11a81a50582) (w 0xb2413780a6812b 0x2c9c159805910d6 0x183c11a809501d2 0xb040828148812b)))) (q (q (q (w 0x29e00b804b0c1e 0x1bf2004cb270011 0x1434087832b00a2 0x149431887f503a2) (w 0x12c04a80a716c6 0x1342808c130a06 0x1414142813b002e 0x13dc09940938126)) (q (w 0x24c00b8039008a 0x8b415c80fc8073 0x5c025860f041e 0x24c01c86a08127) (w 0x7c01cc017009a 0x12c27d8090809b 0x1342818009002e 0x2b40a240918072))) (q (q (w 0x64204ac5030a0a 0x183c0f280e31312 0x25430581ff002e 0x7fc13e827f052a) (w 0x12c30784fb0c16 0x140c0048091002e 0x1812004c039009a 0x2f741cf858909f6)) (q (w 0x7f442482ef00ce 0xd1c474808717aa 0x83c28085030c1e 0x13a2026c0170096) (w 0xa640bc80610152 0x13427d80951232 0xac0f880390126 0x12c11685030a02))))))) (q (q (q (q (q (q (w 0xae004860f002e 0xac1ac85650679 0x912004c0170012 0xae31887e700f2) (w 0x1fd404388f717d1 0xebc1b0897d087e 0x149431887e7096e 0x146c60980170096)) (q (w 0xa4a01cc5010a06 0x10fc2aa81af0156 0x2fa425b88f70fea 0x27429286310fce) (w 0x12c01c80f904e6 0x146c6098503002e 0x7e435080090a02 0x6435981bc8073))) (q (q (w 0x1f9c286832b021e 0x12c14285250c62 0x14046098503002e 0x14145b180390012) (w 0x260b281f90d42 0x6622081370bd1 0x2400b801d0095 0x98c1558014803b)) (q (w 0x37c0f3851d06de 0xd400b804b1602 0xea004c01d0012 0x1e5200bc235027a) (w 0x164c00b401d8012 0xe60288a66802f 0xee61c825f0cfd 0x97c1b286411375)))) (q (q (q (w 0x1f3a025c32b0076 0x2462026c7dd05fe 0x1e8a028c8ed00c2 0x13b402640618b26) (w 0x18f423186bb0736 0x240cb819f132a 0x23b41a0891880cf 0x18ec3d18593046a)) (q (w 0x65c23e81c100f6 0x13aa03cc0090f96 0x118c2c9823500a2 0xbc3d1807b02c6) (w 0x10fc430819f132e 0xbc40e040518012 0x8d400b807b15d2 0x82043c0090b26))) (q (q (w 0x21c3d1808b0546 0x1b14323805101f2 0x304c1468a67002a 0x743ec843f00f2) (w 0x1f443be87cb0f9e 0x2459c40218a4a 0x804101812280a3 0x11f427d8329055a)) (q (w 0x15bc3fa40798012 0x8402887a30c62 0x1443d14021803a 0x2460e286a0810f) (w 0x43c02540218042 0x24e0a78c128097 0x9041aa807900c9 0x3e412f40658962))))) (q (q (q (q (w 0x19437e805f0d7a 0xe2032c0fb0f5a 0x10fc0328c13021e 0x1f2c3d680fb0fb2) (w 0x740108525032e 0x264c1b2803a8073 0x5402f82dd01f2 0x1432032c50d0656)) (q (w 0xe40328c130096 0x4435080210a4a 0x1e5a008ca71032e 0xbfa010c1f5050e) (w 0xb608784b7005a 0x84a008c0110509 0xdf45ad85a104ea 0x1ce42aa8333066a))) (q (q (w 0xcdc39e87350e46 0x12e0048c0e8073 0x19600482330639 0x25600481310085) (w 0x58c0a787cf00da 0x13b435d82fe80db 0x170450586090d56 0x58c00a890908c6)) (q (w 0x12dc01987cb0faa 0x10c002806d1826 0x443ee87cf0012 0xa2c0cc897c813b) (w 0x1392053c4b7087e 0xb427686090b82 0x1f743e78009002a 0x27407d87ad1826)))) (q (q (q (w 0x58c00887dd00da 0x1b604a814e805b 0xe0432e819901b5 0xb5204ec00902c6) (w 0x5448484fb0b82 0x58c02180050eaa 0x2401981690c02 0x29a054c5250d42)) (q (w 0x23e45818757075e 0x66401740a7832e 0x88a017ca9f087e 0xdfc2128535066a) (w 0x7ec342869f0d9a 0x1b1c32c86b30d5e 0x8940d0809b1416 0x5b401787971072))) (q (q (w 0x47c397402f82d6 0x196190833700ca 0x81c3d182a90139 0x275c199833500ca) (w 0x20043c285550136 0xfcc0178809100a 0x13ec0d184e708c6 0x9040098c13014e)) (q (w 0x5a40b1804300da 0x24182816b02da 0xd9430085250d42 0x44054803306d6) (w 0x24a017c02d17e6 0x1d1445a80f9021e 0x13ec02d406586f2 0x192049c00900db)))))) (q (q (q (q (q (w 0xda41b2802f00da 0x240b1802d02d2 0x11341578626805b 0x19604a87ce805f) (w 0x8dc04dc3ab0311 0x22c0328969095e 0x11f43ee804b0f46 0x24092409d8012)) (q (w 0xfcc1d187ce814f 0x12bc25881470756 0x1f64032827912d2 0x1f2c3ee847d013a) (w 0x1ca2032c0090066 0x1f5402182f511d2 0x1f3c00480330f96 0x154c2d885831622))) (q (q (w 0x15e429d852f0536 0x146c3eb83610af6 0x1b2c34f86670872 0x6743c886410c86) (w 0x1f7402587a30116 0x1f2c0328c13075e 0xe8a04ec7d50066 0x10c120859b0aee)) (q (w 0x15543eb87cf0012 0x304c1d7809d0fb2 0x1f743ea87cb00ca 0x13b404d40658066) (w 0x2542888969095e 0x2423e80430482 0x1aec29286310d42 0x256019819d0c7a)))) (q (q (q (w 0x25404dc08b0c61 0x25602587a30066 0x138427682ff0d41 0x109450583f308c6) (w 0x14943f3863103a2 0x18f4356869f0d76 0x440ce86410c86 0x304c02587a30066)) (q (w 0x1e8c04a809b0012 0x4401680330096 0x90421f89ce812b 0x173435080090062) (w 0x1fd4292851b0672 0x6a04dc0330c62 0xebc45d86a1087e 0x1e4c04d8c1303a2))) (q (q (w 0x1f9c3fa8631059a 0x19430080950a4a 0x2fcc019802d0022 0xcac45f8c128037) (w 0x5428680e105ba 0xb400d851b0a4a 0x12dc50540118022 0x68c03984631826)) (q (w 0xa1200dc00909f6 0x4614280910022 0x1e8a016c2470f95 0x594008404b8096) (w 0x24628d820880cb 0x11f417e806b0cd1 0x17c609406b8012 0x1a8204ac0f9021e))))) (q (q (q (q (w 0x26e30080038006 0xe6c167855f046d 0x1f64220824500f2 0x29c0e08121022e) (w 0x240cb847d00be 0x162c4f581a680f3 0x1c2c21c802d08f2 0x64533849b0806)) (q (w 0x1e4609828d009a 0x97c25e832f0e52 0x1aec04d87dd0f9e 0x190431e885d0d5a) (w 0x1443d1891b0116 0x594318809517e6 0xb9a00cc0350a1a 0x4fc00a801f018e))) (q (q (w 0x294c4dd80490112 0x1460c0877d006a 0x1274026806914cd 0x18f435686bb15fe) (w 0x43c0c080510c82 0x1463ee87d11826 0x118c2768a5f0029 0x1ec57f804d00ce)) (q (w 0x18f411f86ad0d76 0x19e004810f0c82 0x660048a470031 0x38a02ac0551041) (w 0x5427d82e7172a 0x5bc01a81b1003e 0x70c38581970102 0x6600c809b0f9e)))) (q (q (q (w 0xc3c18682ed01a1 0x7e02482210112 0x2c18880e50539 0xd400a869505ce) (w 0x7c0cf400b8012 0x7e32386730336 0x7c27686c50099 0xc44072810f09ca)) (q (w 0x1a5407082e71826 0x1e8c28d8bf3002a 0x1eb400c87d50016 0x240b280350136) (w 0x2c036816e8017 0x26c3e78197006a 0x109c1e3400b8012 0xa5417385af01ca))) (q (q (w 0xd415f89790052 0x67a014c0090b1a 0x19c24e8a6714d2 0x7c02886b30d8a) (w 0x163405180290f46 0x543ee87cf0faa 0x594146800b042e 0x2fcc0708c13021e)) (q (w 0x26c3d680190a36 0xa5a014c009006a 0x1e8c03d821d0b1e 0x19cc00f819f061e) (w 0x6f416786b30c8e 0x1f5401487cb0056 0x2c0b287dd0f9e 0x304c087801505ba)))))))) (q (q (q (q (q (q (q (w 0x6428d8bf301c2 0x6601a809b0f5a 0x640b7804100b5 0xd404d87cf0016) (w 0x2d8c005c009032e 0x2400780148033 0x13b423b400f8032 0x1bc05c811d12ea)) (q (w 0x24070847d0a36 0x1c2c1aa8960803f 0x4643ea40298fb2 0xae394870b0fba) (w 0xaa020c3af0105 0x640f181e10136 0x87a015c7f5001e 0x18c4014865f05ae))) (q (q (w 0x78c538844b0c02 0x2ce43d1801903c2 0x240158003001e 0x25d2001c6a102ca) (w 0x2419440298012 0x1260048ac08057 0x2eaa026c009154d 0x2437040518012)) (q (w 0x19e004884680b7 0x10a034c0090cc9 0x2401840438012 0x1b60048bb48063) (w 0x64a037c00902e1 0x2404c40798012 0x20e00486888103 0x5ca044c0090225)))) (q (q (q (w 0x24541408b8012 0x26600481ec812b 0x1f204ec00906d9 0x24047407d8012) (w 0x1ce0048072811f 0x304a004c0091625 0x1cc403880e10206 0x9ac0ec852503e6)) (q (w 0x78428d8003006a 0x3e007801903ba 0x162c0058ba116c5 0xe3508003001e) (w 0x1e8a005c0a50f45 0x27c3d1400f846a 0x27e13287a280e3 0x1e8a051cacf0f45))) (q (q (w 0x2cc43d140a5966a 0x2a659587a2814f 0x1e8a02cc0590f45 0x272c3d140ab9776) (w 0x2be47687a2815b 0x1e8a059cbd90f45 0x8c3d140818102 0x2de5e987a28047)) (q (w 0x9ea058c0b10f45 0x2243d140b98506 0x2ee07987a28113 0x1e8a045c08b0f45) (w 0x9443d140c384a6 0x1fe03f87a2818b 0x1e8a047c08f0f45 0x5c3d140098012))))) (q (q (q (q (w 0x360068c12802f 0xe00c803d0005 0xd4001809b0f59 0x340e380ce8007) (w 0x1aac44e86fd0a1e 0x17b437586f10d3a 0xe3c33f400d8aaa 0xc1407d87c70daa)) (q (w 0x8843ee85550006 0xd606280a28033 0x8c201ec4b70081 0x88400c864d06ce) (w 0x1b5433e88650546 0x2f40ef80888137 0xf643e5408980a6 0x7dc01040a38fb2))) (q (q (w 0x20fc151824e8043 0x299c011802c818b 0x304c1a886f1113a 0x1f9c28d855501c2) (w 0xc1429287d90f8e 0x7a011c00302ca 0x134c12f80270d7a 0x54182805f01f2)) (q (w 0x21c011401f82ca 0x55c03e40238f9e 0x10e4398870b1202 0x299c08180a312c2) (w 0x2274609828d01f2 0x19fc341801f04be 0x643b186d50faa 0xc1400887dd01f6)))) (q (q (q (w 0xc3e387d90046 0x15f436040198f9e 0x8e022833b09da 0xb9a00cc1650031) (w 0x13ec0ba802b09ba 0xb1c0d88305002a 0xc00c8025008e 0x7cc0ba808e8033)) (q (w 0x74438b89d706e6 0x154070809b005e 0x1f9c5b1832b059a 0x149435087f50c02) (w 0x64182851b050a 0x103a012c0030022 0x23c02e82e7042a 0x13ec0ba8aeb0056))) (q (q (w 0x258405882448057 0x314444e80f90e62 0x1ba41b986830076 0x18043fa802b0eaa) (w 0x304c00a82dd0032 0xc142832b003e 0x5ec17b402b860a 0x1cc421c824500fa)) (q (w 0x3e40818a6712c2 0x18c412f889d004e 0x3141ec867f0d06 0x7c60981d10056) (w 0x18045b1832b00aa 0xa1429286a10fea 0xc140018011004a 0xa1200cc1650032)))))) (q (q (q (q (q (w 0x12c00c401f8006 0x9e1828092804b 0x6cc33884ed017d 0x88460981d11112) (w 0xc1428d87e701c2 0xb743508025003e 0x7400c4015802a 0xb1a00ac525002a)) (q (w 0x15400180270c02 0x143400ac165002a 0x1d3a012c0330033 0x9e0e9878300ce) (w 0xae5b1800300c9 0x6a2016c11b0161 0x9a40534033819a 0xb7c052894b06be))) (q (q (w 0x1400580a90156 0xee00180a10062 0x5c05a80710175 0x184007807f0166) (w 0x64035812f0076 0x19d201dc0250056 0x2e00b800b00e2 0x64097803b00fe)) (q (w 0xb412240178056 0x4242aa8731005e 0x18c43f38525087e 0x1c0558321004a) (w 0x7c0158031000a 0x202002c0870032 0xd2c02284fb09b6 0x1b42003c2fd015a)))) (q (q (q (w 0xb84003811b0626 0xc17e80910a36 0x1400c80170056 0xfc4af8076800f) (w 0xbc417781ab0186 0x27c5ed80b705be 0x2ec0388059015e 0x1fc005812b0aa2)) (q (w 0x140038061001e 0xac01280170032 0x34190805a800b 0x1f843c0824108fa) (w 0x1fcc00187eb004a 0x4bc01280030396 0xf640b340078062 0x16c0aa84b10642))) (q (q (w 0x4bc23e8279044e 0x2fcc00c80070062 0x1ac01280050056 0x8c4634007804a) (w 0x1ecc3e087bd0082 0xc3d787ad0ef2 0x145f98025002a 0x1fca005c0071826)) (q (w 0x1f840e587eb007a 0x9400187c70f02 0x1342258062801b 0x59c40284b70aaa) (w 0x1554031400f901a 0x5e3ee823b0faa 0x12dc5bf804d0fe1 0x18c2aa879e8047))))) (q (q (q (q (w 0xebc01980230082 0x8e21f82a30256 0x2fdc47783270071 0x1afc1ec868511fe) (w 0xbe425b86010d8a 0x10fc00b8023107a 0xc4095800d001e 0x304c012800517e6)) (q (w 0x594015800b000e 0x64097805e800f 0x30a2005c0070056 0x94318400d811a) (w 0x1ec0be8c28801f 0x1b1419080cd0c92 0x453383d905ca 0xa8c609852503a2))) (q (q (w 0x64007843f0056 0x14003800b003e 0xdc41b1804e8003 0x18ac5fb802105e6) (w 0x354362851f0d0a 0x2ddc1ec86fd00c6 0x3c21f80010236 0x14ac01580150032)) (q (w 0xa8c0058c13000e 0x1fd40b28005003e 0x160be800c8003 0x22000c0010d41) (w 0x445b140078256 0x19c16940098006 0x1d4169400b80de 0x1b404a8057001b)))) (q (q (q (w 0x1a40058003017a 0x428680090362 0xd140e9400b802a 0x4286800300a6) (w 0x5940058009002a 0x260ea80268003 0x1440880430d71 0x2e08d81df009a)) (q (w 0x46c0ef80050019 0xa842208032800b 0x22c01a400d810a 0x4456800300a2) (w 0xac00a850d000e 0xc04440078362 0x1e003802b0002 0xb6c10280b903a5))) (q (q (w 0x143404c81b10006 0x302007c02b002a 0xb6c0ba80b90012 0x6a004c1810362) (w 0x1a843f3833713c2 0xa1439886310a4a 0xc27d807316fe 0x640ba8079004a)) (q (w 0xed401440118056 0x16c0248155013a 0x64097827908fa 0x1200bc0250056) (w 0x24c404b4005809a 0x1aac23d401b9402 0x7e53388690d76 0x44424180f50d89))))))) (q (q (q (w 0xdc0ed813912ce 0x18bc00f843b087a 0xcdc14f8a910c46 0x17342768082803f) (w 0x282c2f5896708c6 0x1a0c355885d113a 0x4012867d0cfe 0xe0c3be801e8043)) (q (w 0xddc1ba802106e6 0x2c39883370036 0x4c095800d048a 0x1f9c0e88043075e) (w 0x18c429281d90d42 0xc02581f3050a 0x9401580190002 0x7400b8c130022))) (q (w 0x2400740018002 0xac0d880750006 0x400380150a1a 0x14c00280bc800f) (w 0x14340158003000e 0xb280150002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h93 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2397854 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4106,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),(R u63 (R u61 Z3139 61) 63)⟩,⟨Z308,(R Z1126 u94 94),(R u34 Z2135 34),Z3617⟩,⟨Z519,(R u82 Z1328 82),(R u127 (R u109 Z2420 109) 127),Z3897⟩,⟨Z671,(R (R Z1630 u31 31) u64 64),(R u126 Z2793 126),Z3987⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4136 u112 112) u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z935,(R (R Z1982 u47 47) u55 55),Z3327⟩,⟨Z341,Z1190,Z2203,Z3686⟩,⟨Z547,Z1394,(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨Z751,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z4014⟩⟩,⟨⟨⟨Z185,(R Z4159 u117 117),Z185,Z185⟩,(R u18 Z971 18),Z2020,Z3463⟩,⟨Z402,Z1218,Z2252,Z3762⟩,⟨Z588,Z1425,Z2633,Z3940⟩,⟨Z785,Z1791,Z2948,Z4046⟩⟩,⟨⟨(R u65 Z239 65),Z1037,(R Z2062 u112 112),Z3542⟩,⟨(R u65 Z446 65),Z1260,(R (R u109 Z2323 109) u125 125),Z3832⟩,⟨Z617,(R u61 Z1454 61),Z2680,Z3964⟩,⟨Z809,(R u98 Z1828 98),Z3015,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R u98 Z1932 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z317,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3632⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),(R u127 Z2427 127),Z3901⟩,⟨Z715,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2802 u117 117),Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,Z948,Z2000,Z3337⟩,⟨Z345,Z1197,Z2218,Z3706⟩,⟨Z554,Z1400,(R u98 (R u82 Z2587 82) 98),(R Z3924 u93 93)⟩,⟨(R Z773 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2906 u128 128),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z984 18),Z2028,Z3488⟩,⟨(R u1 Z411 1),Z1225,Z2265,Z3784⟩,⟨Z594,Z1429,(R Z2642 u123 123),Z3946⟩,⟨Z790,(R Z1796 u97 97),(R (R Z2961 u123 123) u125 125),(R Z4051 u93 93)⟩⟩,⟨⟨Z281,(R (R Z1074 u93 93) u117 117),(R u109 Z2091 109),Z3561⟩,⟨(R u65 Z452 65),(R Z1286 u93 93),(R (R u109 Z2327 109) u125 125),Z3854⟩,⟨Z621,(R u61 Z1466 61),Z2692,Z3970⟩,⟨Z817,(R u98 Z1838 98),(R (R Z3093 u59 59) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4117,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),(R u98 Z1942 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z330,(R Z1176 u95 95),(R u98 Z2160 98),Z3639⟩,⟨Z532,Z1369,(R (R Z2458 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1663 1) 34),(R u127 Z2849 127),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,Z952,Z2007,Z3395⟩,⟨Z372,Z1210,Z2223,Z3722⟩,⟨Z558,Z1406,(R (R Z2616 u55 55) u59 59),Z3929⟩,⟨Z777,Z1764,(R Z2911 u128 128),Z4036⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z999 82),Z2041,Z3495⟩,⟨(R u1 Z423 1),Z1229,(R Z2272 u112 112),Z3794⟩,⟨Z605,Z1436,(R Z2646 u123 123),Z3954⟩,⟨Z794,(R u34 Z1802 34),(R Z2990 u62 62),(R Z4057 u93 93)⟩⟩,⟨⟨Z293,(R u18 Z1087 18),(R u109 Z2103 109),Z3578⟩,⟨Z497,(R u18 Z1297 18),Z2344,Z3863⟩,⟨Z645,Z1502,Z2697,(R Z3976 u117 117)⟩,⟨(R Z827 u112 112),Z1850,Z3112,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z914 82),(R u98 Z1949 98),Z3321⟩,⟨Z334,(R Z1181 u95 95),(R (R Z2191 u47 47) u59 59),Z3663⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),Z2513,Z3914⟩,⟨Z735,(R u34 Z1720 34),Z2859,Z4010⟩⟩,⟨⟨⟨Z172,Z4154,Z172,Z172⟩,Z963,Z2011,Z3439⟩,⟨Z395,Z1214,Z2230,Z3756⟩,⟨Z562,Z1418,Z2624,Z3934⟩,⟨Z781,Z1780,(R u61 Z2919 61),Z4042⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1009 82),Z2053,Z3505⟩,⟨(R u65 Z437 65),Z1233,(R u109 Z2307 109),Z3826⟩,⟨Z613,Z1440,Z2665,Z3958⟩,⟨Z804,(R u34 Z1814 34),(R u126 Z2998 126),(R Z4061 u93 93)⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1109 82),(R u34 Z2122 34),Z3602⟩,⟨Z512,(R u18 Z1308 18),(R u109 Z2364 109),Z3875⟩,⟨(R u109 Z653 109),(R Z1525 u62 62),(R u61 Z2717 61),Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1880 109),(R Z3121 u123 123),(R Z4093 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4107,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),(R u126 Z3220 126)⟩,⟨Z309,Z1129,(R u34 Z2137 34),Z3618⟩,⟨Z522,(R u82 Z1329 82),(R u127 (R u109 Z2422 109) 127),Z3898⟩,⟨Z677,(R (R Z1631 u31 31) u64 64),(R u126 Z2794 126),Z3988⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4137 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z938,(R (R Z1983 u47 47) u55 55),Z3328⟩,⟨Z342,Z1191,Z2205,Z3688⟩,⟨Z548,Z1395,(R u98 (R u82 Z2577 82) 98),Z3920⟩,⟨Z755,(R u98 Z1737 98),Z2888,(R Z4018 u93 93)⟩⟩,⟨⟨⟨Z186,(R Z4160 u117 117),Z186,Z186⟩,(R u18 Z972 18),Z2021,Z3464⟩,⟨Z404,Z1222,Z2253,Z3763⟩,⟨Z590,Z1426,Z2636,Z3942⟩,⟨Z786,Z1792,Z2958,Z4047⟩⟩,⟨⟨Z244,Z1038,Z2064,Z3543⟩,⟨(R u65 Z447 65),Z1265,(R u109 Z2324 109),Z3847⟩,⟨Z618,(R u61 Z1456 61),Z2681,(R Z3965 u93 93)⟩,⟨Z811,(R u98 Z1829 98),Z3071,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),(R u98 Z1936 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z320,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3633⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R u127 Z2428 127),(R Z3902 u93 93)⟩,⟨(R Z718 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 Z2837 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4143 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z949,Z2003,Z3339⟩,⟨Z346,Z1199,(R Z2219 u123 123),Z3716⟩,⟨Z555,Z1401,Z2594,Z3925⟩,⟨(R Z774 u95 95),Z1746,(R Z2907 u128 128),Z4030⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z985 18),Z2029,Z3489⟩,⟨(R u1 Z414 1),Z1226,Z2269,Z3787⟩,⟨Z595,Z1430,Z2643,Z3949⟩,⟨Z791,(R Z1798 u97 97),(R (R Z2964 u123 123) u125 125),(R Z4053 u93 93)⟩⟩,⟨⟨Z282,(R (R Z1075 u93 93) u117 117),Z2093,Z3572⟩,⟨Z471,Z1288,(R (R u109 Z2328 109) u125 125),Z3858⟩,⟨Z630,(R u61 Z1467 61),Z2693,(R Z3972 u112 112)⟩,⟨Z820,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R u82 Z909 82),(R u98 Z1943 98),Z3317⟩,⟨Z331,(R Z1177 u95 95),(R u98 Z2161 98),Z3641⟩,⟨Z539,Z1370,(R (R Z2459 u47 47) u64 64),Z3911⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1666 1) 34),(R u127 Z2850 127),(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,Z960,Z2008,Z3399⟩,⟨Z377,Z1211,Z2224,Z3724⟩,⟨Z559,Z1407,(R (R Z2619 u55 55) u59 59),(R Z3931 u112 112)⟩,⟨Z778,Z1769,Z2912,Z4038⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1000 82),Z2043,Z3496⟩,⟨(R u1 Z424 1),Z1230,(R Z2274 u112 112),Z3799⟩,⟨Z607,Z1437,Z2647,Z3955⟩,⟨Z795,(R u34 Z1803 34),(R u126 Z2992 126),(R Z4058 u93 93)⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1093 18),Z2106,Z3579⟩,⟨Z498,(R u18 Z1299 18),(R (R Z2354 u45 45) u62 62),Z3864⟩,⟨Z646,Z1503,Z2699,Z3977⟩,⟨(R Z829 u112 112),Z1852,(R (R Z3118 u123 123) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3323⟩,⟨Z335,Z1182,(R (R Z2193 u47 47) u59 59),Z3670⟩,⟨Z544,(R Z1391 u123 123),(R (R Z2537 u97 97) u117 117),Z3915⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1723 34),(R (R Z2880 u55 55) u64 64),Z4011⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,Z964,Z2013,Z3445⟩,⟨Z399,Z1215,Z2233,Z3758⟩,⟨Z563,Z1421,Z2626,(R Z3935 u117 117)⟩,⟨Z782,Z1781,(R u61 Z2931 61),Z4043⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1011 82),Z2056,Z3506⟩,⟨(R u65 Z440 65),Z1234,(R u109 Z2309 109),Z3829⟩,⟨Z614,Z1442,Z2670,Z3959⟩,⟨Z805,(R u34 Z1815 34),(R u126 Z3003 126),(R Z4062 u93 93)⟩⟩,⟨⟨Z300,(R u82 Z1114 82),(R u34 Z2125 34),Z3613⟩,⟨Z513,(R u82 Z1316 82),(R u126 (R u109 Z2365 109) 126),Z3881⟩,⟨(R u109 Z657 109),Z1606,(R u61 Z2720 61),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1887 109),(R (R Z3122 u123 123) u128 128),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z887 18),(R u34 Z1917 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z310,Z1135,(R u98 Z2145 98),Z3619⟩,⟨Z524,Z1341,(R u127 (R u109 Z2424 109) 127),Z3899⟩,⟨Z681,Z1649,Z2795,Z3993⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4138 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z940,(R (R Z1984 u47 47) u55 55),Z3333⟩,⟨Z343,Z1192,Z2211,Z3697⟩,⟨Z550,Z1398,(R u98 (R u82 Z2583 82) 98),Z3921⟩,⟨Z759,(R u98 Z1739 98),Z2898,Z4019⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4162,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z982 18),Z2025,Z3465⟩,⟨Z405,Z1223,Z2257,Z3764⟩,⟨Z591,Z1427,Z2639,Z3944⟩,⟨Z787,(R Z1794 u97 97),(R (R Z2959 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z275,Z1052,Z2068,Z3559⟩,⟨(R u65 Z449 65),Z1277,(R (R u109 Z2325 109) u125 125),Z3848⟩,⟨Z619,(R u61 Z1457 61),Z2682,Z3966⟩,⟨Z814,(R u98 Z1836 98),Z3091,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),(R u98 Z1937 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z328,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3635⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),Z2446,Z3903⟩,⟨Z719,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z2840 127),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4144 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z950,Z2005,Z3341⟩,⟨Z348,Z1200,(R Z2221 u123 123),Z3719⟩,⟨Z556,Z1403,Z2604,Z3926⟩,⟨(R Z775 u95 95),Z1751,(R Z2909 u128 128),(R Z4034 u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z997 82),Z2031,Z3491⟩,⟨(R u1 Z417 1),Z1227,(R Z2270 u112 112),Z3789⟩,⟨Z598,Z1432,(R Z2644 u123 123),Z3950⟩,⟨Z792,Z1799,Z2965,(R Z4054 u93 93)⟩⟩,⟨⟨Z287,Z1076,(R u109 Z2096 109),Z3575⟩,⟨Z472,(R u18 Z1290 18),Z2329,Z3860⟩,⟨Z632,(R Z1468 u31 31),Z2695,Z3974⟩,⟨(R Z825 u112 112),(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),(R Z4074 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4119 u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z910 82),(R u98 Z1944 98),Z3318⟩,⟨Z332,(R Z1179 u95 95),Z2170,Z3642⟩,⟨Z541,Z1381,(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1668 1) 34),(R u127 Z2852 127),(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,Z961,Z2009,Z3434⟩,⟨Z378,Z1212,Z2228,Z3745⟩,⟨Z560,Z1412,(R (R Z2620 u55 55) u59 59),Z3932⟩,⟨Z779,Z1778,(R u61 Z2917 61),Z4039⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1007 82),Z2044,Z3498⟩,⟨(R u1 Z426 1),Z1231,(R Z2275 u112 112),Z3813⟩,⟨Z610,Z1438,Z2652,(R Z3956 u117 117)⟩,⟨Z796,(R u34 Z1811 34),Z2994,(R Z4059 u93 93)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1094 18),(R u109 Z2109 109),Z3582⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),(R u126 (R u109 Z2361 109) 126),Z3866⟩,⟨(R u109 Z648 109),Z1512,(R u61 Z2705 61),Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R (R Z3119 u123 123) u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4134 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z917,Z1958,Z3324⟩,⟨Z336,Z1184,(R (R Z2195 u47 47) u59 59),Z3680⟩,⟨Z545,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),Z4012⟩⟩,⟨⟨⟨Z176,Z4156,Z176,Z176⟩,Z966,Z2016,Z3460⟩,⟨Z400,Z1216,Z2240,Z3760⟩,⟨Z564,Z1423,Z2627,Z3936⟩,⟨Z783,Z1789,Z2946,Z4044⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1012 82),(R Z2059 u112 112),Z3536⟩,⟨(R u65 Z441 65),Z1235,(R u109 Z2315 109),Z3830⟩,⟨Z615,Z1444,Z2678,Z3961⟩,⟨Z806,(R u98 Z1826 98),(R u126 Z3004 126),(R Z4063 u93 93)⟩⟩,⟨⟨Z302,(R u82 Z1115 82),(R u34 Z2131 34),Z3614⟩,⟨Z517,(R u82 Z1322 82),(R u126 Z2374 126),Z3895⟩,⟨(R u109 Z659 109),Z1617,Z2753,(R Z3985 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1893 109),(R u63 (R u61 Z3135 61) 63),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4109 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z314,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3620⟩,⟨Z525,Z1349,(R u127 Z2425 127),Z3900⟩,⟨Z690,(R (R Z1653 u94 94) u95 95),(R u126 Z2799 126),Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4139 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,Z1988,Z3335⟩,⟨Z344,Z1196,(R Z2217 u123 123),Z3703⟩,⟨Z551,Z1399,(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨Z772,(R u98 Z1742 98),Z2901,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,(R u18 Z983 18),Z2026,Z3467⟩,⟨Z406,Z1224,Z2258,Z3774⟩,⟨Z593,Z1428,(R Z2641 u123 123),(R Z3945 u93 93)⟩,⟨Z789,(R Z1795 u97 97),(R (R Z2960 u123 123) u125 125),(R Z4050 u93 93)⟩⟩,⟨⟨Z276,(R (R Z1071 u93 93) u117 117),(R Z2089 u45 45),Z3560⟩,⟨(R u65 Z450 65),(R Z1282 u93 93),(R (R u109 Z2326 109) u125 125),Z3849⟩,⟨Z620,(R u61 Z1465 61),Z2690,Z3969⟩,⟨Z815,(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4115 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),(R u98 Z1938 98),(R u127 Z3260 127)⟩,⟨Z329,Z1165,(R u98 Z2158 98),Z3637⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨(R Z720 u94 94),(R (R Z1657 u95 95) u128 128),(R u127 Z2841 127),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,Z951,Z2006,Z3357⟩,⟨Z349,Z1202,(R Z2222 u123 123),Z3721⟩,⟨Z557,Z1404,(R (R Z2615 u55 55) u59 59),Z3928⟩,⟨(R Z776 u95 95),Z1763,(R Z2910 u128 128),Z4035⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z998 82),Z2040,Z3493⟩,⟨(R u1 Z421 1),Z1228,(R Z2271 u112 112),Z3791⟩,⟨Z599,Z1433,(R Z2645 u123 123),(R Z3952 u112 112)⟩,⟨Z793,(R u34 Z1800 34),Z2981,(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨Z288,(R u18 Z1081 18),(R u109 Z2102 109),Z3577⟩,⟨Z486,(R u18 Z1293 18),Z2342,Z3861⟩,⟨(R Z643 u45 45),Z1501,Z2696,Z3975⟩,⟨(R Z826 u112 112),(R u98 Z1841 98),Z3111,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z912 82),(R u98 Z1948 98),Z3319⟩,⟨Z333,(R Z1180 u95 95),Z2179,Z3644⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),Z2488,(R Z3913 u117 117)⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R Z2855 u117 117),Z4009⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4153 u117 117),(R Z164 u2 2),(R Z164 u2 2)⟩,Z962,Z2010,Z3437⟩,⟨Z391,Z1213,Z2229,Z3747⟩,⟨Z561,Z1413,Z2621,Z3933⟩,⟨Z780,Z1779,(R u61 Z2918 61),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1008 82),Z2047,Z3500⟩,⟨(R u65 Z434 65),Z1232,(R u109 Z2303 109),Z3823⟩,⟨Z612,Z1439,Z2664,Z3957⟩,⟨Z797,(R u34 Z1812 34),(R u126 Z2997 126),(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1103 82),Z2117,Z3591⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R u126 (R u109 Z2363 109) 126),Z3868⟩,⟨(R u109 Z651 109),Z1514,(R u61 Z2708 61),Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u45 45),(R (R Z3120 u123 123) u128 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4135 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z922,(R (R Z1979 u47 47) u55 55),Z3325⟩,⟨Z340,Z1187,(R (R Z2196 u47 47) u59 59),Z3684⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z4013⟩⟩,⟨⟨⟨Z184,(R Z4158 u117 117),Z184,Z184⟩,Z967,Z2019,Z3462⟩,⟨Z401,Z1217,Z2242,Z3761⟩,⟨Z565,Z1424,Z2632,Z3938⟩,⟨Z784,Z1790,Z2947,(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1021,(R Z2061 u112 112),Z3540⟩,⟨(R u65 Z443 65),Z1248,(R u109 Z2320 109),Z3831⟩,⟨Z616,Z1446,Z2679,Z3962⟩,⟨Z808,(R u98 Z1827 98),Z3007,Z4065⟩⟩,⟨⟨Z305,(R u82 Z1121 82),(R u34 Z2134 34),Z3616⟩,⟨Z518,(R u82 Z1323 82),(R u126 Z2375 126),Z3896⟩,⟨(R Z665 u93 93),(R (R Z1629 u31 31) u64 64),(R Z2778 u62 62),(R Z3986 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u117 117),(R u63 (R u61 Z3137 61) 63),(R Z4105 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
