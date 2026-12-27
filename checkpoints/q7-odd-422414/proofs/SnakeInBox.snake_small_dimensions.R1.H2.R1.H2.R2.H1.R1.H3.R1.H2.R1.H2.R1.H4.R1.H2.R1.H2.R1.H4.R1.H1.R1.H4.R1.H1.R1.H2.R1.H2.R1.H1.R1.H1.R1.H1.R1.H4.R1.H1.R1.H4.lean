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
private def s2568089 : Store4 := (node (node (node (node (node (lf 1138823) (lf 131407143526567) (lf 1138823) (lf 1138823)) (node (lf 12550643867) (lf 86871887822876) (lf 12550643867) (lf 12550643867)) (lf 62126769446959) (lf 125358554317000)) (node (node (lf 13624369291) (lf 134156727894194) (lf 13624369291) (lf 13624369291)) (node (lf 4362330141) (lf 117658348077086) (lf 4362330141) (lf 4362330141)) (lf 1515701) (lf 15906611405)) (node (node (lf 10403111059) (lf 2007261) (lf 10403111059) (lf 10403111059)) (node (lf 1400995) (lf 133052584837166) (lf 1400995) (lf 1400995)) (lf 136901614297257) (lf 1540279456911474710)) (node (node (lf 100615985488007) (lf 105562780467216) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416524455) (lf 117660629778496) (lf 12416524455) (lf 12416524455)) (lf 1532077) (lf 122060556353690))) (node (node (node (lf 1335435) (lf 136904835915945) (lf 1335435) (lf 1335435)) (node (lf 12550660251) (lf 102265050841116) (lf 12550660251) (lf 12550660251)) (lf 106114751733905) (lf 14564270279)) (node (node (lf 87420906365067) (lf 16712114419) (lf 87420906365067) (lf 87420906365067)) (node (lf 6509813777) (lf 12215148598) (lf 6509813777) (lf 6509813777)) (lf 101167352135846) (lf 114912858284177)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 1417379) (lf 15369420854) (lf 1417379) (lf 1417379)) (lf 136902151184553) (lf 1777753)) (node (node (lf 7896026202252887867526) (lf 9664544784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816082649227) (lf 13825294414) (lf 102816082649227) (lf 102816082649227)) (lf 12953428125) (lf 1810645))) (node (node (node (lf 11208417415) (lf 1080994217999302828) (lf 11208417415) (lf 11208417415)) (node (lf 990878240020267148) (lf 15369207836) (lf 990878240020267148) (lf 990878240020267148)) (lf 8855234388183685070992) (lf 15638143177)) (node (node (lf 96217938911371) (lf 1693419988130136120) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362313745) (lf 1335392) (lf 4362313745) (lf 4362313745)) (lf 1515577) (lf 16309199059)) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (node (lf 1876149) (lf 117660227125306) (lf 1876149) (lf 1876149)) (lf 1531963) (lf 136903762043081)) (node (node (lf 972878684850667668) (lf 10939990040) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15906250925) (lf 868448) (lf 15906250925) (lf 15906250925)) (lf 1417373) (lf 1826975))) (node (node (node (lf 10403045515) (lf 1085498367650955440) (lf 10403045515) (lf 10403045515)) (node (lf 122056462254230) (lf 95668115193886) (lf 122056462254230) (lf 122056462254230)) (lf 133603213598867) (lf 14027432139)) (node (node (lf 114908697059469) (lf 942187) (lf 114908697059469) (lf 114908697059469)) (node (lf 6509764625) (lf 105564793733166) (lf 6509764625) (lf 6509764625)) (lf 136901614297269) (lf 14564368595)) (node (node (lf 100615582834823) (lf 10939924496) (lf 100615582834823) (lf 100615582834823)) (node (lf 127005875364007) (lf 12483117114) (lf 127005875364007) (lf 127005875364007)) (lf 12953542829) (lf 977398781112287384)) (node (node (lf 87421711769739) (lf 117657945423896) (lf 87421711769739) (lf 87421711769739)) (node (lf 1071953480082833550) (lf 15435907174) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12953518256) (lf 1876195)))) (node (node (node (node (lf 1204359) (lf 127008828350631) (lf 1204359) (lf 1204359)) (node (lf 102815008776339) (lf 10940022812) (lf 102815008776339) (lf 102815008776339)) (lf 106114751783081) (lf 56630687948871)) (node (node (lf 13624500363) (lf 134156727763122) (lf 13624500363) (lf 13624500363)) (node (lf 6509813789) (lf 10603986974) (lf 6509813789) (lf 6509813789)) (lf 2007221) (lf 1695823)) (node (node (lf 12013723795) (lf 16376496348) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 102266795671606) (lf 1466531) (lf 1466531)) (lf 136901614297241) (lf 999917878962176198)) (node (node (lf 118208171532423) (lf 117657408552976) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416589993) (lf 12885688384) (lf 12416589993) (lf 12416589993)) (lf 1532061) (lf 122060556288154))) (node (node (node (lf 1335443) (lf 136905372803273) (lf 1335443) (lf 1335443)) (node (lf 12550627475) (lf 105563585773596) (lf 12550627475) (lf 12550627475)) (lf 132504104607913) (lf 14564335817)) (node (node (lf 87420906365063) (lf 16443662549) (lf 87420906365063) (lf 87420906365063)) (node (lf 6510092319) (lf 12483584058) (lf 6510092319) (lf 6510092319)) (lf 101167352135830) (lf 132505178579089)) (node (node (lf 86321931657363) (lf 3522881) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482915) (lf 12214681654) (lf 1482915) (lf 1482915)) (lf 136902151184537) (lf 66526963769431)) (node (node (lf 1253401) (lf 133050571571216) (lf 1253401) (lf 1253401)) (node (lf 783720904639398026) (lf 14362083414) (lf 783720904639398026) (lf 783720904639398026)) (lf 1581229) (lf 1810637))) (node (node (node (lf 13355901063) (lf 16175194343) (lf 13355901063) (lf 13355901063)) (node (lf 1302559) (lf 10469851164) (lf 1302559) (lf 1302559)) (lf 133603213615283) (lf 14564270217)) (node (node (lf 96217938911367) (lf 136905574121688) (lf 96217938911367) (lf 96217938911367)) (node (lf 6509797393) (lf 1335402) (lf 6509797393) (lf 6509797393)) (lf 66524816023607) (lf 16309215443)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 1026919682631073954) (lf 12483035194) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 12550758555) (lf 136903762026649)) (node (node (lf 972878684850667656) (lf 100065759117336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1417357) (lf 16241279072) (lf 1417357) (lf 1417357)) (lf 864793395117523100) (lf 14967038111))) (node (node (node (lf 11476787339) (lf 1085497268139327664) (lf 11476787339) (lf 11476787339)) (node (lf 122056462254222) (lf 100066161770526) (lf 122056462254222) (lf 122056462254222)) (lf 6863008549520194945170) (lf 14832738507)) (node (node (lf 936828446616682632) (lf 942139) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6510092313) (lf 113261375242286) (lf 6510092313) (lf 6510092313)) (lf 106115288719529) (lf 16443449557)) (node (node (lf 100615985488019) (lf 95667175669776) (lf 100615985488019) (lf 100615985488019)) (node (lf 127005875298439) (lf 131953878499386) (lf 127005875298439) (lf 127005875298439)) (lf 12953542813) (lf 14832787611)) (node (node (lf 10671595675) (lf 10201333784) (lf 10671595675) (lf 10671595675)) (node (lf 1071952929991475342) (lf 16107044970) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1679561) (lf 1908965)))) (node (node (node (node (lf 1335431) (lf 1071984270166769830) (lf 1335431) (lf 1335431)) (node (lf 10671579283) (lf 95667980976156) (lf 10671579283) (lf 10671579283)) (lf 97318524493969) (lf 963883583378350214)) (node (node (lf 86321394720907) (lf 133605831098546) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362330137) (lf 10604068894) (lf 4362330137) (lf 4362330137)) (lf 1499191) (lf 122609439662223)) (node (node (lf 14161207443) (lf 1958111) (lf 14161207443) (lf 14161207443)) (node (lf 1859747) (lf 105565330604086) (lf 1859747) (lf 1859747)) (lf 106115288703129) (lf 999917878962176150)) (node (node (lf 118209782210711) (lf 9664462864) (lf 118209782210711) (lf 118209782210711)) (node (lf 15637881001) (lf 12885770304) (lf 15637881001) (lf 15637881001)) (lf 12953493661) (lf 120960373571738))) (node (node (node (lf 89070240874630) (lf 136904835670185) (lf 89070240874630) (lf 89070240874630)) (node (lf 12550627467) (lf 117658213859356) (lf 12550627467) (lf 12550627467)) (lf 132503030800529) (lf 15638077641)) (node (node (lf 96217938927759) (lf 16443662517) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362313753) (lf 12886237248) (lf 4362313753) (lf 4362313753)) (lf 101167352037526) (lf 132505178546321)) (node (node (lf 954862087519248530) (lf 3359063) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482921) (lf 105565599039546) (lf 1482921) (lf 1482921)) (lf 9150449853405433594024) (lf 66526426882073)) (node (node (lf 828746454143238280) (lf 85772107743256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1417387) (lf 15369683030) (lf 1417387) (lf 1417387)) (lf 1581213) (lf 1810589))) (node (node (node (lf 92919001325703) (lf 16040911023) (lf 92919001325703) (lf 92919001325703)) (node (lf 87421510402190) (lf 133051376877596) (lf 87421510402190) (lf 87421510402190)) (lf 102816619585683) (lf 15638012041)) (node (node (lf 113810124955783) (lf 136905574121656) (lf 113810124955783) (lf 113810124955783)) (node (lf 6510092317) (lf 16241680498) (lf 6510092317) (lf 6510092317)) (lf 66524279136281) (lf 133605092909203)) (node (node (lf 87421443301511) (lf 83572547584016) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617059377319) (lf 15369453626) (lf 100617059377319) (lf 100617059377319)) (lf 102816283967642) (lf 136903761928345)) (node (node (lf 972878684850651272) (lf 102264782405656) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1941677) (lf 1876074) (lf 1941677) (lf 1941677)) (lf 1581121) (lf 14966972575))) (node (node (node (lf 13624270987) (lf 134706483585203) (lf 13624270987) (lf 13624270987)) (node (lf 122056462221454) (lf 102265185058846) (lf 122056462221454) (lf 122056462221454)) (lf 12416622771) (lf 15906480331)) (node (node (lf 936845489248239752) (lf 876603) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6510092305) (lf 11677728814) (lf 6510092305) (lf 6510092305)) (lf 106115288719513) (lf 14564368533)) (node (node (lf 118208171532435) (lf 100065222246416) (lf 118208171532435) (lf 118208171532435)) (node (lf 8486285992611741450374) (lf 133053390143546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581243) (lf 14161633435)) (node (node (lf 10537361555) (lf 10201415704) (lf 10537361555) (lf 10537361555)) (node (lf 1450033) (lf 16241279082) (lf 1450033) (lf 1450033)) (lf 1876169) (lf 1941733)))) (node (node (node (node (lf 1204363) (lf 136904835915977) (lf 1204363) (lf 1204363)) (node (lf 10671579275) (lf 100066027552796) (lf 10671579275) (lf 10671579275)) (lf 106114751766673) (lf 14027399367)) (node (node (lf 112710479126669) (lf 2007157) (lf 112710479126669) (lf 112710479126669)) (node (lf 6509813785) (lf 133051511095326) (lf 6509813785) (lf 6509813785)) (lf 101717107859607) (lf 114912858316945)) (node (node (lf 12013756563) (lf 1949918) (lf 12013756563) (lf 12013756563)) (node (lf 1384611) (lf 12214599734) (lf 1384611) (lf 1384611)) (lf 106115288604825) (lf 999917328870719638)) (node (node (lf 7895918115861830975622) (lf 15369109520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816082665643) (lf 133053792796736) (lf 102816082665643) (lf 102816082665643)) (lf 1581237) (lf 122059885199514))) (node (node (node (lf 10134610055) (lf 16175177933) (lf 10134610055) (lf 10134610055)) (node (lf 10537361549) (lf 10469769244) (lf 10537361549) (lf 10537361549)) (lf 8855301943827497320616) (lf 14027399305)) (node (node (lf 113810124972175) (lf 2039929) (lf 113810124972175) (lf 113810124972175)) (node (lf 6509797401) (lf 14362632278) (lf 6509797401) (lf 6509797401)) (lf 100617260679318) (lf 1728595)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 1876141) (lf 113262180548666) (lf 1876141) (lf 1876141)) (lf 9150449853405299277976) (lf 136903762043093)) (node (node (lf 972861642219094152) (lf 86871619387416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1450157) (lf 14362165334) (lf 1450157) (lf 1450157)) (lf 1482909) (lf 1827031))) (node (node (node (lf 92919001391241) (lf 132507057660081) (lf 92919001391241) (lf 92919001391241)) (node (lf 999886538786652302) (lf 10940039198) (lf 999886538786652302) (lf 999886538786652302)) (lf 133603213631667) (lf 113263389532298)) (node (node (lf 113811198828687) (lf 136905573990584) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362280977) (lf 102266258800686) (lf 4362280977) (lf 4362280977)) (lf 66524816023577) (lf 16309182611)) (node (node (lf 100615985504407) (lf 85771570872336) (lf 100615985504407) (lf 100615985504407)) (node (lf 127005875314855) (lf 126456320278586) (lf 127005875314855) (lf 127005875314855)) (lf 12953542837) (lf 1117012018962530504)) (node (node (lf 87421711769747) (lf 105563317338136) (lf 87421711769747) (lf 87421711769747)) (node (lf 1433647) (lf 16644874360) (lf 1433647) (lf 1433647)) (lf 175926222979120) (lf 126459139874978))) (node (node (node (lf 11476885643) (lf 134156727894226) (lf 11476885643) (lf 11476885643)) (node (lf 2080612377) (lf 105563719991326) (lf 2080612377) (lf 2080612377)) (lf 1482931) (lf 15906513101)) (node (node (lf 10134659219) (lf 2007277) (lf 10134659219) (lf 10134659219)) (node (lf 1368227) (lf 11677810734) (lf 1368227) (lf 1368227)) (lf 101717107875993) (lf 1540279456911474758)) (node (node (lf 118209782145171) (lf 102264245534736) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879653543) (lf 136351925076026) (lf 11879653543) (lf 11879653543)) (lf 1532085) (lf 122060556353738)) (node (node (lf 10537361547) (lf 133051108442136) (lf 10537361547) (lf 10537361547)) (node (lf 35737416622097) (lf 16643981418) (lf 35737416622097) (lf 35737416622097)) (lf 1876181) (lf 2007269)))))
set_option maxRecDepth 65536 in
private def p2568089 : Prog := (q (q (q (q (q (q (q (q (w 0x92a180c1b30385 0x6cc0ef42498492 0x69c0d481808497 0x47608e811a834f) (w 0x26a0d4c20b0465 0xabc006420b806e 0x42e08581788607 0x1fe03e807f0019)) (q (w 0x1fa182c16305a5 0x3203fc0810556 0xac400642ad855a 0xaae155800c8563) (w 0xc1e0fe81ff0485 0x93c126c2530499 0xaa6154800c84a7 0x34a184c1eb0301))) (q (q (w 0x26a157c2ed055e 0x14c04c42ed8062 0x8da041c0830617 0x7fc110430d8452) (w 0x2fc061812e861f 0xc4e11482208623 0x81218ac2290465 0x32102c0d9042a)) (q (w 0x7fc10f43118622 0x2fc06e431783f2 0x7ec0ff823481bb 0x62c0c882188633) (w 0x79c0cd81968433 0x6f4026419b83c2 0xd601a809c837b 0x2620f4c1e90611)))) (q (q (q (w 0x48c1214309808a 0x85e10b82108637 0x8c20f3c1b303cd 0x38406e431d839a) (w 0x9c4006431f8256 0xc8608f811a84e3 0x3210ac21503ed 0xa404d40c7818e)) (q (w 0xc9608b812e8647 0x5e2193c11702a9 0x7e40fb432981de 0x8cc072823683ef) (w 0xcae08b8224846f 0x7840ef8021032d 0xcb608b82208043 0x252197c07b0135))) (q (q (w 0x4c0e240958052 0xbc14c40138386 0x8a412141c384b6 0x2ac05e81c284b7) (w 0x10e02180988387 0x3aa0fbc0c503ed 0x30c08d40eb8182 0x8460fe82108237)) (q (w 0x79a08ec0c30239 0x31410a41e783de 0x7f60fe8216842b 0x3210bc0c30641) (w 0x32c00640bf817e 0x316062800c8197 0x32060c0c10019 0x32400640c38186))))) (q (q (q (q (w 0xa5e14b800c8193 0x3215ac2b50019 0xacc00642838506 0x3612c800c8567) (w 0x34a002c00501a5 0x2c06940098012 0x34e0fc82148017 0x30a0fec19f03f9)) (q (w 0x3aa10ac009000a 0x70212cc15501da 0x842129c23104a6 0x6c075432181ea) (w 0x4d402882528663 0x4d6015809c80a3 0x4460bc80ef0221 0xae2129c3210485))) (q (q (w 0x28c055828502da 0xcce11682208643 0xb061608239057d 0x22414280a30531) (w 0xadc0f083358102 0xa6219bc2bf047a 0xc8619b81f10642 0x674121821d04b1)) (q (w 0x78a0eec19703ba 0x8f415b81dd066a 0x2ac15c41dd857e 0x26c10ec29902ba) (w 0x77404681e3003a 0x68c15f823d056e 0x87200ec2c10642 0x8f415b801d03e2)))) (q (q (q (w 0x904111401d857e 0x57405a82b88347 0xadc00e81ed050a 0x88200ec2bf047a) (w 0x4a2089c22d0226 0xfc02641dd822e 0xaf201fc07300ea 0x73c0c0401d803a)) (q (w 0x74c0c0407583a2 0x1f40f041cf83aa 0x74608a812e80fb 0x6760d0819d03bd) (w 0x1d40ce81eb04b5 0x79203ac1b303de 0x804123419d832e 0x7c404d41a183e2))) (q (q (w 0xa1414c808103a7 0x96a040c0b50156 0x26a0f2c181041e 0x70c040402f805e) (w 0x70e0d9821e8103 0xadc040815d0571 0x7415d82bf047a 0x17c0e2401d857a)) (q (w 0x6dc03e4081836a 0x6d602d809880fb 0x2fa0f5c0570139 0xaa2107c011008a) (w 0x2d4163421d80ee 0x87603c821c845b 0xa1c142c0b3058d 0x2c00482a88533)))))) (q (q (q (q (q (w 0x87a15bc0050592 0x77a0dcc1bb0372 0xada0ddc1e30092 0x51c0bc42b78592) (w 0xada15dc1090573 0x7820a2c145028e 0x71c0e2818903d2 0x7160d982248313)) (q (w 0x26a02ec05d0131 0xc6417b42bd810e 0x1ec0f681e2857f 0x400380688583) (w 0x2400282aa80d3 0x21418542c985aa 0xb2600582c885ef 0xab201ac1f50069))) (q (q (w 0xcc065430b8066 0xc418543198062 0xd401b80dc8617 0x3d41214035813a) (w 0x17603b805c806f 0xcc01680310019 0x84e10981f681bb 0x5403981bd00d9)) (q (w 0xc240cd401580aa 0xa92036c00703e2 0x66e14e8073847a 0x6020dec0bb04dd) (w 0x73402841ad835a 0xb7c0e6827480a3 0xc8609d81788613 0x21c05f41038206)))) (q (q (q (w 0x7641194335810a 0x5f40ff817f03f6 0x41c08482b682ff 0x7ee0f68286820f) (w 0x8ce02980550551 0xc02078c0f103f9 0x4f40a241fd83de 0xb060f882c0828b)) (q (w 0xba119c0570465 0x7c4197402f83ea 0x85600582148603 0xbda197c0550269) (w 0x7d401a42f783e2 0x560668014806b 0x52036c08500d9 0xb5416440158006))) (q (q (w 0xb260f88246819b 0x6d211ac2290469 0x2bc14542d580ee 0xce602b8098866f) (w 0x31219dc2010441 0x7e400280090016 0x774008812a867b 0x48c1964011822e)) (q (w 0x7c01181e68247 0x2400282b2803f 0x3020f3c2f50016 0xba217ac00b000a) (w 0x79a167c2cf047a 0x33606682e9847a 0xbf216ec23905b9 0xb6211dc23d0476))))) (q (q (q (q (w 0x95211dc23b05ba 0x3216cc0b3015e 0x6cc0c4400d8012 0x62c0fe418983de) (w 0x3c04c4187830e 0x3ae06980ea83df 0xc8a0fec02d0135 0x8f417742dd80f2)) (q (w 0x2d417542fd85a2 0x87c0db811a867f 0x6ae0d581ac843f 0xb920d6c00905e9) (w 0x4a217ac2e70472 0x8f41654341817e 0xd0e0f8829c8597 0xb921a2c1f10545))) (q (q (w 0xbc21a3c2cd047a 0xd2e1698349847a 0xa4a1a6c23d04d1 0x8f417f434f847a) (w 0x57e0af800885ff 0x36002800b0019 0xc121a0c0c30681 0x2ac050828f02a2)) (q (w 0x95a182c0ab0696 0x3121a8c0b5017a 0xa021a9c1f701b6 0xc140b181f1016a) (w 0x14005828286ab 0xd541a140098012 0x1e404a400b860a 0x2c1828072812b)))) (q (q (q (w 0xc141a2400b83e2 0x28c145400b8016 0x8f4166816300e7 0x7c4171829f05ca) (w 0x28c149400b8016 0x28c14e4305854a 0xc1411e829d8512 0xd0e00581f102da)) (q (w 0xd160b581670199 0x95a17fc2ff05bd 0xd0a1aac0a30152 0xb0a1abc00b02ba) (w 0x8f416942c38596 0xd5e1ab834a8597 0xd5c005c15d0015 0x4b602b812c86b3))) (q (q (w 0xb6a0dec0ab0379 0x99c00642db847a 0x9b405c8256801b 0x4ec085426785b2) (w 0x4ee10a83128217 0xc340dc820d03b1 0x5741a241b9846a 0xb5c11e82f883b3)) (q (w 0x71e10181c6841b 0x66a101c20103ed 0x9f216bc15d014e 0xb5c13ac275047a) (w 0x59c084800885af 0xd540bc83290522 0xb5c09e816d0146 0xa4400442d78336))))))) (q (q (q (q (q (q (w 0xa460ae82d68013 0xaf216bc33b0591 0x18409a42bd8052 0x21c18b818885b3) (w 0x2140da41898366 0xaf60f882bc836b 0xc820dcc1f70371 0x37c09642f98212)) (q (w 0x5b40bc811104ce 0x4f40b6826681bf 0x37e07b829101be 0x37c0b5810b0199) (w 0x33206fc15d02ce 0x57406f816b05f2 0xc2416840df82ce 0xbbc0e6827c8217))) (q (q (w 0x37e06f834a8223 0x4b616881cb05a5 0x37e0ae80df0039 0x442096c12d05bd) (w 0x42e08582ff047a 0x5ac081815d0199 0x6b206fc16701be 0x2e413040e781ce)) (q (w 0xc2c05e80dc8207 0x45c18f832481bb 0xb6016809c8223 0x96209ec16102bd) (w 0x9da0afc1150082 0x32c17441038206 0x73615580c70192 0x6b2039c073053d)))) (q (q (q (w 0x1140ff81d101aa 0xa0206ac32b065a 0x1ce03980b50156 0x9620e8c1ed03c1) (w 0x12411241e18186 0x2ec12a4047808e 0x2cc1304049817a 0x39a12ac3510516)) (q (w 0x38e07c80fb01c6 0xd040978057029d 0x32c06380bf0186 0x18e03181348187) (w 0x32e05680b704ad 0x39e17880ab05c9 0xa9207cc0bd04d1 0x27c14f40fb81ce))) (q (q (w 0x9b204fc28b04ee 0x2ec13e40a5814a 0x3e4178413585ca 0x9ec05b826481f3) (w 0x28405240498092 0x4d609a82f0814b 0xb8c14780a10545 0x40c171407380e6)) (q (w 0x2b414041038092 0x27e04f80a504de 0x4ea052c2dd04e1 0xc1c0f2413b867a) (w 0x19a0d4c2290352 0xad2000c001000e 0x254197809900ee 0xac01482b480cf))))) (q (q (q (q (w 0x2f4033826a80ef 0x2ec13f80b5052a 0xad2033c0ab054e 0x19c029805505ba) (w 0xa9c13f829504d6 0x2ac05d80b5017a 0xb9c0ad823a80cf 0x14c15a409580ce)) (q (w 0x9fc13582bd00aa 0x25414a80af0166 0x28c0b6829480a7 0x14c04ac2a700ab) (w 0x252029c06705ce 0x14c03382e70132 0x19c02a82e6812b 0x9ac042807680ab))) (q (q (w 0x27403d82950166 0x14c04a8055054e 0x9340e0405385e6 0x55202ac24f035e) (w 0xf2020c1150082 0xb8a033c0ef01e6 0xbaa03bc2670092 0xa340a38279015e)) (q (w 0xb740418302812b 0xb82041c359065e 0x55c17e409d867e 0x5e40ad809481df) (w 0x56407782af0212 0x27604e809585fa 0x2ac13c80830541 0x27414682eb0176)))) (q (q (q (w 0x20e04a82fd05c2 0x2cc146815b05f9 0xbac13180bd05c2 0x12c04840838106) (w 0x2460d5821a8097 0x43a04ac21d0131 0x6b204ec0c9018e 0x102077c0e10242)) (q (w 0x7c00040f381da 0x7e19e830e8003 0x45c19380ed01de 0xcaa077c12101c2) (w 0x10402280f301d6 0x3bc0974007800e 0x442075c1170256 0x3ac02380d30402))) (q (q (w 0x45c0018007025e 0x1e10182468007 0x14a002c1610009 0x244134404786b2) (w 0x14e08080ff05f6 0xa4c0ae80b505e9 0x11c11c823b02c6 0x11e023823905e2)) (q (w 0x884120835903c5 0x3640af409183ee 0x83c19581f7018a 0x7e409e40d3808e) (w 0x6b206cc0d701a6 0x364110812303fe 0x4ac07681dd01ae 0x8c04880470022)))))) (q (q (q (q (q (w 0x77409580d302a6 0xc9a011c0470022 0x4ac0698023011a 0x46023801103ba) (w 0xa0c0ae80a10559 0x22403f808d052e 0x57404f402382a2 0x16602c806102c6)) (q (w 0x11c19380410046 0x30400182468047 0x5ec0ce400381d2 0x39410281a5030a) (w 0x7dc19e81a301c6 0x354022805f03f2 0x3a400180c1048a 0x54c0088121024e))) (q (q (w 0x8c023805901da 0xc00082588007 0x6023802302a6 0x74a001c01f0359) (w 0x402d80c10036 0x3b4001813f02a6 0x11c01180590242 0x1405f40018022)) (q (w 0xd4c110811303fe 0x384075808d0116 0x440238001064a 0x11c00383128003) (w 0x15418e400383e2 0x804002c227044a 0xbf402782c905ae 0xd1c09b80650216)))) (q (q (q (w 0x4ac02b827501be 0x11c094800305fe 0x1411040118002 0x4dc00881f7000b) (w 0x9d400182ff0216 0x13c032805705fa 0x37c1a381290256 0xcca008c001008e)) (q (w 0x7c4070814f000e 0x8bc008804701be 0x1ac09a401f80d6 0x2dc191825e8047) (w 0xd1c0f88023047a 0x16c03080c5010e 0x406f801f025e 0x4bc03282fd000a))) (q (q (w 0x4c40238001003e 0xcd404c40058022 0xccc0fb801f81b6 0x7c409780e1029e) (w 0x8e008804701be 0x13c032810b0009 0x8bc000806b0046 0x72c1a4812c800b)) (q (w 0xc42011c22f05fa 0x6240d980810026 0x7c402381c90046 0x71c0fb401380ae) (w 0x7da011c1c50366 0x10602382250342 0x8c411380070441 0x4c40f8824d049e))))) (q (q (q (q (w 0x15c09780130022 0x11c000800504ea 0x4bc0f8801e800f 0xd4167401f80ae) (w 0x6fc00f820d0306 0xbf402081af000e 0x15c09780130046 0x7c40028275027e)) (q (w 0x160088001008e 0x18406283230195 0x4bc0db81db03da 0x33413a8223006e) (w 0x50c18982290006 0x1417f81410272 0x7c406f83470022 0x88a001c001008e))) (q (q (w 0x14a002c22b0362 0xb2a003c10105b6 0x461a380e70156 0x42009c34d04bd) (w 0x4001819b01be 0xe00a80c68003 0x4c4099834703b2 0x84c10c81a8802b)) (q (w 0x67c07882110302 0x96c0028307006e 0x7e02383130452 0x762002c005008d) (w 0x2e41a382750572 0x94c0d58013017a 0x8fc078819f060e 0x51c01f40238696)))) (q (q (q (w 0x7640b68275006b 0xde1a58011014e 0x1440d381af0041 0x5b401a827504ce) (w 0x6040c7818b03b2 0x6ac003801c806b 0x3f40e0804f005a 0x9340108177035e)) (q (w 0x94412781a70492 0x4cc05e82310026 0xdc0cd8035068e 0x6340c380830396) (w 0x11c0c0818b031e 0xc6c183834b0586 0x532003c243044e 0x1bc038801703b2))) (q (q (w 0x93c12681c1009e 0x21c02680150462 0xb0c02882750582 0x5c0ec401585fe) (w 0x540cd8011006e 0x14413a834b0396 0xa00ac2ff0586 0x7640b68147010e)) (q (w 0x2f405483470336 0x14413a80150026 0x78c04181d7035e 0x66412581df0376) (w 0x90c113800702f6 0xb0c02380230636 0x732001c2ff0696 0x561978007857a)))))))) (q (q (q (q (q (q (w 0x400f80050005 0xe1a782888003 0x2bc13a82f70029 0x28c0cd80b30026) (w 0xc0f68000800b 0xa000c34b000a 0x5600880a302da 0x61a583430001)) (q (w 0x560cd80150695 0x9c012802f032d 0xac014809c803f 0xf401d8105021a) (w 0x5bc0668017003e 0x66c03d82c102e2 0x11c03e816d0022 0xd5c002800303da))) (q (q (w 0x7e0b683468023 0xc0088013017a 0x7a008c357000a 0xc00882750176) (w 0x41a58357000a 0x304105806c8003 0x26c00d800f0662 0x1cc04481550132)) (q (w 0x40b1815d02c2 0xaca000c0010016 0x7c40da4003857a 0x2e0fa820a800b) (w 0x3e0f8807b0131 0x70a009c0f504b5 0x5ca00dc1e903f2 0x33c0bf82bf0296)))) (q (q (q (w 0x7b40f4801b01a2 0x6e0238229045e 0x4ec0a481ed02e5 0x1da00fc121008e) (w 0x5c40b5802180ce 0x7540c58193003e 0x8200fc01b02fa 0x5ac0b88195031a)) (q (w 0x48411482370276 0x7c18a801b02fa 0x7dc10f4021808e 0x992011c0470002) (w 0x95414782e30162 0x840a18022804f 0x8a400f8315040e 0x7e023801b0242))) (q (q (w 0x7c11a81910619 0x4200dc0470036 0x96c0e7834b033e 0x408f8215046e) (w 0x8a400d83070026 0x8240dc4011808e 0x85411b8075046a 0xc1c0098001023e)) (q (w 0x4402382290036 0x47403e81728023 0x85400881490282 0x11c0098001023e) (w 0x461ab801b060e 0x9da009c3590671 0x6e136827b016a 0xc0200fc0ad051d))))) (q (q (q (q (w 0x8603d81f103de 0x8e03c8029012d 0x6f2016c1f300b9 0x9c2017c27b03e2) (w 0xb616e8063005a 0x292011c0690045 0x74201ac2d905aa 0x8c0108271008a)) (q (w 0x1ec04c8049006a 0x6c017827b037a 0x6c017802d02ea 0x9ec0ba8049037a) (w 0x8e04382ec8037 0x11a00dc01b04ed 0x1f4023402d8232 0xd61198094805f))) (q (q (w 0xde055815d0589 0xf614380af058d 0x9cc16380af03f5 0x5e40b38106807f) (w 0x972020c16b028a 0xb1401f8041050a 0x8ca01fc1fb045a 0x9604b803b004a)) (q (w 0xb1c14d80370585 0x87402582a8806f 0x26c01c80290056 0xe4197821c8073) (w 0xec04780248073 0xac01a40258072 0xada012c0250052 0x5e00b817102de)))) (q (q (q (w 0xdc00b83590049 0x1041624017807e 0x5e00b8287045a 0x9600b803d04e5) (w 0x5b416280bb058d 0x5e012801704e6 0x5b416280bd058d 0x97414c801704ba)) (q (w 0x2d41694017802e 0x7a012c2cd0512 0xcdc171401f8176 0x2200dc01b003e) (w 0xac2004c00d0166 0x36018803301ba 0x3a00fc2170001 0x37c10b400f80ae))) (q (q (w 0xc606f80c28057 0x2201ac30505e1 0x214021400982da 0x5741ab802b8056) (w 0xaec0f340378002 0x9a413e816902ca 0xa9401a80a9014e 0xbc00f4035806e)) (q (w 0xbdc0108006803f 0xb40108002800f 0x3e405a8293000e 0xd417280fb026a) (w 0x7b400f40038002 0xc1a5400786b2 0xc178401f847a 0x7b4017811a8007)))))) (q (q (q (q (w 0x37c14e800102ce 0xd6400f82d30126 0xac000401f8336 0xd64011400186b2) (w 0x8e1ac832e8043 0xb72015c35905a9 0xd6416c402d86b2 0xd61ac81fc805f)) (q (w 0x7201bc35903d5 0xc6400e40338066 0xee07b81e08073 0x7201ac0350039) (w 0x3400e400b8016 0x76010801c801b 0x1a000c001003d 0x8f40124007824a))) (q (q (w 0xe0018001000e 0x1e015802d0061 0xdc00c80050061 0x1c000801b0026) (w 0xc00b8015005e 0x9c0078102800b 0x5400180170002 0x574000c011000a)) (q (w 0x160b180008007 0x2003c0890001 0x1403940018076 0x22008c003001f) (w 0xe415880c70192 0x74c0368033001a 0x1c00e800b006a 0xa400040098022)))) (q (w 0x6a000c00903a6 0x2004c003000a 0x2401182f7000e 0x140134001801e) (w 0x30002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568089 : (runProg 5 (evenMask 217) (s2568089,get4 s2568089 0) p2568089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h16 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u66 := Z3894
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 Z654 109),Z3940,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1191,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨⟨(R u65 Z238 65),(R (R Z2960 u123 123) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u16 Z780 16),Z3970,(R u16 Z780 16),(R u16 Z780 16)⟩,(R u94 (R u82 Z1325 82) 94),(R u98 Z1948 98)⟩,⟨⟨(R u65 Z443 65),(R u126 (R u94 Z3222 94) 126),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z4031,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1429,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨Z555,Z3903,Z555,Z555⟩,⟨(R u82 Z998 82),Z4068,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u126 (R u94 Z1535 94) 126),(R (R u109 Z2325 109) u125 125)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 Z660 109),Z3945,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1225,(R u98 Z1827 98)⟩,⟨⟨Z328,(R u126 Z2992 126),Z328,Z328⟩,⟨(R u16 Z786 16),Z3984,(R u16 Z786 16),(R u16 Z786 16)⟩,(R (R Z1389 u95 95) u123 123),Z2044⟩,⟨⟨(R u65 Z450 65),Z3339,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z902 82),Z4043,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1438,Z2223⟩,⟨⟨Z562,(R Z3913 u117 117),Z562,Z562⟩,⟨Z1063,(R Z4109 u117 117),Z1063,Z1063⟩,(R u94 Z1540 94),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2802 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z719 u80 80),Z3954,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1231,(R u98 Z1839 98)⟩,⟨⟨Z340,(R (R Z3094 u59 59) u64 64),Z340,Z340⟩,⟨(R u16 Z791 16),(R Z4000 u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,Z1394,(R u109 Z2096 109)⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,⟨(R u82 Z914 82),Z4054,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1447,Z2257⟩,⟨⟨(R Z614 u80 80),Z3921,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z1115 82),(R (R Z4136 u112 112) u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u126 (R u94 Z1546 94) 126),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z2910 u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z773 u80 80) u95 95),Z3963,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,Z1280,(R u98 Z1932 98)⟩,⟨⟨Z383,(R u63 (R u61 Z3135 61) 63),Z383,Z383⟩,⟨(R u16 Z795 16),Z4019,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1424,(R u98 Z2145 98)⟩,⟨⟨Z546,Z3899,Z546,Z546⟩,⟨Z961,(R Z4060 u117 117),Z961,Z961⟩,(R u94 Z1528 94),(R Z2271 u112 112)⟩,⟨⟨Z646,Z3929,Z646,Z646⟩,⟨(R Z1180 u95 95),(R Z4153 u117 117),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2636,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z656,Z3942,Z656,Z656⟩,Z1213,Z1763⟩,⟨⟨(R u65 Z239 65),(R (R Z2961 u123 123) u125 125),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u16 Z781 16),(R Z3972 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,(R u94 (R u82 Z1332 82) 94),Z1958⟩,⟨⟨(R u65 Z446 65),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z4034,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1430,(R Z2217 u123 123)⟩,⟨⟨Z556,Z3907,Z556,Z556⟩,⟨(R u82 Z1007 82),(R Z4070 u112 112),(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u126 (R u94 Z1536 94) 126),(R (R u109 Z2326 109) u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 Z663 109),Z3946,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1226,(R u98 Z1836 98)⟩,⟨⟨Z331,(R u126 Z2997 126),Z331,Z331⟩,⟨(R u16 Z787 16),Z3986,(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R Z1390 u95 95) u123 123),Z2053⟩,⟨⟨Z486,Z3619,Z486,Z486⟩,⟨(R u82 Z903 82),(R Z4045 u117 117),(R u82 Z903 82),(R u82 Z903 82)⟩,Z1439,Z2229⟩,⟨⟨Z565,Z3915,Z565,Z565⟩,⟨(R Z1072 u117 117),(R Z4115 u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u126 (R u94 Z1541 94) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z2837 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z724,(R Z3956 u117 117),Z724,Z724⟩,Z1268,(R u98 Z1840 98)⟩,⟨⟨Z343,(R (R Z3118 u123 123) u128 128),Z343,Z343⟩,⟨(R u16 Z792 16),(R Z4008 u117 117),(R u16 Z792 16),(R u16 Z792 16)⟩,Z1401,(R u109 Z2102 109)⟩,⟨⟨Z539,Z3881,Z539,Z539⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z4056 u112 112),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u94 Z1481 94),Z2265⟩,⟨⟨(R Z616 u80 80),Z3923,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z4138 u112 112),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,(R u94 Z1547 94),(R u127 Z2427 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z2911 u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z774 u80 80) u95 95),Z3964,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z1282,(R u98 Z1936 98)⟩,⟨⟨(R Z401 u80 80),(R u63 (R u61 Z3137 61) 63),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u16 Z796 16),Z4022,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1425,(R u98 Z2157 98)⟩,⟨⟨Z550,Z3900,Z550,Z550⟩,⟨Z963,Z4061,Z963,Z963⟩,(R u94 Z1529 94),(R u109 Z2309 109)⟩,⟨⟨(R u109 Z648 109),(R Z3931 u112 112),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R Z1181 u95 95),(R Z4158 u117 117),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2645 u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 Z657 109),Z3943,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1214,(R Z1794 u97 97)⟩,⟨⟨Z275,(R (R Z2964 u123 123) u125 125),Z275,Z275⟩,⟨(R u16 Z783 16),(R Z3976 u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1341,Z2002⟩,⟨⟨(R u65 Z447 65),(R u127 Z3260 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4035,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1432,(R Z2219 u123 123)⟩,⟨⟨Z557,(R Z3909 u112 112),Z557,Z557⟩,⟨(R u82 Z1011 82),(R Z4074 u117 117),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u94 Z1538 94),(R (R u109 Z2327 109) u125 125)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2693,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u109 Z664 109),Z3950,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1227,(R u98 Z1837 98)⟩,⟨⟨Z334,(R u126 Z2998 126),Z334,Z334⟩,⟨(R u16 Z789 16),Z3988,(R u16 Z789 16),(R u16 Z789 16)⟩,(R (R Z1392 u95 95) u123 123),Z2056⟩,⟨⟨(R Z510 u66 66),Z3716,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z907 82),Z4050,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1442,Z2233⟩,⟨⟨(R Z612 u80 80),Z3918,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z4117,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,(R u126 (R u94 Z1542 94) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨⟨Z175,(R u127 Z2850 127),Z175,Z175⟩,⟨(R (R Z771 u80 80) u95 95),Z3958,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,Z1273,(R u98 Z1841 98)⟩,⟨⟨Z344,(R (R Z3119 u123 123) u128 128),Z344,Z344⟩,⟨(R u16 Z793 16),Z4012,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1404,Z2106⟩,⟨⟨Z543,Z3895,Z543,Z543⟩,⟨Z948,Z4058,Z948,Z948⟩,(R (R Z1499 u95 95) u125 125),Z2269⟩,⟨⟨(R Z617 u80 80),Z3924,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z4144 u117 117),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,Z1606,(R u127 Z2428 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2948,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z775 u80 80) u95 95),Z3965,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,(R u82 Z1316 82),(R u98 Z1937 98)⟩,⟨⟨(R Z405 u80 80),(R u63 (R u61 Z3139 61) 63),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u16 Z797 16),(R Z4025 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,Z1426,(R u98 Z2158 98)⟩,⟨⟨Z551,Z3901,Z551,Z551⟩,⟨Z966,Z4062,Z966,Z966⟩,(R u126 (R u94 Z1530 94) 126),(R u109 Z2320 109)⟩,⟨⟨(R u109 Z651 109),(R Z3935 u117 117),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1182,(R Z4159 u117 117),Z1182,Z1182⟩,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2681,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 Z659 109),Z3944,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1222,(R u98 Z1826 98)⟩,⟨⟨Z288,Z2965,Z288,Z288⟩,⟨(R u16 Z784 16),Z3978,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1375,Z2041⟩,⟨⟨(R u65 Z449 65),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z901 82),(R Z4041 u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,Z1437,(R Z2222 u123 123)⟩,⟨⟨Z560,Z3911,Z560,Z560⟩,⟨Z1051,Z4076,Z1051,Z1051⟩,(R u126 (R u94 Z1539 94) 126),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2793 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 Z705 94),(R Z3952 u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,Z1230,(R u98 Z1838 98)⟩,⟨⟨Z335,Z3071,Z335,Z335⟩,⟨(R u16 Z790 16),Z3996,(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R Z1393 u95 95) u123 123),Z2064⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R u82 Z912 82),Z4053,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1446,Z2252⟩,⟨⟨(R Z613 u80 80),Z3919,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z4119 u117 117),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,(R u126 (R u94 Z1545 94) 126),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨⟨Z184,Z2901,Z184,Z184⟩,⟨(R Z772 u80 80),Z3962,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1274,(R (R Z1901 u97 97) u117 117)⟩,⟨⟨Z346,(R (R Z3120 u123 123) u128 128),Z346,Z346⟩,⟨(R u16 Z794 16),Z4018,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1413,(R u109 Z2109 109)⟩,⟨⟨Z544,Z3896,Z544,Z544⟩,⟨Z952,Z4059,Z952,Z952⟩,(R u94 Z1527 94),(R Z2270 u112 112)⟩,⟨⟨Z645,Z3925,Z645,Z645⟩,⟨Z1129,Z4150,Z1129,Z1129⟩,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z2959 u123 123) u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u16 Z778 16),Z3966,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u94 (R u82 Z1319 82) 94),(R u98 Z1943 98)⟩,⟨⟨(R u65 Z434 65),(R u126 (R u94 Z3221 94) 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z4029 u117 117),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1428,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨Z554,Z3902,Z554,Z554⟩,⟨(R u82 Z997 82),Z4063,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u126 (R u94 Z1533 94) 126),(R (R u109 Z2323 109) u125 125)⟩,⟨⟨(R u109 Z653 109),Z3937,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1190,(R Z4160 u117 117),Z1190,Z1190⟩,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568089 ok2568089)
