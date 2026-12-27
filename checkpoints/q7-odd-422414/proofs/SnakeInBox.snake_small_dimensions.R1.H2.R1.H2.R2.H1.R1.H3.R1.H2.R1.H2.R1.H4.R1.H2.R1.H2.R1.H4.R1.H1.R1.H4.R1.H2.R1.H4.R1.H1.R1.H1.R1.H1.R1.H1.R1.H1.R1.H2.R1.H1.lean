import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2088121 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (lf 15637815465) (lf 1053962173263995018) (lf 62129454243881)) (node (node (lf 43431850270727) (lf 119856968712216) (lf 43431850270727) (lf 43431850270727)) (lf 1466419) (lf 8855446076609906966728) (lf 132506722107568)) (node (node (lf 30238247673863) (lf 126457662455886) (lf 30238247673863) (lf 30238247673863)) (lf 1116998272785121432) (lf 53332287348761) (lf 139104664527037)) (node (lf 8117414157133615939732) (lf 696397) (lf 139103053766813) (lf 3244349))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (lf 128655344099466) (lf 15906611405) (lf 132506789159081)) (node (node (lf 927837190347636870) (lf 1523770) (lf 927837190347636870) (lf 927837190347636870)) (lf 133602945163411) (lf 118211795902611) (lf 134156727763122)) (node (node (lf 963870385950048390) (lf 133055537627226) (lf 963870385950048390) (lf 963870385950048390)) (lf 102816283967642) (lf 119311441666201) (lf 3449251)) (node (lf 88521223381137) (lf 113812943986823) (lf 1794263) (lf 3375433))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 96218744414351) (lf 936862535504150670) (lf 129207851638955)) (node (node (lf 7674566190327676371080) (lf 102266795671606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058197) (lf 14564368595) (lf 136905641320661)) (node (node (lf 10404224881745549475850) (lf 133057014022256) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 95507501207548606221221916) (lf 1558296054712582170) (lf 3522845)) (node (lf 1474728) (lf 7047159881) (lf 15101272225) (lf 3473751))) (node (node (node (lf 13624254603) (lf 117657408552976) (lf 13624254603) (lf 13624254603)) (lf 62125695639569) (lf 123709085573325) (lf 131957302051020)) (node (node (lf 14161207443) (lf 128655343566906) (lf 14161207443) (lf 14161207443)) (lf 16711688375) (lf 1540279456911376406) (lf 206716307144792)) (node (lf 51131384569877) (lf 4362592303) (lf 68725718605901) (lf 3522863)) (node (lf 127005338427527) (lf 58829979623499) (lf 1612345848116297798) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 6241755211) (lf 66528037642281)) (node (node (lf 9961593089371192508422) (lf 131951596797976) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439284424723) (lf 8855446076609906933904) (lf 64329148555315)) (node (node (lf 47832446984199) (lf 136353267253326) (lf 47832446984199) (lf 47832446984199)) (lf 32439015923739) (lf 66526963769429) (lf 139104597409980)) (node (lf 1318945) (lf 1745101) (lf 123709890863261) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 1695823) (lf 1080992019110232232)) (node (node (lf 44532435656719) (lf 1785946) (lf 44532435656719) (lf 44532435656719)) (lf 1089973376486105234) (lf 133605092909203) (lf 2007157)) (node (node (lf 48929945329673) (lf 128657893703776) (lf 48929945329673) (lf 48929945329673)) (lf 35738222026781) (lf 136903762026649) (lf 3383707)) (node (lf 123705863938193) (lf 127008023109831) (lf 1843297) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218677297294) (lf 53331750412361) (lf 1062978719843958954)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711974) (lf 14832836821) (lf 134706483601589)) (node (lf 102814874558603) (lf 103916399665309) (lf 121510733439131) (lf 3195173)) (node (lf 30239724199943) (lf 15638012103) (lf 1859683) (lf 3391835))) (node (node (node (lf 11476885643) (lf 128652524994576) (lf 11476885643) (lf 11476885643)) (lf 106114751783081) (lf 132505178595529) (lf 62129454063665)) (node (node (lf 7748434236364146507923) (lf 113262583201856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953493657) (lf 14564384967) (lf 16712114393)) (node (lf 103914654638235) (lf 1581121) (lf 68725987057741) (lf 3309875)) (node (lf 1035923583082487942) (lf 58829979607051) (lf 128108608643271) (lf 3309923)))) (node (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 7315628109) (lf 136905372803303)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (lf 11289920815357093109778) (lf 63228026200147) (lf 1666395641519685682)) (node (node (lf 100615582834823) (lf 128657222615126) (lf 100615582834823) (lf 100615582834823)) (lf 11584834533905444192282) (lf 53332287234073) (lf 3162371)) (node (lf 35736342732817) (lf 56630151028807) (lf 9298167940976811344076) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349415) (lf 1504246261309030414) (lf 59930564976683)) (node (node (lf 44533509398541) (lf 1966192) (lf 44533509398541) (lf 44533509398541)) (lf 7852171285) (lf 1089990970954113170) (lf 68727329415253)) (node (node (lf 119307280490633) (lf 128658296356966) (lf 119307280490633) (lf 119307280490633)) (lf 68723570860061) (lf 136903761928345) (lf 3490065)) (node (lf 123708011454617) (lf 963883583378350214) (lf 1585320401323098144) (lf 3457359))) (node (node (node (lf 2885804043) (lf 83572547584016) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 53331750412305) (lf 68726792478797)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 12282388647) (lf 16443416725) (lf 1135043461982863540)) (node (lf 981870491076804746) (lf 139101174472885) (lf 14698504347) (lf 3162407)) (node (lf 100617059377319) (lf 14027399305) (lf 194621209395299) (lf 3539291))) (node (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 132505178595473) (lf 1657386792259289136)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 16711688361) (lf 14430036119) (lf 68727329366077)) (node (lf 121506572230797) (lf 11806208975238779502624) (lf 105181121531399715324264476) (lf 3473719)) (node (lf 7046766631) (lf 120410416455883) (lf 127558852821158) (lf 3457383)))) (node (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 13758980237) (lf 136904835915945)) (node (node (lf 113811198697607) (lf 131951865233436) (lf 113811198697607) (lf 113811198697607)) (lf 133603213615283) (lf 63228026183699) (lf 134706483585203)) (node (node (lf 118209782145159) (lf 123159932829786) (lf 118209782145159) (lf 118209782145159)) (lf 103366643826858) (lf 119311441764505) (lf 3260675)) (node (lf 53328528744465) (lf 56630151012359) (lf 9298154428528259072156) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (lf 11142112670088899674126) (lf 14027448463) (lf 1630361895557480490)) (node (node (lf 114908697059469) (lf 100067235512366) (lf 114908697059469) (lf 114908697059469)) (lf 16443154611) (lf 6241853525) (lf 13724918087124272185396)) (node (node (lf 50029725442067) (lf 131957099724906) (lf 50029725442067) (lf 50029725442067)) (lf 68723839311917) (lf 1794139) (lf 3244315)) (node (lf 1008911880453062800) (lf 5436416071) (lf 15101305049) (lf 3342675))) (node (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 12013707411) (lf 117660227125306) (lf 12013707411) (lf 12013707411)) (lf 12953510069) (lf 48934106488855) (lf 2039929)) (node (lf 1286173) (lf 1135012671898730676) (lf 53332555817037) (lf 3522861)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 16242262243) (lf 3375457))) (node (node (node (lf 112159850864778) (lf 102264782405656) (lf 112159850864778) (lf 112159850864778)) (lf 132503030800529) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 954862087250813074) (lf 138551351017536) (lf 954862087250813074) (lf 954862087250813074)) (lf 1116998272919437480) (lf 66526426882133) (lf 1711436585663037500)) (node (lf 121508719730837) (lf 106115557105825) (lf 139103053766869) (lf 3391803)) (node (lf 11342766217) (lf 129206509461643) (lf 127008761233574) (lf 3391851))))) (node (node (node (node (node (lf 141838208024582) (lf 3309933) (lf 141838208024582) (lf 141838208024582)) (lf 1384585) (lf 1053962173398212746) (lf 66527500755017)) (node (node (lf 43433863553039) (lf 123155503644696) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 8265082710607389065360) (lf 1085497268139327664)) (node (node (lf 47830433718279) (lf 128656685744206) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 66526426882121) (lf 139104664395965)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 139103322218709) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 14832738445) (lf 136904835670185)) (node (node (lf 1187857) (lf 1572928) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 133605361361107) (lf 1099011914909499570)) (node (node (lf 1253401) (lf 136354072559706) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 136903762043033) (lf 3482023)) (node (lf 106113677893785) (lf 127008023060679) (lf 1794255) (lf 3162443))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (lf 96768768688294) (lf 1712209) (lf 129758144512202)) (node (node (lf 7674638247921714299016) (lf 105565330604086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443220149) (lf 14832804051) (lf 136905641320629)) (node (node (lf 10404369013426299748362) (lf 136355548954736) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 106115557187765) (lf 1558295504352788506) (lf 3293473)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 15101206689) (lf 3490135))) (node (node (node (lf 10403045515) (lf 119856431841296) (lf 10403045515) (lf 10403045515)) (lf 62126769446929) (lf 132505178595533) (lf 138554371817676)) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (lf 12282306713) (lf 1540278906820018198) (lf 206716307046488)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 51133398229021) (lf 3211569)) (node (lf 127005875298439) (lf 58829979639883) (lf 1612345848116297766) (lf 3514795)))) (node (node (node (node (lf 9799024774) (lf 3441009) (lf 9799024774) (lf 9799024774)) (lf 58827831877675) (lf 6241787981) (lf 62129453998121)) (node (node (lf 9961593105863866925062) (lf 136349643374616) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 63225878470707) (lf 1728595) (lf 64329148424243)) (node (node (lf 10256777027746147745798) (lf 138552290541646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11584834534455804051498) (lf 53332287332377) (lf 139104597278908)) (node (lf 18143888220177) (lf 14228750536) (lf 139103322218653) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 44535523139655) (lf 1117020816129196200)) (node (node (lf 44533509398543) (lf 1835104) (lf 44533509398543) (lf 44533509398543)) (lf 1482805) (lf 133605361344659) (lf 68727597867123)) (node (node (lf 10330320810210796666888) (lf 131956428636256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311931) (lf 136904298930377) (lf 3211535)) (node (lf 123708011454621) (lf 127007486173319) (lf 53332555800609) (lf 3359055))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 62127843434569) (lf 129207784521898)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 1396149973036711958) (lf 16443449557) (lf 139104933028053)) (node (lf 120407060603019) (lf 139100906021045) (lf 121510733373595) (lf 3227941)) (node (lf 56628540203047) (lf 13490512009) (lf 63229100089443) (lf 3440987))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (lf 97318524493969) (lf 114912858284177) (lf 1657386792527921232)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 16711688373) (lf 14564384919) (lf 136905574121688)) (node (lf 121506840682651) (lf 35738221944865) (lf 68725987057693) (lf 3359031)) (node (lf 1035927981128999046) (lf 12175256455500821782538) (lf 128108608643239) (lf 3342691)))) (node (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (lf 10994520702001000833034) (lf 14027432139) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 113260167282716) (lf 113809185431687) (lf 113809185431687)) (lf 102816619602099) (lf 63228026216531) (lf 1666395090623021106)) (node (node (lf 118207768879239) (lf 131955757547606) (lf 118207768879239) (lf 118207768879239)) (lf 103916399648939) (lf 66526963769369) (lf 3187075)) (node (lf 53328528777233) (lf 56630687899719) (lf 8265136760400524181660) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (lf 26941189316623) (lf 1504245711217672206) (lf 1630362445917470794)) (node (node (lf 44533509398537) (lf 1982578) (lf 44533509398537) (lf 44533509398537)) (lf 1482931) (lf 1744981) (lf 68727329415221)) (node (node (lf 14563877013) (lf 131956831289446) (lf 14563877013) (lf 14563877013)) (lf 35738221977629) (lf 8265118743802991411352) (lf 3162391)) (node (lf 123708011454609) (lf 1035941177416278150) (lf 1585320401323032608) (lf 3490127))) (node (node (node (lf 5033287691) (lf 85771570872336) (lf 5033287691) (lf 5033287691)) (lf 35737416622097) (lf 62127843434513) (lf 68727060930637)) (node (node (lf 5570256915) (lf 138550679928886) (lf 5570256915) (lf 5570256915)) (lf 12282388631) (lf 9003002018649834406036) (lf 1117027414004367540)) (node (lf 981886983818403986) (lf 139101174472861) (lf 990912328639266970) (lf 3211559)) (node (lf 96218610196615) (lf 15638143177) (lf 133606435250403) (lf 3178845))) (node (node (node (lf 42333143965709) (lf 85772107743256) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849681) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 128655746220096) (lf 99516339658901) (lf 99516339658901)) (lf 16711688345) (lf 972895731106496662) (lf 68727329235005)) (node (lf 121508719730843) (lf 1441187619047604256) (lf 123709890978005) (lf 3506487)) (node (lf 7046832169) (lf 129206509478091) (lf 1044962122311188646) (lf 3178857)))) (node (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (lf 129205167022219) (lf 14832771277) (lf 128108608430249)) (node (node (lf 927820697673220230) (lf 138548935098396) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602810945683) (lf 12470512451469814947858) (lf 133605898215603)) (node (node (lf 819738705199775878) (lf 126458467762266) (lf 819738705199775878) (lf 819738705199775878)) (lf 103366643826842) (lf 123709622509769) (lf 3293443)) (node (lf 53330676293657) (lf 12027736546106405347334) (lf 1843419) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (lf 11142112670088899641358) (lf 113813078204559) (lf 130307900334283)) (node (node (lf 114909770817679) (lf 105564793733166) (lf 114909770817679) (lf 114909770817679)) (lf 1548469) (lf 7852466261) (lf 13724936101522781667380)) (node (node (lf 50031738724379) (lf 133056611369066) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311901) (lf 51133398278171) (lf 3277083)) (node (lf 1008911880453030032) (lf 5973286983) (lf 15101305041) (lf 3359063))) (node (node (node (lf 9597722763) (lf 102264245534736) (lf 9597722763) (lf 9597722763)) (lf 62125695672337) (lf 62127843385361) (lf 132507057873101)) (node (node (lf 14161191059) (lf 119859250413626) (lf 14161191059) (lf 14161191059)) (lf 12282405017) (lf 47834326425623) (lf 66528306077785)) (node (lf 33537319477275) (lf 1135012671898681500) (lf 68725987057755) (lf 3359023)) (node (lf 127004935774343) (lf 1663051) (lf 1892455) (lf 3408225))) (node (node (node (lf 112160656171146) (lf 105563317338136) (lf 112160656171146) (lf 112160656171146)) (lf 132504104607889) (lf 123709085524113) (lf 132506990739664)) (node (node (lf 954862087519248530) (lf 117661569302606) (lf 954862087519248530) (lf 954862087519248530)) (lf 1116998272919437464) (lf 48934106603545) (lf 1711436585662906428)) (node (lf 121508719730829) (lf 12953460897) (lf 121510733455517) (lf 3440955)) (node (lf 15637749927) (lf 129207314768011) (lf 1908841) (lf 3441003))))) (node (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (lf 1908905) (lf 1679437) (lf 66527500754985)) (node (node (lf 43433863536651) (lf 126454038577176) (lf 43433863536651) (lf 43433863536651)) (lf 63225610018867) (lf 8855378520966094717072) (lf 1990771)) (node (node (lf 47832447000599) (lf 131955220676686) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 48934106505241) (lf 139104127525053)) (node (lf 8117414155484147122316) (lf 1679561) (lf 123709890928797) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 15906480269) (lf 1117024664621465800)) (node (node (lf 44531361898505) (lf 1687630) (lf 44531361898505) (lf 44531361898505)) (lf 837769598330101906) (lf 133604958691475) (lf 1099011914909499570)) (node (node (lf 48929945346069) (lf 138553095848026) (lf 48929945346069) (lf 48929945346069)) (lf 35738222026805) (lf 136904298930389) (lf 3514795)) (node (lf 123705863938201) (lf 118210990497927) (lf 1761487) (lf 3244363))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 96768768688270) (lf 53331750412365) (lf 129758144512170)) (node (node (lf 7674638256168252850316) (lf 113261912113206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 16443416787) (lf 139104664576213)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 14832853203) (lf 3326241)) (node (lf 30239724216359) (lf 14027399367) (lf 123709890896033) (lf 3539287))) (node (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (lf 91880723694654925561987088) (lf 114912858316945) (lf 138554573168844)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (lf 16711606441) (lf 14564384979) (lf 136905641238745)) (node (lf 85837127663781805736280076) (lf 4228341807) (lf 68725718605853) (lf 3244337)) (node (lf 819750800968704134) (lf 50033081278475) (lf 1612345848116068390) (lf 3539297)))) (node (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 7315529805) (lf 13282160193960348811304)) (node (node (lf 96216999387275) (lf 138548666662936) (lf 96216999387275) (lf 96216999387275)) (lf 63225610002451) (lf 50033618231379) (lf 1666395641519816786)) (node (node (lf 100615582834835) (lf 119861129461846) (lf 100615582834835) (lf 100615582834835)) (lf 11584834534455804051482) (lf 66526426865689) (lf 139104060407996)) (node (lf 35736342732825) (lf 1630279) (lf 139103053717661) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90673421238059478307651596) (lf 1504246261309063238) (lf 1117024664621220008)) (node (node (lf 26939175837705) (lf 1884262) (lf 26939175837705) (lf 26939175837705)) (lf 7852171315) (lf 981902380739747986) (lf 66528306159701)) (node (node (lf 10330573015638421454868) (lf 136354475212896) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723570860085) (lf 123709622395033) (lf 3244303)) (node (lf 106113677861009) (lf 127008023044231) (lf 53332287299617) (lf 3408207))) (node (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (lf 35737416622125) (lf 44535523123217) (lf 1941613)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 16443482325) (lf 139104933028021)) (node (lf 120409073885339) (lf 139100906021021) (lf 14698569931) (lf 3309861)) (node (lf 56628540137479) (lf 14564335817) (lf 194620672491619) (lf 3473755))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 132506252353743) (lf 1657386792527921200)) (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (lf 16711590041) (lf 14430134471) (lf 2072701)) (node (lf 121506572230805) (lf 1441187619047702576) (lf 105180088500219139439820828) (lf 3408183)) (node (lf 1384489) (lf 12175328513094859710474) (lf 128108608413863) (lf 3359079)))) (node (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 14832738507) (lf 132506789404841)) (node (node (lf 113811198713999) (lf 119857237147676) (lf 113811198713999) (lf 113811198713999)) (lf 133602945179827) (lf 50033618214931) (lf 134706483716307)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 103916399583387) (lf 66526426767385) (lf 3195139)) (node (lf 53330676293661) (lf 56630687948871) (lf 9298167940976811344028) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 114912858300615) (lf 1630362445917470762)) (node (node (lf 82208726765350394861289480) (lf 2031736) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12685058227) (lf 5973385299) (lf 68727597867093)) (node (node (lf 7969714099905612644488) (lf 133056342933606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311925) (lf 9150562459341049888920) (lf 3490073)) (node (lf 1008894837687255184) (lf 1035945575865442438) (lf 1585320401054597152) (lf 3244369))) (node (node (node (lf 2885902347) (lf 1179664) (lf 2885902347) (lf 2885902347)) (lf 62126769446959) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 5570453523) (lf 105565599039546) (lf 5570453523) (lf 5570453523)) (lf 12282290327) (lf 1761367) (lf 1135041812513849524)) (node (lf 981886983818403978) (lf 139100905971869) (lf 1810525) (lf 3309867)) (node (lf 127005338443943) (lf 14564270217) (lf 15705358563) (lf 3244381))) (node (node (node (lf 86321394720907) (lf 1245208) (lf 86321394720907) (lf 86321394720907)) (lf 106114751733905) (lf 123709085556881) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 16711491737) (lf 1777753) (lf 68726792364093)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 123709890977997) (lf 3522871)) (node (lf 11879653543) (lf 129207314784459) (lf 1044962122311188646) (lf 3342697)))) (node (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (lf 102266259726474) (lf 15906513101) (lf 136905372803273)) (node (node (lf 927837190414786698) (lf 1425454) (lf 927837190414786698) (lf 927837190414786698)) (lf 102816619585683) (lf 12470512453668838203410) (lf 134156727894226)) (node (node (lf 963870386017198226) (lf 128657491050586) (lf 963870386017198226) (lf 963870386017198226)) (lf 103366643761306) (lf 136904298930391) (lf 3326211)) (node (lf 53330676293649) (lf 12027736550504451858438) (lf 1843415) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (lf 11142112669538808283150) (lf 13893197967) (lf 130307900334251)) (node (node (lf 114908697043081) (lf 119858445107246) (lf 114908697043081) (lf 114908697043081)) (lf 1482901) (lf 7852499029) (lf 13724936103172250435636)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 68723570810909) (lf 1558296054712647754) (lf 3391773)) (node (lf 160532187676712) (lf 7047028807) (lf 15101304993) (lf 3408215))) (node (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (lf 35737416572945) (lf 62128917192721) (lf 139104127639757)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 16711606453) (lf 1540279456911474758) (lf 1693419988130267224)) (node (lf 51129505521691) (lf 4362592315) (lf 53332555816989) (lf 3457327)) (node (lf 100617059360903) (lf 50033081294923) (lf 57731273482279) (lf 3440993))) (node (node (node (lf 1171471) (lf 113259898847256) (lf 1171471) (lf 1171471)) (lf 864788446912512144) (lf 132505178546321) (lf 132506990739632)) (node (node (lf 1237015) (lf 119860592590926) (lf 1237015) (lf 1237015)) (lf 1116992775226982552) (lf 53332287348809) (lf 1711436585126035516)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 139103053766861) (lf 3473723)) (node (lf 1450153) (lf 981897982156300426) (lf 66528037642343) (lf 3457387))))) (node (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 5436448843) (lf 66528037642313)) (node (node (lf 43433863536647) (lf 128653061865496) (lf 43433863536647) (lf 43433863536647)) (lf 63225878454323) (lf 8855446076609906966672) (lf 64329148555347)) (node (node (lf 47832446984211) (lf 133054732320846) (lf 47832446984211) (lf 47832446984211)) (lf 33539064422427) (lf 66526426882073) (lf 139104597410012)) (node (lf 8117414157133615890572) (lf 1745097) (lf 139103322218701) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 8707854109071898132620) (lf 1117024664621465768)) (node (node (lf 26940249612303) (lf 1753174) (lf 26940249612303) (lf 26940249612303)) (lf 1089971177462849682) (lf 133605361377491) (lf 133605831098546)) (node (node (lf 48930482233367) (lf 126458870415456) (lf 48930482233367) (lf 48930482233367)) (lf 35738222026797) (lf 123709622493337) (lf 3547567)) (node (lf 106113677893777) (lf 127007083520135) (lf 123159933796558) (lf 3293515))) (node (node (node (lf 900812294115631238) (lf 3408255) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768655502) (lf 62127843434573) (lf 129758144315562)) (node (node (lf 7674638256168252850312) (lf 119858981978166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 14295916693) (lf 139104664576181)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 14832853147) (lf 3178789)) (node (lf 56628540153895) (lf 14564270279) (lf 1013430876934635680) (lf 3359067))) (node (node (node (lf 13624270987) (lf 126453501706256) (lf 13624270987) (lf 13624270987)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 1974385)) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (lf 16711606425) (lf 119311441748119) (lf 16712114409)) (node (lf 85837127663781805736230924) (lf 4228309039) (lf 68725987057749) (lf 3162419)) (node (lf 1035927981531660455) (lf 58829174300683) (lf 1612345298024710182) (lf 3162467)))) (node (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 5436448781) (lf 13282196222757367775272)) (node (node (lf 113809185431691) (lf 1277980) (lf 113809185431691) (lf 113809185431691)) (lf 11289920813158069854226) (lf 63227757764691) (lf 1666395641519816754)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 11584834534455803985946) (lf 66526963769417) (lf 3129406)) (node (lf 53328528777241) (lf 47834058006599) (lf 139103053652125) (lf 3522881))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1504246261309063182) (lf 1925227)) (node (node (lf 44531361882121) (lf 1917034) (lf 44531361882121) (lf 44531361882121)) (lf 7852236853) (lf 1089990970819895442) (lf 66528306159669)) (node (node (lf 10330573015638421454856) (lf 138553498501216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 68723570860077) (lf 136904298930329) (lf 3457297)) (node (lf 123705863905425) (lf 1035945575865450695) (lf 1585320401323098192) (lf 3440975))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 62128917192783) (lf 68727060930667)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 14832803989) (lf 139104664330421)) (node (lf 120409073868947) (lf 106115557138589) (lf 14698569883) (lf 3326245)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 194621209362531) (lf 3490139))) (node (node (node (lf 15944059559947) (lf 136349106503696) (lf 15944059559947) (lf 15944059559947)) (lf 106114751783057) (lf 123709085573265) (lf 1657386792527724592)) (node (node (lf 46731190542357) (lf 123158187999296) (lf 46731190542357) (lf 46731190542357)) (lf 12953395353) (lf 14430134423) (lf 68727329366109)) (node (lf 103914386186381) (lf 1441187619047702560) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 3288670247) (lf 12175328519691929477130) (lf 127558852821190) (lf 3424615)))) (node (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 15906480331) (lf 136904835915977)) (node (node (lf 113811198697611) (lf 123155772080156) (lf 113811198697611) (lf 113811198697611)) (lf 102816485367955) (lf 63227757748243) (lf 134706483716275)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 102816351084699) (lf 136903762043093) (lf 3227907)) (node (lf 35736342700049) (lf 47834057990151) (lf 9298167940976811278492) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (lf 11142112670088899674150) (lf 14027448519) (lf 1630362445917274154)) (node (node (lf 82209907429036952849072136) (lf 2064508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12148170901) (lf 5704933397) (lf 68727597867061)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 9150593986187708924056) (lf 3522841)) (node (lf 1008911880453062808) (lf 1646665) (lf 12986944727638820388896) (lf 3162451))) (node (node (node (lf 5033385995) (lf 95667175669776) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 53331750395921) (lf 13429734148749316948012)) (node (node (lf 10403094675) (lf 113262180548666) (lf 10403094675) (lf 10403094675)) (lf 100617260679318) (lf 48934106587159) (lf 1135043461982617780)) (node (lf 981886983751221386) (lf 864795044787683484) (lf 53332555817045) (lf 3326251)) (node (lf 100616656707719) (lf 15638012041) (lf 16242229475) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 100065759117336) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 132505178579089) (lf 132507057660081)) (node (node (lf 810733705035423890) (lf 136352327729216) (lf 810733705035423890) (lf 810733705035423890)) (lf 864791196094234776) (lf 53332287348821) (lf 1711436585663037532)) (node (lf 121506572181645) (lf 12953559201) (lf 139103322218715) (lf 3359035)) (node (lf 1384615) (lf 129207314800843) (lf 127558852591782) (lf 3359083)))) (node (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (lf 128654538793098) (lf 14027432077) (lf 136905372803241)) (node (node (lf 927837190414786694) (lf 1490998) (lf 927837190414786694) (lf 927837190414786694)) (lf 133603213631667) (lf 133605092925651) (lf 134156727894194)) (node (node (lf 963870386017198214) (lf 131956025983066) (lf 963870386017198214) (lf 963870386017198214)) (lf 846779546229620890) (lf 136903762043081) (lf 3350935)) (node (lf 10625756950164750401552) (lf 127007486189767) (lf 1843407) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 97318524510375) (lf 13893165199) (lf 130307900137643)) (node (node (lf 6493974569610265067656) (lf 131953073193006) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2007221) (lf 7852433429) (lf 139104933028083)) (node (node (lf 50031738707979) (lf 138554169589866) (lf 50031738707979) (lf 50031738707979)) (lf 68723570745373) (lf 1558296054712647706) (lf 3490077)) (node (lf 1482921) (lf 5973352521) (lf 15101272273) (lf 3424599))) (node (node (node (lf 11476770955) (lf 113259361976336) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 12013723795) (lf 126456320278586) (lf 12013723795) (lf 12013723795)) (lf 12953510057) (lf 1540279456911474710) (lf 206716307144808)) (node (lf 15944730714125) (lf 4362592311) (lf 68725718605909) (lf 3506479)) (node (lf 127005875364007) (lf 58829174317131) (lf 57731273252903) (lf 3473761))) (node (node (node (lf 43431850270731) (lf 117657945423896) (lf 43431850270731) (lf 43431850270731)) (lf 1080969475564880040) (lf 132506252353681) (lf 132506990543024)) (node (node (lf 47830433718291) (lf 123159127523406) (lf 47830433718291) (lf 47830433718291)) (lf 1116998272919339160) (lf 66526963769431) (lf 139104664527069)) (node (lf 8117288054694580748428) (lf 630857) (lf 121510733389981) (lf 3522875)) (node (lf 11879653513) (lf 1053955576194228362) (lf 62129454243913) (lf 3506539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252612b82631175 0x252442b825510b9 0x2526227842c90af 0x1fb24a5c3cd0715) (w 0x17f449647ed908a 0x144c442494d924e 0x25464228784929f 0x250c49585131111)) (q (w 0x1e3e393878e92a7 0x144c43a495586e6 0x249a4acc8b512af 0x20a24a7c937129e) (w 0x25763c4895b9056 0x202e414882b1015 0x2a4afc5d30bdd 0x14841c549618952))) (q (q (w 0x2596422875a92c7 0x22e61b0835f1171 0x20a44b3c82b0fb9 0x1b844b4c5b51053) (w 0x25b62fe86dc92d7 0x25be39488430e1d 0x1f624b8c8451049 0x21144214973908a)) (q (w 0x25de38787d912eb 0x1fb441249798b6a 0x1dde422877692f7 0x25f6458845d10a9) (w 0x6f43cc87d70e99 0x1c8c3f8497f8706 0xb5a4c1c5e71303 0xa84005498583ee)))) (q (q (q (w 0x25d64ba8824930f 0x1b7a4c4c96d0e1e 0x25443ad498b904a 0x26364b8876a8eb7) (w 0x18b24c7c3cf0c59 0x2114403499183f6 0x10024cac8431327 0x11ac1c54997870a)) (q (w 0x1f8c398446588ca 0x266610b82488e63 0xdca4cdc6950c85 0x2134387499d84aa) (w 0x26861948898933f 0x268e44e82171141 0x26961ae835f1181 0x22844d3c20d0471))) (q (q (w 0x13fc4bc49a9913a 0x26b6151800a9357 0xa3c3a388310ecd 0x17b4315428f837a) (w 0xcac1b647678792 0x26c615f86d6935f 0x94612886090cd9 0xf141d984630715)) (q (w 0x91403386469367 0x26de15982a4936b 0x1e524dcc6590cf5 0xe0c3ea89bb9046) (w 0x77c2f8456d8ada 0x26fe35f86a0937b 0x1f6a4e0c2e90381 0x1baa4e1c8371072))))) (q (q (q (q (w 0xd741b849c58c3a 0x228c1a988b6938f 0x272e3f187e09393 0x273e2d989cd8f1a) (w 0x212c3d8c80f0f61 0x274e387843113a3 0x1d7c3d9c7e30f65 0x275e390876e93ab)) (q (w 0x276641b88390f0d 0x2a4edc3631141 0x1f1a4eec1450292 0x27863ec89df908a) (w 0x22aa3bcc8390ef1 0x212438749e38b66 0x161c2c1838a9093 0x270617789c093cb))) (q (q (w 0x90a4b1c51912c5 0x12ac00549e783be 0x1d724f5c3fb13d3 0x240a949ed8e46) (w 0x11841c5415382aa 0x1186422876a82ab 0x1dca3b5c95d0dc1 0x20ac3df49ef8e4a)) (q (w 0x1eee42287ba93e3 0x1b8427089f3904a 0x19c4393881293eb 0x27de1ae88a29027) (w 0x1c3c3ae880f1095 0x1d824fcc23b0ebb 0x27c43d749fb8e4e 0xb5a4fec43109c2)))) (q (q (q (w 0x15f41c549ff83be 0x280627f88b48afb 0x1eec3ec4a039156 0x281e41c8836940b) (w 0x1c9639287e10b65 0xe0a504c2690381 0xbbc0e04a0b8f26 0x283e1b3889e941b)) (q (w 0x1c7c3a74a11913a 0x18c124471f837a 0x284e1af889e8e9f 0xc6250ac3470635) (w 0xdc250bc31b00d2 0x8540054a19939a 0x287610b82429437 0x191a45dc3671175))) (q (q (w 0x270c2db4a1f842e 0x28862e986448b6f 0x1f64511c8450f55 0x2792513c431144b) (w 0x20e43e44a2988f2 0x22c2516c7bd1457 0x1baa514c8b71452 0x197c33f4a2f8d7e)) (q (w 0x75430a85f69463 0x22741b288a09467 0x229c4fe88a486cb 0x28d60ef85f693fb) (w 0x246a51bc1df0491 0x226a49ac9350926 0x210a51cc32b0652 0x28ee387837112a2)))))) (q (q (q (q (q (w 0xd8444e4a3d8676 0x17f42f24a3f9146 0x8543a7831c9483 0x133c0b680fa8e9f) (w 0x172c457416d81ae 0x3ea522c8b31487 0x8541224a47856e 0x1a02525c0971493)) (q (w 0xf3c31549b39366 0x91a526c67f0cfa 0x1f8c4264a4f84d2 0xd0c1498318909b) (w 0xf341e9868094a3 0x2956391880c94a7 0x191c2ec4a578ce2 0x159448c4a5980d6))) (q (q (w 0xf6252dc897125e 0x199252ec4690c26 0x21143fb4a5f883a 0xbfc0df82fa94c3) (w 0xbfe129837285f7 0xc6418e80e3054d 0x2066415881894c7 0x2fa532c41d0cc5)) (q (w 0x1fda533c05f00ca 0x211440a49939326 0x1a04532867c902b 0x1a02532c205108b) (w 0x198c1c2841d0c56 0x25443fb4a69949a 0x79e0fb81e68fef 0x2a4a8c9d906dd)))) (q (q (q (w 0x20d2047c093011e 0x19fc4584a6b94c2 0x1db641c876c94db 0x18da537c8250dc5) (w 0xc6a4c9c66f1326 0x209a538c2b30576 0x1e141b74a73940e 0x29de0fe81c094eb)) (q (w 0x1c4253cc21f0641 0xc3a38a7b9062 0x144c3704a7d837a 0x2a0635588b494ff) (w 0x22da40bc839102d 0x1d6c1b84a819502 0x1c44001475b8472 0x281c40447118e26))) (q (q (w 0x202613886808e27 0x1b8a541c6ab0d21 0x9224c6c2cd131a 0x193c4584a858442) (w 0x2a26234838a950f 0x1bf2393c7270efd 0x72c2f3477f8c9a 0x2a3639187709517)) (q (w 0x2a3e034806b0c95 0x2a4603280670c95 0x1e2a549c5fd0dc5 0x82412447238e46) (w 0x1c8e391880c952b 0xc8c385480d86e6 0x19643834a978d52 0x15f62bc857c9533))))) (q (q (q (q (w 0x1c2a54dc4cb0da5 0x2a7e2aa8a9d8d52 0x1df4550c80f0ff9 0x1c3416187068efb) (w 0x2a960fa82449547 0x1b4a3f8ca8d0fe1 0x2a3638687070586 0x18da553c3510e15)) (q (w 0x1df41874aa9841a 0x20e43fc477d8c6e 0x2aae326870c8ff3 0x19ea556c7270615) (w 0x1dbc1644aaf8c26 0xb22390c2810e42 0x1334386476f8396 0x1e4c41887b69563))) (q (q (w 0x1e8e41887a28f6f 0x2a4a559c3470e15 0x94c4354a938a0e 0x22fe1178255117e) (w 0x19ba55ac64f0df9 0x20ac3f74ab78c9e 0x15d62ba838a8fdf 0xe2a415c3311121)) (q (w 0x25c43d54ab98992 0x19fc100862a8f57 0x14ac1c549718cf6 0x1db63b687c89577) (w 0x1b523e4c4c30715 0x15d236ac6eb057e 0x141c37045738ae6 0x17943f882cc8aeb)))) (q (q (q (w 0x17ec35486ea8fe3 0x1bac1028628957b 0x2afe55086368c53 0x1d820aac46702a9) (w 0x7dc0f444679026 0xdf2409c2d70ec3 0x20d437e4ac18576 0x29ec3c947298e52)) (q (w 0xc453dc3830006 0x4bc07780eb0066 0x29f2018c18b025a 0x1b5a561c2830512) (w 0x1662562c7030586 0xbf2563c347068a 0xe2a564c37d03fa 0x172434f447988f2))) (q (q (w 0x2b3614f82d69597 0x1c1a567c29f0641 0x188c3754ad18996 0x2b56021838a95a7) (w 0x16c256bc3c70761 0xe242cb4ad99432 0x11742da45958b2a 0x20463f188108b2f)) (q (w 0x1c2a56dc4cd0d39 0x147c3754add8aee 0x8143754adf8c46 0x45c08c800a95c3) (w 0x2b9626586d695c7 0x1b82573c29f0d4d 0x1aac4bac70f12ea 0x2bae4bb85b095d3))))))) (q (q (q (q (q (q (w 0x14f4576ca2b108d 0x2bc62ad8aef8e1e 0xa2c29f876d0595 0x29ea3b6c3630926) (w 0x17da579c3dd07ca 0xdba57ac3cf078a 0x1a643694af78676 0x1dac1b74af98572)) (q (w 0x2bee21086628ed7 0xc2631c83090d25 0x1ca629e87290f8d 0x18ca3e3c2770cf9) (w 0x18443404afd8c9e 0x138450285b495ff 0xe0c4dd87b4940b 0x149c1c5445f88be))) (q (q (w 0x17ec34047b58a5a 0xdcc37189bb8496 0x2aee2928aba9603 0x19ea23cc47308f1) (w 0x203c3e64b0395f6 0xf8c31c853d0ffa 0xae416183188ffb 0x144c4b486e2960b)) (q (w 0x6402449698bfa 0x1502583c0c9018a 0x2a941244b098ab6 0x14fc4f085b0954b) (w 0x1f8640887e09617 0x1a7a408c25f0cd9 0xdac37e4b0d853e 0x17fc22c866a961f)))) (q (q (q (w 0x2c4e51f83729623 0x1a82408c6091021 0x27bc3e14b158502 0xafc15986a093df) (w 0x2c563548b14962f 0x16c258cc2f10381 0x19aa3dfc7bf12ce 0x86c5674967889e)) (q (w 0x2c7630a85f09637 0x11242da4b1f83b2 0x2c8e28985b09643 0x2136387884d0f85) (w 0x211c3874b2589c2 0x2ca61d984f2964f 0x2baa595c56b15d5 0x20e44234b2d8ab6))) (q (q (w 0x211e3878837906e 0x1e6c1c14b2f8dee 0x2cc641a86f88f37 0x70433281db1639) (w 0x17844bd86e283b7 0x276437e497b8bfa 0xcac0cd836f13b3 0x2cce33986ea963b)) (q (w 0x281259ac9c30ded 0x16ba59bc1050336 0x1f0a421c84312e6 0x20dc37e47c38fc6) (w 0x86c4d648378e1e 0x2ce6393884e92e7 0x1dd259dc70f0622 0xb2c42787758f22))))) (q (q (q (q (w 0x110c3354b3d8e1e 0x2d060cd8aea967f 0x19ba5a1c3310619 0x27842d94b45889e) (w 0x26564ca870e93c3 0xe0c3f388310f25 0x2d1e17281c08f27 0x192a5a4c5fd0bc1)) (q (w 0x7dc2f84b4b87b6 0x17c25a7c619169b 0xe0a5a8c61903b2 0xac1d847958f2a) (w 0x2d562f78b538be2 0x17e25abc3ab0bf1 0xa924c8c5ef1322 0x18443754b598626))) (q (q (w 0x2d7635f870696b7 0x2d7e10483db0c8d 0x5fa5b0c38d09e5 0x1e641c14b6381f2) (w 0x2d962e4869c8f33 0x1a7435382b90dad 0x2da623b867e96cf 0x702421c8430e1d)) (q (w 0x28942d94b6b8c3e 0x1edc1c14b6d885e 0x289e51385b48f6f 0x1c3a3e7c7e30f9d) (w 0x17ec2f04b399672 0x2dc607a84d296df 0xff22bcc5790e0d 0x2dce322864300da)))) (q (q (q (w 0x1c1a59ccb390619 0x13ca5bac6c50b06 0x14fa5bbc38d01fa 0x2bb429f4b79826e) (w 0x27943834aed8e1e 0x2df61ca842c96f7 0x8724a4c3951291 0x184433d4b7f8626)) (q (w 0x27464e8870e9703 0x2b12523c0d9148d 0xe7c52e4ac5899a 0x26be1ae89ae94bb) (w 0x26a25c1c35f0591 0x140459b49a986ca 0x2c761ae8b1c966f 0xa38dc71b0005))) (q (q (w 0x1c54001471d8e3a 0x1c5e38b80028e2b 0x6f2001c7190005 0x1d240de47198e8e) (w 0x1d263a581bc8e8f 0x8b20dec74d0379 0x1e5c1c1422d8eb2 0xf0e3d083c28707)) (q (w 0x1c3a3a5c84f0e1d 0x20e439e470f9096 0x1cbe407872e8e7b 0x1cfa39ac7e30e69) (w 0x1e4439b473f8fc6 0x1d063c887408e6f 0x1f9a116c7910459 0x20c43ce474d9062)))))) (q (q (q (q (q (w 0x1cce41887328eb3 0x1c523a8c8310ea1 0x20cc3a347159066 0x1c5e41187168e8f) (w 0x1e523a4c8230e91 0x201400147919046 0xe0e40283828007 0x1e9a3a1c7d70e85)) (q (w 0x1f5c38d47958fae 0x1e5e3eb87988e37 0x1d5a3a2c7830e89 0x1e0c38e47578f06) (w 0x1d9e0fd87668e3b 0x29623c1c4c515f1 0x13e43cb479980d2 0xeb4256479d8a06))) (q (q (w 0x2df23d0c0e70016 0x28ac3d647a787c6 0x1f5e33189708f5b 0x7a23f1c13b1685) (w 0x941d941e9803a 0x2016194836e8fcf 0x25fa407c4210cfd 0x87a411c6030c0a)) (q (w 0x384409483180d2 0x1a40a84813800e 0x1e1241cc31b1067 0x2654337484b92de) (w 0x2966391866e909f 0x1da257cc2770381 0x27cc26f47698e36 0x197c4b849f38dc2)))) (q (q (q (w 0x2b6e2618ada9687 0x131634f84c50d4d 0x1c7a5bec6630cf5 0xe344c84b858672) (w 0x2e263608b5a970f 0x2c9a5c5c60712fd 0x122c5b24b8d9456 0x2e3e2e4863296cb)) (q (w 0x12b24ecc9d906e1 0x39c2564b9181c2 0x296652c83709727 0x1b8a5cac84b06e5) (w 0x17ec4aec37312ba 0x2e5e33f867b0496 0xa045ccc48b0d41 0x2b340ec83009737))) (q (q (w 0x2b2e1408aca973b 0x27625cfc6111605 0x19ec340864d0496 0xd1c38649d98c22) (w 0x213e327884e9743 0x10c23d7c8190f5d 0x2bca5d1c0810732 0x1ebc2174ba58932)) (q (w 0x28b426f47af8d1e 0x27ce08289f2945b 0x1ca632783e30e51 0xdba5d3c2eb1631) (w 0x1a2c29f4ba99096 0x29da3f1c6fb0fc6 0x19343214bab857e 0x2ebe1a6870a975b))))) (q (q (q (q (w 0x137a5d8ca2b0a85 0x8c0054bb3820a 0x2ede1c78af2976b 0x2dca5d8cbb1164d) (w 0x1e5c4014bb98cb2 0x2eee11588038cae 0x25fa1a7c34f0381 0x19c25dec6550ca6)) (q (w 0x26543354bbf8496 0x2f0e327866a9783 0x1b2c5e2c6610e0d 0x2f263088b54978f) (w 0x1f8e2b2813b0fc5 0x2f2e1b987230ce1 0x1c32409c0e71025 0x35c07c4bcd8586))) (q (q (w 0x190a5e7c1870306 0x2b625e8cb73082a 0x1edc24d4bd3832a 0x2f5e1f1853c97ab) (w 0x2bba5ecc6c70381 0x4c1ce4aef87c6 0xe764e585ae8027 0xe2a5edc44f1085)) (q (w 0x2dc25eec58d0b1e 0x2b425efc6c5093e 0x9e40e04ad18992 0x2f8e5688a8c97c3) (w 0x1b7a5f2c19b06dd 0x13b44c84be78c12 0x2fae32786f697d3 0x17ba32bc8010cad)))) (q (q (q (w 0x14fa400c3a30c26 0x9ec1be4bed8916 0x2fc61d185ee97df 0x2fce1e483c50cf5) (w 0x2fd633f83cf0cf9 0x4e21780130859 0x2d9a5fbc27b0d01 0x3c2194bf98ba6)) (q (w 0x190a5fdc39709c2 0x127c34e4bfd8ba6 0x1b1c34f4bff8d8a 0x102c204842c9803) (w 0x14c007871c8813 0x1272601c431085a 0x301626e84e1019e 0x33c24e8c030f71))) (q (q (w 0xffa24ec4dd09c2 0x1f542b74c03882e 0xfd4321456f8f22 0x14c1f747d58cb6) (w 0x1fd21f7c431085a 0x27342d84c078e3e 0x2d9a605c36f1813 0x1aac5f54c0d95b6)) (q (w 0x303e3dd84de97d7 0x30462fc83c90be1 0xc6a609c3470639 0x2f4a60ac70b0d32) (w 0x266c54c4bd38652 0x10545b9499b8cb2 0xa9a60bc5d317fa 0xc8418e8c19856a)))))))) (q (q (q (q (q (q (q (w 0xf341e989b89837 0x307e34a8708983b 0x86c610c1490639 0x44c087800a9847) (w 0x307e60f8b72984b 0x271a613c25f135d 0x2d9a614c32b1096 0x242564c2b8916)) (q (w 0xe5426e4c2d87fa 0x30c6418831a985f 0x1ad45de825f06d9 0x30ce37e86fb0d6e) (w 0x19aa61ac6650c85 0x30e62238c378ca6 0x2df61c2861316f9 0x175a61dc6a912e9))) (q (q (w 0x19644dc8b730c26 0x2a5e54b836e987b 0x15ac2d94c3f92ea 0x15fc2bd838a9883) (w 0x190c21086648aff 0x1f943c7836e9887 0x276422185b3188b 0x1c96392899e93b3)) (q (w 0x7924e1c9c30df9 0x311e2f885ef0056 0x312616b82b30551 0x312e28f85170715) (w 0x2d525f8c61717e1 0xe2a626c5ef078e 0x1b52298c5310a52 0x18445ad8c4f899a)))) (q (q (q (w 0x132420d894a98a3 0xe1c30e86d49297 0x315632d867a98a7 0xe2a62bc2f50381) (w 0xcac1b74c598cba 0x317619589c698b7 0x317e366834b0e15 0x318642488190d19)) (q (w 0x2eb2631c5fb0bdd 0xa7416b4bad87b6 0x1bdc55e866a98cb 0x1f6c50387df14aa) (w 0x319e5a781c0957b 0x19f2634c5c9169d 0x1964635c61f03fa 0x31be2e48b7298db))) (q (q (w 0x29ea638c4791371 0x12445d2404d809a 0x31ce14981c0974b 0x30ba63ac4430d01) (w 0x11e462a4c778926 0x31e64268c7698ab 0x70263dc8191091 0x254437d4c7d95c2)) (q (w 0x276619589d892a3 0x2f0a63fc29f0635 0xa643504bc3889e 0x26042f04c818d86) (w 0x321614082c89907 0x2d74384834d0b25 0xaec0e04c878d7e 0xe2c32f8b5c9913))))) (q (q (q (q (w 0x1a745c9869e9917 0x2fc62e98bf09727 0x29f23f1c3310fc5 0x7bc4bf4c8d8672) (w 0x1d1e3a38762991f 0x1e8c1f6476384ce 0xab435e43ed9416 0x2eca156c68d0d26)) (q (w 0x2f1c1c546bd8a02 0xfb602b83ec8f47 0x19ba5d9c2ed18ad 0x5c1cd4bc78fc2) (w 0x2a321cdc4df09ba 0x1bea648c38b0cba 0x20a42d84c938d56 0x32561c385929053))) (q (q (w 0x96612c825f0e3d 0x181630281c70bc5 0x1ae264bc68b0595 0x2ae235cc797103e) (w 0x110c2d74ab9882a 0xabc25d86b89933 0x127c360869c9937 0x1bf464d86f6993b)) (q (w 0x118e2318a889937 0x196460e8ad10715 0x25564aa87e49513 0x1f1a64fc1fd0d01) (w 0xa8c1904ca18c2a 0x329614d86a09947 0x17da3e4c4150f91 0x2a32653c1e30756)))) (q (q (q (w 0x1982654c3890cbe 0x19a41b94cab8712 0x256c3c285b50dc6 0x267c424896f1396) (w 0x32b624984de8cd3 0x19c2657c49309b9 0x26b418d4cb18bfa 0x1aac24989f29967)) (q (w 0x32464f28c90996b 0x1baa65bc6cd0e15 0x1b1c3854cb99296 0x32f6516853c9977) (w 0xb3265fc727061d 0x108433d4cc18eea 0x4143b64cc38716 0x1c1c372867a998b))) (q (q (w 0x270c2d84cc78cbe 0x2f1c2cb49c38ad6 0x9d40e04cc988ba 0xf4c100862c9997) (w 0x1adc35a8bbc999b 0x334620c8078999f 0x1752669c13b0a7d 0x335610b824703c2)) (q (w 0x8e2622c3291889 0x15ac56c4cd78412 0x85c1904cd98676 0x295e2fe8a5699b7) (w 0x317266ec5131659 0x26ba4e7c55b139e 0xcc437e4c5d9096 0x338628988d099bf)))))) (q (q (q (q (q (w 0x338e30386091779 0xa3a672c2990381 0x144c60540d181a2 0x302e1a481c0851f) (w 0x1c62673c33506dd 0xe2a674c24d049e 0x2f4a675c5890b0a 0x11dc5184bd38aba)) (q (w 0x93412781bc9463 0xc7415a832099db 0x33c60a6831c99df 0x1a72631c5c918c5) (w 0x91a265c4cb0982 0x85c18e4cf38122 0x287c33b824499eb 0x174c2654cf7842e))) (q (q (w 0x17ac33c824699f3 0x33f626084ac99f7 0x33fe55281eb0491 0x17c2680c2b50e15) (w 0x15542d84d0383aa 0x2e462608b909a0b 0x17ec683c7bb14dd 0xa6418c4d0989be)) (q (w 0x191420b83fc9a17 0x28942174d0d8c96 0x343e151831a944b 0x34461a681450301) (w 0x257612a85fd12b9 0x344e0c180d7030d 0x32410383d7160d 0x34560fd81ea960f)))) (q (q (q (w 0x1a7a68bc66517f9 0x1bda68cc2990d86 0x2d9457e4d1b8db6 0x34760ea824296cb) (w 0x347e18e80e30631 0x922690c07902fd 0x64c4474d238386 0x349e26686289a4b)) (q (w 0x2ad2694c6a71165 0x1baa2dbc45d0b6e 0x91c44e4c4f989e 0x25c04c800a9a57) (w 0x34be326866e9a5b 0x120a233c4670475 0xae41524d318826 0x306a699c6a70d3a))) (q (q (w 0x7ec0f24d35842a 0x271a69bc5ef0bf2 0x192a4e3c3290322 0xf4c2fb4d39843a) (w 0x1c2421085929a77 0xa2c3484d3d8e16 0x350632686469a7f 0xb226a1c9fb046d)) (q (w 0x8c41854d458516 0x8c01285f89a8f 0x35061048d409a93 0x34ea539ca730df1) (w 0x1c453e4d4b873e 0x3ac0b14d4d80de 0x172c34741398272 0x1c2c2c386609a9f))))) (q (q (q (q (w 0x2d643244d518e12 0x1c1c3848415056a 0x151438546498cba 0x26dc2a6864b0626) (w 0x39c3248c4b1726 0x132c35f869f0d3a 0x2d6615981c08c93 0x1a7c3248d5395c2)) (q (w 0x105c32546498d7e 0x13945c944178c8a 0x229404188549aab 0x356612a88a29aaf) (w 0xb26adc3950861 0x114c33843af875e 0x22e445d88c29abb 0x22ee59688ec9173))) (q (q (w 0x225a512ca250b69 0x315c2994d5f8676 0x30d26b0c2b3070a 0x129c2cd8d610a9a) (w 0x1a7c34e84cb0c92 0x22a42ad88b6894f 0x1a742538d548a9b 0x7f452944a78996)) (q (w 0x34640e0838b186b 0x13945c987d5136e 0x1a7407384cb094e 0x129e34f8d530d3e) (w 0x23a26a9c44f085d 0x19ac336844f04aa 0x35860ca888e9aab 0x19943224d639146)))) (q (q (q (w 0x2ab43a54d65882e 0x15744f08540955b 0x84c38d875493c3 0x276e4ed889e8eab) (w 0x1eb62a087ad085d 0x2a6b3c4ff1615 0x90c01180631a3e 0x2ed26b4c31d048a)) (q (w 0x2ed6122824300c6 0x1b4a509ca131145 0x35ae3868709099a 0x702539ca730dbd) (w 0x35be1718d6d85b6 0x29ca6b8c9c11426 0x26c2539c64f0bfa 0x1b826b9c69f098a))) (q (q (w 0x173c3194d759052 0xb4417c4d778c9a 0x2db26bcc1f70566 0xb25b6c45107c6) (w 0x30441d84d7b8756 0x17241ed87ae9afb 0x23aa3d7c6450c8e 0x17c2475c8f1072a)) (q (w 0xaec18c4d7f8ba6 0x7f40fb82429b03 0x36161c685f89b07 0x12b26b3c4931acd) (w 0x2ac43694d878986 0x36061598d809563 0x2412368cab10da1 0x226a558c45108ba))))))) (q (q (q (q (q (q (w 0x22026c4c55b0aba 0x1a026c5c9230a26 0x11445134d8d88f2 0x363e22e8968944f) (w 0xd8c4614d918332 0x10ba1b1c9a511aa 0x196433e49a59446 0x1c7c3f585ce9b27)) (q (w 0x365e1f1842c9b2b 0x27826ccc3e3085d 0x77416b49e1889e 0x367617581c09b37) (w 0xa9e53882a70635 0x367e45e8367118d 0xb7c6d0c2d90381 0x22542b589249b47))) (q (q (w 0x141c65a4d899b12 0x369635f8708996b 0xf0a3dfc7bf1959 0xcc30184311446) (w 0x107c03d4033889a 0x19821e1c0bf018e 0x1c2410b844d8842 0xafc6c08da78e16)) (q (w 0x36ae6b888749b53 0x1e26d6c1f7048d 0x36be0be81810846 0x192a6d8c2171a19) (w 0x1aa45cc4db3842e 0xf8c22989929733 0x36d66c181c09327 0xe1c2cc4db78686)))) (q (q (q (w 0x193450f4db9870a 0x296e6c48a5a9b77 0x360a6c4c37d1425 0x26b46b94dbd842e) (w 0x229a6dfc009000e 0x22b26e0c6e10a0e 0x22c45398dc38be2 0x85c45785d9108a)) (q (w 0x22dc4598a811b06 0x371610281f7116a 0x29842f885c90c69 0x29cc37c88ad106a) (w 0x36e42e34a738c9e 0xec456b85a708f6 0x10fc25484ab0136 0x2400385f70d42))) (q (q (w 0x371c2ea8dbe9b8f 0x21144588a730d52 0x91c1048217115e 0x22d445b83451b06) (w 0x37144d6820503ee 0xd1c1a181c105e2 0x28446c483231426 0x1a82539c009000e)) (q (w 0x36ba6c4cd0f01ca 0x22ba6d7c009028a 0x1bdc1ed8dbb9b76 0x22a42b2854117d6) (w 0x20944ef8137029e 0x209e5388827140e 0x141c6dfc59d114d 0x29fc37088ab1b8f))))) (q (q (q (q (w 0x2a046d7888f104e 0xaf445a8d891166 0xd0c13782eb057e 0x22c46d588b7052e) (w 0x29cc13481c104e2 0x1c2a413ca111426 0xafc226c709089a 0xd0c68f82171b5f)) (q (w 0x9c413481c1104e 0x209e5098a1114e6 0x29ce12182171089 0x22926e4c3431b51) (w 0x37364558dcb8b3e 0x2954337845d08a6 0x15246c34dcf907a 0x166c2ce84ac9b0f))) (q (q (w 0x167c2ad88aa9ba3 0x264c3e788a50a7e 0x153c31a88a90ffe 0x35cc35085c90916) (w 0x264e09b88b70c9e 0x229c6e9c59d1155 0x32d665a855b1bab 0x534455856b111d)) (q (w 0x2fac65a88a90b36 0x22dc44f89931166 0x6646644993916a 0x264c5384beb8a26) (w 0x36ac17582bf0566 0x22dc32782091b9e 0x9a40e088af1b92 0x9bc42a82711162)))) (q (q (q (w 0xc641258a111426 0x9a40e083430566 0xc624c9ca131422 0xc0c15989931346) (w 0x9a40e08343045e 0x91a4c9ca131422 0x373e6a48cb583c2 0x7046ebc1d319e5)) (q (w 0x2a6ecc2150016 0x9146edc091011a 0x268c68e4dd99bb2 0x363c2db88ad115e) (w 0x62c11785130ad6 0x363e2cd88a88b6f 0x17246b94ddd8aca 0x2ad441a8a610c6a))) (q (q (w 0xc4c457864f1bba 0x22dc1918209042e 0xc0c2db88ab0486 0x22d40fb88b70646) (w 0x16dc6ec88548b6f 0x8146e28a731162 0x70444782f103ee 0xc8c1a283470686)) (q (w 0x284c413899306fa 0x19ba2dbca111b56 0xe2a413cab71b76 0x12026d5c47508f6) (w 0x36ee20e83cf0ce6 0x37160108027048d 0x164a6efc26d0381 0x2f7420d89e50afa)))))) (q (q (q (q (q (w 0x178c4564de1899a 0x121c1c284889bc7 0x92c6ef8b12890f 0x281c37b864d17ea) (w 0x16cc3f287db0f1e 0x122645583690ab6 0xda41b98b471425 0x13cc35f84ae9627)) (q (w 0x14e424485a7116e 0x2cda257c3870d52 0x22a42d088a7072a 0x26c0038021095e) (w 0x227c12388ad00ca 0xb940fb8a3310ea 0x22ac45282f51b06 0x2154129889d0496))) (q (q (w 0xf140e086e9057e 0x1b9c33e841d0906 0xafc12584870886 0xf8c09b8bb0895f) (w 0x13cc454848b182a 0x25ac27f88a70b42 0x26c0108acd1426 0x7dc12380650442)) (q (w 0x1c0445781c11b06 0x2fd46c9889d0dfe 0x21541b4824b04a6 0x1b4c36b86a9114a) (w 0x305636c82bf070e 0x144c43a8d711729 0x13fc4b54de592d6 0x37944554de7914e)))) (q (q (q (w 0xe242414de58886 0x22dc4d884891bd3 0x22a436c82bf090e 0x22ac3548de70b42) (w 0x8140e044898886 0x120c32f867d1bcf 0xf3c60a4deb890e 0x37941258deb079a)) (q (w 0x1aa445584870886 0x37aa60ac489057e 0x35c44b74de58496 0x272c2da851310ea) (w 0x37941ba87850f1a 0x197c20d870d0646 0x122460a83c50906 0xafc45584870886))) (q (q (w 0xb94509896e8913 0x2c4c3c282bf0382 0x122445a82bf06d2 0x122624488b5095e) (w 0x882257c44f0b65 0x360c589c24700ca 0x19b260ac1fd03ee 0x37ae12a8de58bfa)) (q (w 0x33c26f6c0410269 0x11e45be4cf1869a 0x2f3454c4def870e 0x37843864bcd8cb2) (w 0x184433e4de18e12 0x267c3d9842e9be3 0xd2c3844df387c6 0x101c6474df58d9a))))) (q (q (q (q (w 0x16cc2f18633044e 0x2604550837306de 0x1c3c288878f0fb2 0x654575874b12de) (w 0xb744518a1310ea 0x346452282eb05da 0x1bac2fd88af0556 0x13245ad88ad0baa)) (q (w 0x155429c85930966 0x22aa647c1590b52 0x22a44478c8f13ca 0x1a0430e857d17ba) (w 0x193462f84210d9a 0x32e2647cdf50cb2 0xd7c5a04cb98ce6 0x66c4aa85b09bef))) (q (q (w 0xbac43a88a31426 0x1bac16e84f50a62 0x1baa4aac5550d9a 0x255445589e50a56) (w 0x32e4647824b0cea 0x1b3462f8df50842 0x323e0fe868292ab 0x28a42958ad30dfe)) (q (w 0x187c33386ed13ca 0x66c221872495a7 0x228c50988750d06 0xbc417a82e503fa) (w 0x155430f8ae10dfe 0x327a569cad31156 0x2b4c4a58cb98c3e 0x272c63a85b495a7)))) (q (q (q (w 0x21d40cd836f0f1a 0x7f419188a31426 0x1c2c17882f505ca 0x1a3a6fac4f50c3e) (w 0x37d26fcca4518f6 0x331a6facad30dd2 0x37d44558abb08e6 0x11f42444cc795a6)) (q (w 0x1a0432f84630716 0x3634455819b0cfa 0xbd40fe88a310ea 0x331c57086cb05e2) (w 0x2554244c1c10c3e 0x22b41458df88d97 0x7dc17285f1113e 0x1aa430f8c6d0bb2))) (q (q (w 0x1b2c45086bf1166 0x2b8436582e513b6 0x331e36686ea92ab 0x2f526fac9e50e15) (w 0x103c07783bf0a02 0x58c2d985b10516 0xc34669813902ca 0x1ddc4ef873d1396)) (q (w 0xdbc3c287870f1a 0x22a444783290276 0x1c2c2aa857d17ba 0x227c6fa88ab0336) (w 0xb7445189f710ea 0x1b3415d82eb05da 0x1964384473d8c3a 0x70439e8cc68f0f))))))))) (q (q (q (q (q (q (q (q (w 0x1b2e36588a112aa 0x22aa39ec69d1165 0x13d432f8abb1bee 0x228c16e889f0aaa) (w 0x1c24176887505d6 0x7024aac6cd0576 0x1b2e365895515a6 0x1b344aac2bb0e15)) (q (w 0x122636584890d9b 0x1554283835d1681 0x6645f788548d97 0x155443a8aeb0312) (w 0x2b4c16c89da95a7 0x255415d86cb1146 0x1b2e45088750a0e 0x122c5508b8f0d49))) (q (q (w 0x2e3e2a08cbd0f9a 0x22cc5c783e31b95 0xb6444f81050eda 0x26e445788a90566) (w 0x15541a887090c9a 0x4ec37686671452 0x223c45085771152 0x6345d442d98b16)) (q (w 0xb6445189f70652 0x229c283858b111e 0x22ac4aa88a1116a 0x229c43a88b50d96) (w 0x223c0c68b0085b3 0x2d044558a290b16 0x1bb44b78785104a 0x155445385070cce)))) (q (q (q (w 0xd2c45a88a30e16 0x1a46c481508d97 0xa645c7c3190636 0x1a4404821e997b) (w 0x1c2432c83190636 0xb2c4f78cac9013 0xa04149889f020a 0x22a465e88b31012)) (q (w 0x22ac56e8a290b16 0x199c37686cb15a6 0x22d443a88a70a0e 0x122416c834b0e16) (w 0x27be1f188a88d97 0x11c431b857d114a 0x1f640da8a6108fa 0x2b4e1be85af02d6))) (q (q (w 0x110c51486771156 0xc6418d88090412 0x141c33386ed0566 0x155445a8875114e) (w 0x1964457864d0e16 0x122416c834b0e12 0x1a9635288b28cef 0x28a65858d670916)) (q (w 0x22a2585ca451159 0x18d42e48a290a8e 0x66c2d887d914c2 0x4dc45785550a0e) (w 0x8fc06e82d69453 0x160c2c58d8d02a2 0x85451488ab15ba 0xa4c18c831b0412))))) (q (q (q (q (w 0x19dc4518a3f1426 0x1c2432686590d96 0x229c16c834b0e16 0xb6643a8489116a) (w 0x22a433bc3e30a81 0x16942a389df114a 0x228c0cd85b10fb2 0x2b4a365c1370aaa)) (q (w 0x1b2c40482710886 0x87c2ce88ab0a26 0xc6418d820900d2 0x155443a8489116a) (w 0x1964457864d0e16 0xb6616c834b0e12 0x1bea365c47d0715 0x193c5e04809908e))) (q (q (w 0x223c0a688a09453 0x1c2a569c33b0656 0x83431a4add86aa 0xa940048d389783) (w 0x704663c1d903aa 0x1a7435386c312e6 0x168c67e4d398ba6 0x213426e4cfd81ce)) (q (w 0x7040ec81d51422 0x122c67e869f0d86 0x174c20b84f51a72 0x33e41c583f3114e) (w 0x1a7467e869e99f3 0x1b9467c85f099fb 0xea41c685d319fa 0x319a67cc39f0756)))) (q (q (q (w 0x359e2e98cfd8d86 0x174c1c485a31725 0xa545a881c09beb 0x37d468b864916a3) (w 0x2d6c073800b07f2 0x174c67c8d670d3e 0x17c267cc3ab0752 0x34e40e08df58c32)) (q (w 0x1b0c1c5841707e6 0x174c67c869d0d82 0xfb267cc39f0756 0x14f429f84f90a06) (w 0x20d43dd89df09ba 0x61444785650dee 0x229c25580e51152 0x168c25643ed8916))) (q (q (w 0x1b5c16183ec9a73 0x12ac06d8b930d52 0x197445b8b671a72 0x2ff43268421084a) (w 0x18bc1c4840507e6 0x36e45a84290ba6 0xfb644783230309 0x2cec3bc813b0616)) (q (w 0x17c4508365164e 0x8244b9821900d2 0x22a400583f90c96 0x2b6c25184c7094a) (w 0x131e2e984c50502 0x70430a8cc70be1 0x174c3258d1712e6 0x17c40fa868092e7)))))) (q (q (q (q (q (w 0x91a663c1c10c2a 0x75469cc5f10402 0x199451081c1043a 0x10d41fc89ad198e) (w 0x1b2436289730876 0xe2c26284c70d3a 0xeac1cf8cf901b6 0x36e1c685d30752)) (q (w 0x17c21d4c5a11151 0x8740ea8435840a 0xa6c03685d30382 0x131e30a81c08877) (w 0x131c663c2050c59 0x1e845b38b930d8e 0xeb45aa83fd0712 0x1b421d800b074e))) (q (q (w 0x379a3d0c5d301b6 0xe2c251869d0d92 0xe9c5aa87a107ea 0x174c21d800b075a) (w 0x2d5221dc06d01b6 0xeb41d381c1040a 0x174c21d8299135a 0x12b221dc06d01b6)) (q (w 0x25823d0c3b1000e 0xfd43d04961875a 0x27a45b943f58716 0x25841fa8385074e) (w 0x1b421d86a7098a 0xfd606d85d30c7e 0x8ea21dc9eb1859 0x7dc0e049d593aa)))) (q (q (q (w 0x1a7435382b913d3 0xe8c1d38c110876 0xfd420b80db070e 0x16841d8443b8ba6) (w 0x76c00549eb800e 0x1a7436486c513d6 0x191406d83fb0946 0xfd420b843b0716)) (q (w 0x15941f649eb8ba6 0x25bc41a86f70df2 0x17c40ec81d51422 0x13440e086650c2a) (w 0x1a7445b86a90d92 0x1ac1d8849f17fe 0x22a41fe800500c2 0x10ec1c58adb13d6))) (q (q (w 0xfd432284170c9a 0x25ca1f6c0db0ba6 0x127c5ff869d0d92 0xfd62e98389098a) (w 0x18b462382951ae5 0x76421a443b837e 0x1b5c0e0869f054a 0xe2c32d865d0876)) (q (w 0x86410d83b107ea 0x2ff406d80050012 0x10ee2e983ed0c96 0x25841fa8c5916cd) (w 0xfb45fe85d3075a 0x1e8432e8b6687eb 0x8723d0c5d30716 0x76c33a8299048e))))) (q (q (q (q (w 0x35243258bfd1a2e 0x25862e984c50712 0x1e844b08659198d 0xfd45aa83b10bda) (w 0x2ff406d85d30876 0x1b140ed43f587da 0xe24251869d0d92 0x13e4281879083b7)) (q (w 0x1eec1f784dd0f4a 0x114c33588071446 0x80424580c310aa 0x1974458862d16ce) (w 0x10143ea8425083a 0x352400f81db0716 0x229c5aa83b10bf6 0x36c452838d0c5e))) (q (q (w 0xfb45fe864d116a 0x16841fa85390ba6 0x92c06141db87ea 0x1d7411e82371aae) (w 0x86c02f889d06ca 0x192c1048a910432 0x36c1e583c507da 0x174c0ed8c110386)) (q (w 0x38c37f855281b7 0x12ac34e86a716ce 0xfd628389f28797 0x2e4c4d886c713d1) (w 0x304406d800b0796 0x76c1c383a3074e 0x36e2e983ed17fa 0x18640e041db9ace)))) (q (q (q (w 0x174c5a880da874f 0xf2c0ed84a68797 0x1a7a0edc0db0ba6 0x174c06d81db19fa) (w 0x196c309838a81b7 0x18b41c28d1683b7 0x131436186c703b6 0x34dc0e082950d3e)) (q (w 0x14036821917fa 0x257c2e985f903f6 0x78410e43cb81b6 0x1a7c07382990016) (w 0x174c2fc82bf0d3a 0x1c321e5c3cb01b6 0x11746e643ed8aaa 0x7ec1e581c08877))) (q (q (w 0x36c4af85d30bf2 0x17b6159869e8797 0x17e40fd81c10d8e 0x1e862e980db12be) (w 0x35923d2c7750591 0x1e863d085d30796 0x76c0e082b30989 0x257c2fc81fb0f42)) (q (w 0x174c1e5864501b6 0xf2e0cd8b9481b7 0x1e862e589830e1d 0x22d24b0c30313b5) (w 0x21d4453850705c2 0x220a4b9c9610b3a 0x24b24c1c4ff0a0e 0x260e4c1888b0a02))))))) (q (q (q (q (q (q (w 0x243e487851310fd 0xb8445a89571155 0xb864fb896112e6 0x25ce1c383890909) (w 0x24524f5c48b0d4d 0x24fa487c983121e 0x201c335491587c6 0x27ce08b800a9307)) (q (w 0x2d4628385131ba9 0x22925fec875116a 0x1941214c2d8b4a 0x33e60e881c080cb) (w 0x33f645a84ff114d 0x3102170cd7105c1 0x68c42a888f08ba 0x26d2620c189035a))) (q (q (w 0x19412349b58432 0x174212807880cb 0x345e0c081870e1a 0x8e42178b5f115d) (w 0x22946ab84511352 0xd961b2889d10aa 0x2d7e236847f1aad 0x22b469bc0db1165)) (q (w 0x8040fd82469acf 0x375630f88449b9b 0x17546fcc1d50381 0x21540ce88aa9bf7) (w 0x37fe10b8b049bfb 0x38061c283890a65 0x3342273c4e71721 0x37f44514b9180c2)))) (q (q (q (w 0x15e6362857899a3 0x2f7a6cdc1191b35 0xd745e94bdf8a32 0x380e1af899c97a7) (w 0x1d6a66cc19519b1 0xd74614475b86c2 0xce1c880329853 0x25721e5c35f0795)) (q (w 0xd744ec495d86c2 0xb861708c4486bb 0x27604e8005013d 0x27e08e8007023d) (w 0x362208ec58d17bd 0x2469a411f8546 0x2f7e1c28c3c93b3 0xca147c19b051d))) (q (q (w 0xca451d40338a2a 0x2c0e98a4e987b 0x284418e82150382 0x1b5c34f4a4f9426) (w 0xcec4a84c45898a 0x257c2e98b5292a3 0x34d62e585e296a7 0x3626485845110e1)) (q (w 0x381642984511125 0x2582703cb130485 0x33e470349619b46 0x17961ca85e49c13) (w 0xff24b0c96113ed 0x74452649f78826 0x281c55a4e0b83be 0x383e0348bb49c1b))))) (q (q (q (q (w 0x38462f88c110c59 0x229a709cd8f1155 0x341c2704e158752 0x385e1ca85fd1a0f) (w 0x114c45581b310a9 0x2b6c5c94e19889e 0x38762d188a89c37 0x87270fc5a5114d)) (q (w 0x3886322864300da 0x23fa307cc070c1d 0x2a603c86508a6 0x32bc4544e23812e) (w 0xe5451a88ac9c4b 0x16f43854e27871a 0x35f66be85f89c53 0x1f5a715c3e30c71))) (q (q (w 0x170c33f47d78886 0x38be62288b29c5b 0x35d2718c2171ad1 0x5344544e338a26) (w 0x16c42b5855b111e 0x1b8c538882d1396 0x17ec10285130382 0x22dc5d38845116a)) (q (w 0x38c46b888750312 0x9c44b088a106ee 0x20a43714e359156 0xb6438585fb0aaa) (w 0x144c4b088a1057e 0x25aa414cd7110ea 0x5ac221870b0d52 0x376410281b50d02)))) (q (q (q (w 0x62418b882905fa 0x22d428989611142 0x38de6b888751156 0x15542c08b6d1151) (w 0x110c4b586a90e16 0x1f404c8681114a 0x293c1028855036a 0x38dc53882fd1bb2)) (q (w 0x35a45d388b50a26 0x35c443a8189000e 0x9c41bb8e31115e 0x25844508e351156) (w 0x11a45ee818496db 0x2ec04d8079036a 0x19f434082470cbe 0x2c10281f701b2))) (q (q (w 0x29c418d821505fa 0x6d271ccd71063a 0x91c71b80bb028a 0x8140fb8d830d02) (w 0x38de6b889611142 0x38dc0e082b31051 0x9c45d388b51c72 0x38d445583770312)) (q (w 0x20a65b689611142 0x363a5b6c2711c59 0x2094530863707c6 0x22d44598a810dbe) (w 0x166c65e4e2d8c9a 0x38d47168dca9c6b 0xafc6c0820916da 0x21142fd82050382)))))) (q (q (q (q (q (w 0x2e9c0d58e31115e 0x22846d183771052 0x38a25b6c27112c2 0xddc10281c1057e) (w 0x38a42e186809c53 0x2db41388da31052 0x20a46d185b69053 0x6d2414c9611142)) (q (w 0x1ea236c47108da 0x2540614b6d884a 0x38b606e831a9c53 0x29461a18c3114a1) (w 0x19f271ac6591741 0x368c5084e378c7a 0xa7c6b94e399052 0x38ee1f189a49ae7))) (q (q (w 0x22aa71ec4931b7d 0x168c4524e3f8b36 0x21b422989069c83 0x2514355894090db) (w 0x5943a088409c87 0x1c619f8071156a 0xd063a487810681 0x2fac3c0cba71169)) (q (w 0x38e4458887510aa 0x6ac45581a3034e 0x2fae4ed85b71426 0x89c32a833f111e) (w 0x39165098e391162 0x1bdc13082af0681 0xd064b0864f156e 0x209c45483db0a81)))) (q (q (q (w 0xc741258137029a 0xd0445782171c62 0x1f6c4ef8a55140e 0x28442d987d90fbe) (w 0x3914191818906d2 0x22ac0d3885508ba 0x276c2db888f0356 0xd065098e391162)) (q (w 0x74c1ff8d2d048d 0x3e40e0800b0712 0x2e440c282b701b2 0x229c1fa878087ff) (w 0xffc2a985a10916 0x85410b8beb0496 0x22a40a6831d0636 0x15542ad86f30dea))) (q (q (w 0x22ac44f88750682 0x223c0d381a30356 0x276c2db8a111426 0x114c3d743418646) (w 0xffe42a88b3114a 0x1bd62b585651c25 0xffc45847af8682 0x22ca1ffca131c72)) (q (w 0x386445248279502 0x38e445889db0b6e 0x1bb44134b919426 0xc740358150904f) (w 0x167c2014beb9a3e 0x166c5f58215042e 0xd040ac83231422 0x38642db4e4793b6))))) (q (q (q (q (w 0x284c71c88b113b6 0x193c50f88ae9c93 0x2e9c5094e4b8c9a 0x393e2fe86de9c9b) (w 0x1ecc217807d149d 0x18dc0a88cbd0ffe 0x28444ed8209042a 0x385a527c8a907c6)) (q (w 0x22d445381050a0e 0x38e44588875113e 0x28246b44cbd9426 0x293c18c8e178532) (w 0x32f445680db115e 0x284c2db8e490362 0x166c50889db023e 0xc8c35488270b3a))) (q (q (w 0x391c725834102b2 0x22947268e391162 0x284c4ed8a110b3e 0x21d46e088b4949f) (w 0x16dc50981b10b3a 0x1bdc41d895b13b6 0x391c7258e4d149e 0x38e445889db1422)) (q (w 0x992527c7af1426 0x259c33781f30e8e 0x38c44574265889e 0x2154132826f0c9e) (w 0xc8c1b48a0f1422 0x29541a0833d1c8a 0x16dc0c484af0fbe 0x38e445887af13b6)))) (q (q (q (w 0x99652788ab1426 0x6d23a3c2991165 0x16dc13280a31ae2 0x293c1a0815913b6) (w 0x70414c869e84cb 0x9141238cd503a6 0x292c08f8d2d0016 0x1aa44138a1113b6)) (q (w 0xc8c13288a51c9a 0x310453f88748fbf 0x20fc41d89cb12b6 0x393445a87df0dee) (w 0x38e445889db0b6e 0x293c45587af1426 0x310422e8bc68f5f 0x92c13781b510aa))) (q (q (w 0x276c2db8a110f5e 0x5645098e391162 0x1ebe52788ab0682 0x85c50f83f717d5) (w 0x1ebc326864f115e 0xd040ac8265114a 0x22c450889db0646 0x175a132ca131c72)) (q (w 0xa64124834183c2 0x35a40058a090132 0x284c4ed83191a3e 0x17f435c47af9422) (w 0x1bec15884bf077a 0x20d40b185e70bc6 0x1f344ef87411302 0x328c09b85410fa2)))))))) (q (q (q (q (q (q (q (w 0x22b42eb800b0d0a 0x34740e985650386 0xde40e0888f0486 0x22a43d78343068a) (w 0x16dc0c483f907ee 0x287c1ed865304ca 0x193410b86450b92 0x22c432788af13b6)) (q (w 0xac65088a131c72 0x53c45589e11151 0x2c65181b3026e 0x34740e985d70136) (w 0x223c1228243136a 0xd0c1a283790382 0x38e445885b70312 0xf6c10b86451426))) (q (q (w 0x229450889db143e 0x1eb42a888a8829f 0x92403e83ff0dde 0x2c14c85d703c2) (w 0x1ac1378b911412 0xc746b48281026e 0x22940a783191a3e 0x287c32283db0562)) (q (w 0x193432788af042e 0x38e445889db1422 0x264c4ed406b9426 0x35a41bb85b6829f) (w 0x53c50989db1422 0xac607286a6829f 0x58c07580ed1a99 0xc39d40eb82ca)))) (q (q (q (w 0x40407543798286 0x6ac0d8888f10ea 0x62450985b31156 0x38521fbc9db0b6e) (w 0x21d445581050ab6 0x223c1fcc1a30356 0x19bc13083f70dea 0x20fc3a08a551396)) (q (w 0x22c42db8841107a 0x1ac1328a131c72 0x284a1fbc89f13b6 0x227c4ed85b707f2) (w 0xfe437a888e87f3 0x284c71c88b1156a 0x53c10b88af04ca 0x10ea1fcca1113b6))) (q (q (w 0x16dc1fc83f71c32 0x276c5098e391162 0x21043a0816287ef 0x15ac4e18ab5024a) (w 0x6b4455888f10ea 0xfdc42a81b3034e 0x38e445885b70312 0x22bc03582651426)) (q (w 0x28444ed814f042e 0x16cc207804c87ef 0x20fc3a089cb02ce 0x144428581251082) (w 0x15ac4e18101156a 0x6b4455888f10ea 0x16dc0c481b3034e 0x9945098e391162))))) (q (q (q (q (w 0x53c10b88af00d6 0x33444f8a1113b6 0x36fc0da404d87ee 0x227c2db8123020a) (w 0x1360ac89db009a 0x16dc0d88c411155 0x284c71c88b113b6 0x1cec0268140824b)) (q (w 0x49443a81010006 0x29844e5863700ae 0x3341fc8835107e 0x824035896107ee) (w 0x276c0a78217115e 0xc4001c89f1422 0x8b2026c8550e6a 0x40638c8d4d04b6))) (q (q (w 0x59c05780ad0cdd 0x2b639f87350256 0x4a405a82610201 0x134056815f01da) (w 0x1cc400185b70312 0x215441e8a551082 0xf8c04583e10e22 0x2ad441a8a610c6e)) (q (w 0x284c71c88b104ca 0x85c457806b0412 0x1cac50889db029e 0x19b2026ca0f0e2a) (w 0x3bc130879b0c16 0xf84026816301d6 0x295439f85b70312 0x20d45308637107a)))) (q (q (q (w 0x38e44588265156a 0x22bc03582091426 0x28444ed814f042e 0x2ada026c71d10aa) (w 0x1cc13083eb1c92 0x1341bc816501d6 0x6244b0871d0f52 0x20f452a873f0b6e)) (q (w 0x2ad441a8a610c6e 0x284c71c88b104ca 0x85c457806b0412 0x215450889db029e) (w 0x13409c8d8e809b 0x6d4132873f0312 0x276c2db81590246 0x15c0378164809b))) (q (q (w 0x1e5c1e0803080af 0x98405881bd0cd6 0xc6039883d14aa 0x1be55b8e191b95) (w 0x1c407780ed0062 0x1cd4001816502c6 0x48c0da883d14aa 0x298431b805702b2)) (q (w 0x38e44588ab5106a 0x22bc03582091426 0x1cfc508814f042e 0x276c2db818904ca) (w 0x57c056403190aa 0x6245098e391162 0x387a038c9db0b6e 0x19ac1e083bd09c2)))))) (q (q (q (q (q (w 0xf84452879708b6 0x6f439c814307c6 0x2584130825b0e92 0x1f0c5098e391162) (w 0x59c07780ed00de 0x134000803100e2 0x62442a81b500ae 0x1cfc09180030b6e)) (q (w 0x298431b883d14aa 0x22c41328ab5106a 0x1ac1048a131c72 0x276c0a78217115e) (w 0x2292000c1591422 0x16c425785011c3e 0x16dc0c481b31156 0x284c71c88b113b6))) (q (q (w 0x22ac22e85b28007 0x2154000888f0356 0x22c42db81890006 0x64ed8a131c72) (w 0x22ac2cb85130f01 0x6240d381ab10aa 0x284c71c88b10b6e 0x1bd4000400393b6)) (q (w 0x2ad2000c003111e 0x223c000883f0dea 0x284c71c88b10006 0x53c10b88af04ca) (w 0x223a000ca1113b6 0x2ad42db81ab1bba 0x22bc00087db140e 0x28444ed814f042e)))) (q (q (q (w 0x284c71c88b104ca 0x168435e88a68007 0x223c0a685530916 0x22ac2ad856b1152) (w 0x2ad41ed85550006 0x1eec5308a070c6e 0x22c400087d90fb6 0x1ac1328a131c72)) (q (w 0x53c10b88af0412 0x644f8a1113b6 0x223c3ed856b1c19 0x6c40d181251156) (w 0x85c457800110ea 0x38e44588265029e 0x276c5098a110b6e 0xe01f81c08003))) (q (q (w 0x2ada018c6a11165 0x912026cab50e26 0x9ac6ec405784e6 0x1be048824880d7) (w 0x22cc038c29f0631 0x22e12c879a80e7 0xb94056c2dd0381 0x1fec4ad86de815f)) (q (w 0x193c52285fd0c6a 0xe344fa40b1915e 0x81445a8a350a0e 0x1aa42ea81c105ca) (w 0x229c35086a714e2 0x2c08b80e101ba 0xa7c56680fd1b8a 0x28fc10a82171426))))) (q (q (q (q (w 0x35c443a89611142 0x229c2838d06816b 0x319408b88b501fa 0x17ec005838d015a) (w 0x17c46a485f9086a 0x35c443a89611142 0x2c06e8a7081d7 0x70463982d71b8a)) (q (w 0x25844508a13042a 0x19f445840ed947e 0x18d4371864d0bfa 0x1f043dd8aa1104a) (w 0x390445440ef916a 0x13846568e270203 0x3f4453850701de 0x22bc1048c65022e))) (q (q (w 0x29144598d7110ea 0x91c2ec80eb115a 0x228410b8a13042a 0x22d405a8a3f12c2) (w 0x384a092c0ed040a 0x284c7138c77144e 0x2892094c8a5147e 0x22ac4548451174a)) (q (w 0x2a02095c59d0b42 0x1b8432686a90e12 0x205455088250c6a 0x65c09586931036) (w 0x24445288550066 0xa04189807d1a5a 0x340ee8d9b048e 0x85410488a30016)))) (q (q (q (w 0x25844508217115e 0x22d46b88875147e 0xf8c1d440339426 0x17f416c88b08257) (w 0x228437086e31502 0xafc45a8d7112c2 0x18e40958c2c8273 0x70409c882514c2)) (q (w 0xcc14e812503a2 0x228410b88af0412 0x4ae5098a3f12c2 0x284c09589bd1159) (w 0x228410b86850bb2 0x378a095ca3f12c2 0x20940e181df0fda 0x17ec10286e301da))) (q (q (w 0x50e45a8a3f1426 0x7042ea82bf0d3d 0xa7c05a81d103be 0x228451f82171426) (w 0x50c09540b592c2 0x29140e881c105ba 0x85c50981df115a 0x1a1451f89611142)) (q (w 0x53e2898dd28257 0x70416e88b50256 0x35c443a8a3f03a2 0x53c019412b9426) (w 0x35c443a88b5024a 0x91c07588ad148a 0x284c10a812b0bb2 0x28fc4b088a1042e))))))) (q (q (q (q (q (q (w 0xce50980af0d0a 0x3bc42a81970251 0x6fc1028d2d1bb2 0x22d407681250a0e) (w 0x3ac4568a45015e 0x284c451824700fa 0x21d445782150412 0x85c34285d91ae2)) (q (w 0x229c51f89611142 0x382c45840eb8066 0x178c31a85fd0c9a 0x4e441287ed14c2) (w 0x291445a85070286 0xb440e088ad05ba 0x3ac0e181d103be 0x85c45782091426))) (q (q (w 0x21d451f89611142 0xcc45386851ae2 0x3ae5a888748067 0x22a2076c5b11155) (w 0x1eec1ba8cad15a6 0x1b8441788250f1e 0x366c0cb88a70a0e 0x374139800b10aa)) (q (w 0x2c416b88b101fa 0xcc540824b047e 0x22b42ea8d731166 0x1bb44518d7110ea) (w 0x85c10a8209116a 0x2c651f89611142 0x1a84412848b181d 0x141c2fd85d90dc6)))) (q (q (q (w 0xa44538a350bf2 0x3f406e800b1b36 0x85c05881df05ae 0x228418c831b042a) (w 0x28fc6b8887512c2 0x141c65640b1916a 0xb7415f80b081df 0x22846448c730382)) (q (w 0x22ca058cda112c2 0x8fc019c0b50066 0x368451f831905ae 0x228205ac9611142) (w 0x1c22092c96118e6 0x258445082d90cea 0x58425b856e8253 0x32b426f85b10816))) (q (q (w 0x272c4b48375025a 0x20b43c787370f76 0x4e41c9882f104a 0x22b4522862712f6) (w 0x141c45985d90bf2 0x22ac0cd88b1116a 0x32240e082bf1aa2 0x4ae6b88875116e)) (q (w 0x17542458d091469 0x4a40958c010d42 0x229c12385070496 0x366c0108029116a) (w 0x70400580af057e 0x85c06e80fd05aa 0xc6418d80b5042a 0x2c445b8c89024a))))) (q (q (q (q (w 0x22846d088a3147e 0x2c66b8887512c2 0x7f40fb80330485 0xce05882df147e) (w 0x2152058cd9b13e5 0x22ac04a80b59b22 0x32f4452859f048e 0x20a44588d7110ea)) (q (w 0x284c2db837b1422 0x22d44b088a10066 0xafc3308708824b 0x81431682fd070a) (w 0x1f45c889fc8253 0x17dc123838d087e 0x4141bd8125115a 0x21d445a8507113e))) (q (q (w 0x85c5d38129114e 0x16dc1bb8001116e 0xcc5098a111052 0x4a64b088a11ae2) (w 0x4a40fb8daf05f9 0x20a46b88217174e 0x284c2db83771422 0x22840198001116e)) (q (w 0x1524256412992c2 0x347409288ac8257 0x36040e081f705e2 0x16dc1bd8a110252) (w 0x258445080331426 0xdec1218a10824b 0x374a094ca130b6e 0x4b60c485551c66)))) (q (q (q (w 0x1fec4ad80eb0dc1 0x229445483e30c6e 0x2e8432685a10b4a 0x4946b88875025a) (w 0x22dc22686a9115e 0x20a42db83770002 0x22840198a131422 0x32ac36940eb92c2)) (q (w 0x22d2092c44d1ad6 0x284410b820901d6 0x3ae4b088a10066 0x4b62ea83ad0bed) (w 0x258445080eb0251 0xafc09240eb8066 0x284c5d380ea8253 0x367450940eb8066))) (q (q (w 0x4e607581f70066 0x7dc09c8da905f9 0x20a41bb88b701d6 0x284c50885b70002) (w 0x25844508d710066 0x3ae2a58bea8067 0x110209ccb0b0d1d 0x124c2a141438742)) (q (w 0x57e5488998829f 0x21520b0c11510e9 0xa7418d416384ae 0x211c64941658016) (w 0x14fc5cc86fa82cf 0x25bc3e788350357 0xe54452422d933e 0x9861ca849c84b7)))))) (q (q (q (q (q (w 0x19fc132c64d106d 0xb4606d88ae853b 0x140c36e42d59166 0x263216ccbbd19c6) (w 0x36d21bac507020a 0xd2c18d43779b02 0x267c3d9843286f3 0xea63088c468743)) (q (w 0xef64b0820d0ef9 0x23021f5c5cb1235 0xe2a1fbc96106ce 0xd1c18c43f988ee) (w 0x103e1a3870887ff 0x10d60e182090485 0x214221dc1cb0fe1 0x1e222dc193031e))) (q (q (w 0x12760c3818100ba 0x91225bc9611a89 0x12fe00280230442 0x16ba2a5c13b111d) (w 0x350c3a545518a26 0x15be23886808ad7 0x2ce2305c9610e1d 0x20346f5471392c2)) (q (w 0x7d4124472b84aa 0x178c3548aca8493 0x275c3f786df1706 0xa045c1473192b6) (w 0x1cee14c8c008e6f 0xdc239fc209046d 0x1094332437184aa 0x1df62498d3e8e83)))) (q (q (q (w 0x10bc1ca83e31261 0x215c47a47a98862 0x72c49847ad917e 0x1ebe11d89a7119a) (w 0x9fa3e0c1fd04fd 0x1f4606280c103fe 0x1a823edc26f06f9 0x74c12347df853e)) (q (w 0x1fee19a8b848fe3 0x12b2406c455186d 0x9ac0e048139026 0x15a42b3879a902b) (w 0xfee1fd864a9037 0x3652413c50f1641 0x2d5a414c6ab0d6e 0x181c3cd482d83c2))) (q (q (w 0x20ee14b831a905f 0x38420e7c015039d 0x16ba420c5f11b9a 0xcbc38f48579a36) (w 0x24c654a8634917f 0x2a307c3390c1d 0x34c5ea497b828a 0x1b7c378866c931b)) (q (w 0x269e0e585e29327 0x9124dac2e30381 0x23452449bd8432 0x27862ad85b29387) (w 0x91a4f9cd491af9 0x7546fa49f583ba 0x195a512c5d3141f 0x11fc33f46578e92))))) (q (q (q (w 0x289e65f874a8e93 0x12b2524c2631ab9 0x1c92525c6a7098a 0x7d40f54a4f88a2) (w 0x1bf43188540952b 0x281c51581aa8c63 0x2b2e5898d1c8357 0x1a024f0c45d13c1)) (q (w 0x2e241c54ad3878a 0x2bfc23b847d0a62 0x2c4e30a8d929617 0x19bc2d9864d07d9) (w 0x1e2c3c68a551396 0x2c865f686a087db 0xf5e1eb83d10d01 0x3452045c4550115))) (q (q (w 0x1afc3854b398046 0x8146c98c1496a3 0x2e463048a7c970b 0x17425e3c55d0e49) (w 0x5c11e85e7041a 0x1d34399810b001e 0x12dc141828919d2 0x25840e582c9059a)) (w 0x294c210838a801f 0x9ec2b740178cfe 0x1cce28785ae8217 0x5f6c55b0df5))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214837311),(1,98966315344009),(7,487335863141163287114828180921304421359640),(9,827042477460455760500823244872),(11,8892326058356893155504),(24,134154512908402),(25,63),(38,37783101309053563100954672),(43,1085463728873414798),(50,96768768655499),(53,6899893027718909018257),(55,788223404419457159),(56,1094478076094898346),(57,846779546565165170),(69,279803768429039432424491483185),(71,113809252556943),(78,113261375783055),(79,117659959230615),(86,16711606440),(87,2039991),(88,7932924208295196156042),(90,5313207290912582672409),(104,34456378341592113233592347),(109,16309379303),(117,66800641758581733673107611),(118,1585390220311461920),(119,103367622207080622914215958),(128,737358),(133,1085495067438227601),(142,9335146994218279608473),(143,1099011912359174291),(146,76473708765688922161774772),(148,76473708779200820958544060),(149,8154424767462272884882),(150,8634121186418619629703),(156,111834567592453638510764082),(161,7674777890850203615367),(167,12765664862997775466522),(169,119859250954395),(170,123709286916303),(175,8670987630975357599883),(176,118209782145048),(177,79172420902959),(178,6936818045460759527558),(179,4612231017210392854588),(182,121508115734677),(213,1032515441575152628765896966170),(222,222104838832168),(231,10847144907794660253719),(237,8892398125847945208020),(243,126456052433063),(244,1035923583082487945),(278,601692660903768064224295092250),(292,797233352721899662),(296,13577348635934796931113),(300,1842034374364004401),(301,113256610586695),(304,56831271426894235342291427456484769871),(306,1067421837338067004),(327,36573585126059736195104793),(334,72845455270018331017986108),(339,8929070911221920907410),(342,921139219441970303187357958226),(344,1094498966211616915),(360,16309346410),(362,15503081578),(364,62476251402708055010567876863376916520),(368,13023802172143867002909),(381,136352328237208),(383,11806208975237906956305),(388,7505387856700126030729720984199195),(416,1089995916138832007),(423,106115557032093),(430,5050916748228279694518374927654944),(433,105565600006207),(434,6775072594737610544871108510490672),(440,96718234826099057001619488),(442,36573843357957120254591001),(443,12550791338),(444,1139513522210095258),(449,220457719136328),(461,846849518089030855946956030024),(462,1932097572630626384),(464,355825057190625294),(467,136904835915956),(468,75264524642109965081100456),(471,4665484109443757495728421985124487),(478,32644945066126123295170586),(481,53198639723788536736989320),(485,436884901674221593),(491,132504641470601),(501,8486484121854260568154),(502,794833976715789493584905240608),(503,827043686533867342118183862342),(506,4464634531228745654297),(507,102266795712559),(508,1085484072456224913),(509,1058470171944239243),(511,1139516821147631786),(516,1504253408134668358),(519,1139544861982597307),(523,129207784546474),(538,96768767647783),(541,31435871654545605177761814),(550,1139544862251368636),(557,684626314707345437),(559,29017319088589939268976656),(560,3383607),(561,132505379938511),(562,116562259992721),(563,279805883901564223847603159054),(566,8892272009660383592600),(572,132506252378321),(579,1080987069898670224),(580,16980582641),(590,66498447197151379519078544),(595,9187577560622870315190),(599,12987016787981905813536),(603,1396179110363324454),(607,8633913992795529732231),(610,133605831123122),(611,132506789404852),(613,133605831155925),(627,119861331779735),(664,136903761952921),(677,85768014356507),(678,138553095626845),(680,12987052816778924785689),(693,279249568330498086),(694,29017651170518961222123548),(695,1085495067438088337),(697,123709890977992),(698,1693419988130127897),(700,1139544312226996437),(702,139103053766856),(703,121510733349021),(714,1135030266232520860),(715,12987016787981636993041),(731,102816552321087),(754,13208337187767973437478),(758,134156727894197),(770,13208413748962376736809),(773,3473467),(775,2535598337803953519229346177777704),(788,9187577558973267247304),(792,7708172341677700124820318760296474),(804,9335174031210683580598),(811,33853944816841031007174696),(820,36574175444400737622671392),(827,12765628834750780792858),(850,1099002567986659442),(860,36272091640008665385730100),(862,12618009843415447429145),(869,1085484072456257681),(870,139104932823221),(872,9150688575525389566132),(874,9298280542513307254996),(890,8389369885),(903,3473470),(904,213856219643910),(905,32989308665882),(906,216055242899462),(907,218254266155014),(908,213308745809960),(909,222652312666118),(910,224851335921670),(911,224853617901608),(912,1896113853574864934),(913,3023169),(914,436899746759032864),(915,3547451),(916,309519165923766794971811274812),(917,299615645646426766220944859168),(919,3481873),(920,1042418959786412277015595376678),(921,12987052816778924785737),(922,3514649),(923,1396214295138066470),(925,1139544311555645621),(926,134155586912370),(927,11142603570144931602470),(928,138554573168781),(929,3318049),(930,3350817),(931,102816485367922),(932,1085497267669303441),(933,3539006),(934,3187043),(935,846779546028261515),(936,3186983),(938,17531121683048928624328710),(939,3350827),(940,3187015),(941,19647258394225192691040270),(942,2482238),(944,126455515504774),(945,33851841631294956146851856),(947,136355079839911),(948,168776242905094),(949,36574286084320138648584224),(950,284754017687187866719820660758),(951,11437445230550093021231),(954,3547447),(955,3383611),(956,3416379),(958,111829918476942290041921591),(959,1711498158918041660),(960,1581176),(961,136355885244595),(963,1139544862318485692),(967,3547457),(968,218258695880776),(969,195168951697480),(970,3318091),(971,222656742391880),(972,1090000867430719627),(973,224306009833544),(974,1824024375511933004),(976,4243233078742872473638),(977,76473745650166570851860680),(978,1950092727203282982),(979,100949254004974105169363023),(980,827014676888993628745944915982),(981,3088719),(982,8855301942176215605295),(983,6125867125761139547940346212507662),(984,3481935),(985,3514703),(986,123709622419609),(987,186372858675272),(989,3383639),(991,284755528881373903497283764246),(992,131954281685166),(993,3514711),(995,1085497268139204777),(996,121510196502728),(999,3514715),(1000,594274090083935931278956806284),(1002,1085496717980950733),(1003,623996742093032377856328007761),(1005,869298093920878737),(1007,1099011913835569335),(1008,3023201),(1009,7708172398800109287980992372891677),(1011,1035941177416278159),(1014,3383655),(1015,3449191),(1016,792729753027199111),(1019,2974017),(1020,3416427),(1021,1842040971433844776),(1022,32342381650910976496230442),(1024,1085494518957662409),(1025,33853944816845430664527916),(1026,11806208975238712262685),(1028,563013731270246460),(1029,3088753),(1030,13577366650333038387277),(1031,1085489020191482032),(1032,13577348635934797078569),(1033,69521278372144197561409710),(1034,98967926202513),(1035,3416435),(1036,3449203),(1037,1837537373954220104),(1041,36573880323514957748928556),(1043,12987052816778052313120),(1044,37783396502000237560561704),(1045,7084252354570109820987),(1046,1040455772629491847),(1047,15053088161831360036940),(1048,128654538793115),(1049,981878737481195666),(1051,563009333223735356),(1052,65893393987040003142942866),(1053,846779546430816403),(1056,74962256293718159898493070),(1057,436899747296051262),(1058,1135039612953886896),(1059,3121214),(1060,3440702),(1061,2629694),(1062,2809918),(1063,4612194984014522073136),(1067,7708187196958688130282974519984208),(1078,8929151952371149840465),(1116,105565331505215),(1117,539799890179890218030453997600),(1119,15089999635786899030056),(1141,8486466149785069477952),(1159,1117015867252736089),(1162,9298212923638247186507),(1176,109414243783225349371682914),(1178,8929260079443331440723),(1188,100949475365906288218857546),(1189,14832836817),(1190,9150621011627119288416),(1191,9150621011629736509529),(1192,37783211921949166332543005),(1193,9150666047626010296409),(1194,139104597278901),(1195,83571004678233),(1196,136349643186265),(1197,3449209),(1198,36574175471422335386771488),(1199,1094503917638443206),(1200,516155),(1201,119311441690777),(1202,3383599),(1203,13577312604388730871887),(1204,36574175471427284195606553),(1205,4464634536726706651168),(1206,13872496542763753201752),(1207,3383358),(1208,9150670557827942711496),(1209,1080981022584717456),(1210,66528238829630),(1211,2891838),(1212,436897547735777312),(1213,842259452384067718),(1214,131951059804241),(1215,3099395317540793450536),(1216,3481959),(1217,1855545176132223056),(1218,100617260703894),(1219,1094475326778589318),(1220,4464634545523806371902),(1221,226507516444776),(1222,34457559077345613054541851),(1223,1117024664621293736),(1224,9150666051479267770566),(1225,931042135330241528719900909616),(1226,3022910),(1227,1053962173196869770),(1228,1058448728514674830),(1229,76473524293741835720483018),(1230,11806425149670294937632),(1231,3506238),(1232,8855139778499468304443),(1233,129204092354606),(1234,1860030631871332366),(1235,13208337187768711438383),(1236,11142671185715952746510),(1237,4464548962835691454496),(1238,1094477525801844870),(1239,1441220604597854256),(1240,138555110105300),(1241,72846340956976084891861126),(1242,12282396825),(1243,102266796662930),(1244,1139543212648366288),(1245,132505110650929),(1246,1058442681200525451),(1247,1139547611231568050),(1248,1581209),(1249,842269899086766219),(1250,1121530463808848073),(1251,11806208973588706598929),(1252,103914385932352),(1253,3514721),(1254,2892097),(1255,309514329630138468605683433504),(1256,2744382),(1257,360331405597065230),(1258,12359597778953730048014),(1259,3449143),(1260,8929066404873044705419),(1261,12483739711),(1262,102814874558598),(1263,3383643),(1264,106390084321065885076029457),(1265,1585390220311396384),(1266,139103322218696),(1267,1040432131049119914),(1268,1474727),(1269,133605830836307),(1270,3481903),(1271,119853948723275),(1272,3449175),(1273,8523413693231168536719),(1274,824255500577259655),(1275,981899631557959818),(1276,279249568330465294),(1277,3547439),(1278,64685131804301781553561614),(1279,1040432131183337622),(1280,136345952133207),(1281,136354474958935),(1282,29319698144468883111936022),(1283,3416445),(1284,106114953126063),(1285,213310893555784),(1286,12953485465),(1287,1121523315976298665),(1288,12215238719),(1289,12886392895),(1290,1139516821147631770),(1291,103366643826827),(1292,13023694084103609909280),(1293,842269349062525062),(1294,1058448728581857446),(1295,1062978718233223343),(1296,1094504467595583658),(1297,3383631),(1298,9187573052624927580329),(1299,279256166205571098),(1300,4612194984016132833342),(1301,3416411),(1302,1562797455048327190),(1303,1139547611231748312),(1304,1139543210634641553),(1305,1085494517078286505),(1306,1044962120432017583),(1307,1040432130981970062),(1308,1134992872366907451),(1309,292768064666468384),(1310,4611978786491248934941),(1311,12886327359),(1312,13208413754460270542886),(1313,128650578813027),(1314,133056611278947),(1315,116560246309013),(1316,13577312602188029632529),(1317,8966135553199758000274),(1318,9150670557827942449320),(1319,3579082724900241408017),(1320,70729281732942006387622062),(1321,132505715417264),(1322,3481969),(1323,15680277460337350541360),(1324,279807092827397356973113868320),(1325,1135030266030686301),(1326,8892371093803075444872),(1327,138554573168849),(1328,3383659),(1329,8929070911221921120426),(1330,1135039612953428137),(1331,6494024117452704669832),(1332,76171477306278366437310632),(1333,3121515),(1334,129756332163184),(1335,226507516346456),(1336,12550840474),(1337,76171219011303095710113958),(1338,1855518784765788192),(1339,1474737),(1340,8633918497494601515146),(1341,3099395317538511470598),(1342,1918659564040838266886),(1343,1693419988130209817),(1344,138555109056627),(1345,13651153631026661179442),(1346,8633913992245169733770),(1347,131949784834155),(1348,1139543212648243404),(1349,13208332681418425950255),(1350,9335169527061367455956),(1351,129207784136843),(1352,129207784038539),(1353,13872496541113814540313),(1354,1035927981732978822),(1355,96723400612527874823929888),(1356,1139544862318485724),(1357,1117027414004408500),(1358,139102986403957),(1359,139100838338653),(1360,3481963),(1361,139104060407989),(1362,96218677321870),(1363,1139544860908855477),(1364,13355929156954310008879),(1365,139102986403949),(1366,279256166205636650),(1367,1085497268072218825),(1368,1080977166776803345),(1369,1139544860908855483),(1370,14020088508102268911676),(1371,13577366650333239574576),(1372,121510599155912),(1373,136904298930380),(1374,874060931337305936670510252112),(1375,1914089222441615402),(1376,106115020226720),(1377,17833685210871661313736710),(1378,136355885326525),(1379,66801195268999683409158331),(1380,74960522106096258303393944),(1381,70730683680984159992750246),(1382,1094477526070509718),(1383,1094477526070542490),(1384,139104060383445),(1385,1085495067035623600),(1386,954875282531164297),(1387,977398780709625990),(1388,240188176162134634838995894304),(1389,133605831188693),(1390,1139544860908757149),(1391,1121530462063894697),(1392,136905573990569),(1393,118209782145162),(1394,1135043461982658740),(1395,1094498968359362743),(1396,563016481593032766),(1397,436899747295903776),(1398,414381199000584218),(1399,3948017612972844769342),(1400,4612122917624525439038),(1401,27506161805062804009533446),(1402,127007620407462),(1403,11806479192865823260701),(1404,132504104632497),(1405,138554371817693),(1406,13356005721448725102666),(1407,1121528813870252208),(1408,7626978365443625745080110658600992),(1409,9298244509318241820880),(1410,134702725243050),(1411,70427603630808318149271692),(1412,12765709902292852490266),(1413,75264598474125004569256081),(1414,1099011914909311159),(1415,114852565035847540638359585),(1416,13577312604388663763017),(1417,9335137998015349260457),(1418,133604756594739),(1419,16309174453),(1420,16711688372),(1421,8966176068551893532811),(1422,37782916796576828725092377),(1423,1085494518957400233),(1424,104581086502245966033936410),(1425,12987052816778924392473),(1426,396364600662540310),(1427,3407934),(1428,569517707998579937309006938246),(1429,4612122915973915475997),(1430,4612122917624927993888),(1431,563013732344234046),(1432,1855551773738893372),(1433,9187577559523492823249),(1434,1589839395724034140),(1435,29319661219450040407744537),(1436,1049465169229701263),(1437,279255615845777434),(1438,34088551858198),(1439,1657439569421631592),(1440,3579082729848245305369),(1441,76473708761179823231574216),(1442,13577312604388260962352),(1443,16711606452),(1444,13208413754460270772294),(1445,129207784259659),(1446,127558852821161),(1447,136904701657257),(1448,1139547611231649980),(1449,73450914556265487358607560),(1450,8560329705974331457736),(1451,1040455772629418119),(1452,1466536),(1453,1121530463808970968),(1454,1139547611231781084),(1455,1085491219280551951),(1456,972895731106103367),(1457,4462655053787590042416666524139660),(1458,896342341883292443312474710090),(1459,9298276039463033012434),(1460,1085497266327126161),(1461,136905372803252),(1462,130302598029450),(1463,1612416766616289350),(1464,73752592536779443454320793),(1465,8707921672962785788108),(1466,1139544312227045589),(1467,972895731105456151),(1468,1558330689396105298),(1469,1139544861982859464),(1470,9298244509318174605513),(1471,851278747542053002),(1472,1121528814205984976),(1473,1396151622304153638),(1474,9335137971073623384233),(1475,9150666051479267770439),(1476,9187573055923462799573),(1477,299615645535660739432410349608),(1478,2842686),(1479,73753441096000287909757084),(1480,299615645535516606649866469382),(1481,9003105606939157643476),(1482,35738289045536),(1483,596758433233301074223645048864),(1484,133602609111123),(1485,134156726722611),(1486,5030639290387257434695406313472150),(1487,76171514199766513923891408),(1488,1139540462862344379),(1489,12322888955985366491143),(1490,34759974995184208725999622),(1491,2040001),(1492,35738289143840),(1493,2007217),(1494,129207783759947),(1495,1139544860908806301),(1496,409872651034017818),(1497,2039961),(1498,792729753094414482),(1499,225331384385924658206408327174),(1500,76473450479738995181469900),(1501,33853944816845430664527933),(1502,37783101318056363772248104),(1503,1657421977235554384),(1504,13355929156955920621615),(1505,111225787599529900205940815),(1506,9335151511563212128460),(1507,3579078221850369851421),(1508,75264524642109967228846280),(1509,34155991687204314250870816),(1510,1139543212648267957),(1511,544757697290793403921059741836),(1512,8707921672962987213006),(1513,29319808829428677921341469),(1514,34457559077345613054541842),(1515,12765628834750780817487),(1516,139104664576168),(1517,4169401060405654708286),(1518,139103053611165),(1519,626470808782878213465190285513),(1520,132503232192657),(1521,9335169527061367455961),(1522,11806353092076257116185),(1523,1693419988130340905),(1524,74962256293718162583216328),(1525,8043694750228364476572),(1526,14020088509750865256508),(1527,1085473625686147217),(1528,9187573052624927908041),(1529,132506990485703),(1530,132506990485680),(1531,1085495067505336465),(1532,76171477315286115515269330),(1533,103375480398456633684475911),(1534,16644243545),(1535,1139544311555875029),(1536,1139544311555596466),(1537,1067481768373346442),(1538,846853145309220565352855535686),(1539,8265069165717538734161),(1540,1445708812874612768),(1541,103916399558813),(1542,9298276039463033086162),(1544,127008761258150),(1545,1139516821147566234),(1546,128655344132265),(1547,73450951463264434129682638),(1548,1089975025887764626),(1549,8929066404872709161106),(1550,1139543212648243401),(1551,5132051339918259620950751416254652),(1552,846779545692643467),(1553,1058449279075721355),(1554,118207768879242),(1555,11806479219254303875113),(1556,562985691509030944),(1557,9298276039463033012307),(1558,1761358),(1559,12618036865563303231567),(1560,8633923006042299809963),(1561,63144820480378256494233441151901745212),(1562,132505715417257),(1564,13577366650333038239821),(1565,134698295296062),(1566,2398355985197953187869),(1567,792358097817846377600728416288),(1569,9298240006267967611082),(1570,9298276039463032750258),(1571,8560329705972183711912),(1572,8929061901822569136274),(1573,136903762043084),(1574,8560329705974532849870),(1575,9298280542513307295960),(1576,76171514204273961841959128),(1577,9298280542513911234761),(1578,8892389116998885998797),(1579,16711581849),(1580,1139541013624946888),(1581,11806479192865823481888),(1582,562985691710447664),(1583,1139547609687875765),(1584,522480785270915134),(1585,127006881423459),(1586,842273746773524627),(1587,136904701657268),(1588,136904701190243),(1589,136905372827817),(1590,1139547611097555113),(1591,8707921668563933954147),(1592,9335137998015416770772),(1593,102816619585704),(1594,132506721845329),(1596,34760417753075723381891134),(1597,3039294),(1598,136905573990580),(1599,1094478076094898330),(1600,1121529911972421813),(1601,1914087023150121030),(1602,1396214294936739878),(1603,5132066197314388150353245138157755),(1604,1548456),(1605,76473745663681218024734920),(1606,309504657116650792613499191302),(1607,1085497268139327657),(1608,76473708765686172778922184),(1609,14020088512500852293692),(1610,8265136760399987286172),(1611,93696068076206600116166678),(1612,1585381974309830744),(1613,7707625170669437038695704552898632),(1614,1121529913046393045),(1615,132506722107561),(1616,1085497268072095913),(1618,1099011913835520147),(1619,1044962121035997319),(1620,9335169527061703000269),(1622,12618090910408166268950),(1623,12618090910408166268998),(1624,13577348635934461657136),(1625,8965964399367460831366),(1626,1040428282691043463),(1627,1139547609687883957),(1628,136905372598441),(1629,1139544311153000629),(1632,1950092727203184662),(1633,8892375600151817486536),(1634,284754017687187866719820660761),(1635,136355549880520),(1636,34156139337730741036646417),(1637,106114953126033),(1638,1117024664621359281),(1639,37783396502006285545832488),(1640,123158188392481),(1641,12765561280206010277917),(1643,11142603570144931602446),(1644,37782510927659966860230685),(1645,1058448728716075162),(1646,37783396411922195216072729),(1647,14020088505352482938909),(1648,9150404769024406110233),(1650,133603213598888),(1651,11806479192865823432736),(1652,1747432393037717551),(1653,123709890822301),(1654,1819489987075645487),(1655,102816485294234),(1656,1139531114798727325),(1657,792729752825897095),(1658,1058449279075868826),(1659,72846451542859436610936974),(1660,100617394970791),(1661,72846377854976078946623630),(1662,136353803935833),(1663,8486322025257252274310),(1664,1139544860908757171),(1665,1044962122311000233),(1666,1585388571379564576),(1669,1094478076094881962),(1670,8670987648019868237962),(1671,1094478076094660755),(1672,76472675500278829288685715),(1673,8117414157133615882380),(1674,1049465169229701254),(1675,76472675504782428916056208),(1676,1121529913046163637),(1678,1040428282691272873),(1679,103366643761299),(1680,544755278406032920444406988938),(1681,96218677100583),(1682,85768416796689),(1683,75264487744115471537578184),(1684,124258908258418),(1685,96768164479022),(1687,1657454962584191024),(1688,8265082710607321956496),(1689,8966135548799832473746),(1690,13208386729564038815782),(1691,15772475506),(1692,8523413671788208767118),(1693,1040450824424702118),(1694,76473561110659443088392348),(1696,129206173147179),(1699,777445085235297868103098425383),(1700,127008760782983),(1701,1040450824827379878),(1703,13651113095330943262770),(1705,12322934001327489499150),(1706,911186135677808726171221499951),(1707,113259361722383),(1708,105560699969583),(1709,12322888959833724805134),(1711,8264843975289668640829),(1712,85768417058849),(1713,105563586043937),(1714,1135039063265132714),(1715,15771517030),(1716,846779546095444138),(1717,9335169527061367193780),(1718,12282298521),(1719,1499289),(1721,9298276039463032807607),(1722,4464634536726975152160),(1723,109420848037343917704527946),(1724,136352328212647),(1725,69823103782471361639809159),(1726,8523413693231168536710),(1727,1094503917638443174),(1728,12550840490),(1729,11745444009),(1730,127008760971335),(1731,995413179554291858),(1732,9298086833846011830353),(1733,9150566928848098377817),(1734,1085495068646342832),(1735,1843290),(1737,1139543212648366256),(1739,12322906976431257542726),(1740,12322906976431257542670),(1741,968374537145409671),(1742,16711688360),(1743,981884786002575423),(1745,1581239),(1746,1139547611231781052),(1747,76473561182700542774075563),(1748,9335133468574245888175),(1749,123709286916241),(1750,96768768680078),(1751,1139542662825083061),(1752,71032730812578761746538634),(1753,1058470170803527855),(1755,869298644482121898),(1756,1135028616763613340),(1757,1067481219825541326),(1758,129205167055017),(1759,1843286),(1761,127558516785254),(1762,96768768532615),(1763,123703179026457),(1764,9335133471323024957615),(1765,1843278),(1766,128104850071694),(1767,1040455770549117063),(1768,123709286932626),(1769,1761376),(1770,9298280541963685331113),(1771,792729753027223687),(1772,6899893028269067485329),(1773,96217066512527),(1774,123703447494685),(1775,132503232192687),(1776,1139540462124204220),(1778,13577348635934797389872),(1779,1908916),(1780,8265100726655300206736),(1781,111225640025577860217970735),(1782,65289410570967669760229521),(1783,9298244509318174744777),(1784,1121528814205984944),(1785,3948013103325701980174),(1787,3579082729848245248025),(1788,127005674037415),(1789,1053967119455477927),(1790,123154966519841),(1791,1103511113872875695),(1792,1008925627905581208),(1793,11806425149669825175584),(1794,7600761199081552486428),(1795,1053944579198673062),(1796,8633913996644156047535),(1799,792729752087707787),(1800,9150666051479267508390),(1803,73449364831580720547094698),(1805,9003105606939359002838),(1806,1695834),(1808,1062978719843827886),(1809,932341339932188806),(1810,12618554794363924963398),(1812,62871780364736984255660168),(1813,13355924648408021327914),(1814,846779546229465235),(1815,9298276030114096889970),(1816,1058449279075877039),(1818,9335137998014611202235),(1819,8892389116999019921579),(1820,16174817343),(1821,15237492540077366697998),(1822,123702776389715),(1823,1794144),(1825,9298249016208954138736),(1831,1693419988130340967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088121,get4 s2088121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ab64b0820d1559 0x19fa152c0e70549 0x132400b4c0f8cb2 0x30de2e98d7c802f) (w 0x91a365c4770d95 0xaec38444398872 0x2e161368b849883 0x1a4a620c2bf1881)) (q (w 0x2fd46f04c778b96 0x4340054ca38cfe 0x1b8c25d86ba9957 0x11f43404cbd8dbe) (w 0x1cb40444cbf8c26 0x1fe431c4cd58e2e 0x8a432b4ce3964e 0x341e102867c8caf))) (q (q (w 0x2aa2684c6210715 0x22ec47c4aa987c6 0xa463b482909177 0x1da64a3855b1245) (w 0x308268dcb2d1151 0x18542b74c21842a 0x286e50d83209a5b 0x34aa69fc099048d)) (q (w 0x92c03e81c30466 0x350e30f86809a57 0x110265ac0991969 0x9741b94d45871a) (w 0x1e6c3fd836e84bb 0x13dc22b825d1a9b 0x2cb4392878509fa 0x2bb212ec55b12de)))) (q (q (q (w 0x354645984578926 0x2ea2545c3951515 0x35c619d8d5d8066 0x1fc26c8c8b7111e) (w 0x85c0374d9584d6 0x1a6434d84a680df 0x36d652d87249b43 0xe3c27e84491409)) (q (w 0x217c227886a940b 0x17444d34ab19562 0x1dfe3bf87c6934f 0xc6a3e3c6190bed) (w 0x23f26e0c17502d6 0x16c42da855b08a2 0x37d62ad88089bc7 0x91a705c10510e9))) (q (q (w 0x28ea706c26b03a2 0x1afc63e4e1384aa 0x386635f8b929c2b 0x384e2448e131161) (w 0x1a424cac9950ce1 0x389e2498e1f98f6 0x16c24fcc1cb13f1 0x256c4e586e1153e)) (q (w 0x1a42719c7890f1a 0x1c22348c555153a 0x32aa54ec34b057e 0xe543d04cab8222) (w 0x30c418c4e418396 0x187c13c867c9863 0x94c041875a9c8b 0x391e17681c08eb7))))) (q (q (q (q (w 0x154c036863f043d 0x1c2c18d870d0f06 0x33c42c0834d029a 0x25d454f8aea8f07) (w 0x33c63108680953f 0x300a63ac5fb18e9 0x2d12036c06d0c7e 0x39140e04b4584aa)) (q (w 0x39161ca8b249807 0x1f865a287e1095d 0x3926438855b10c5 0x2512725c4d1148d) (w 0x54244cc8990676 0x27344ce4e4d80c6 0x293c42a4e51895e 0x212c17f4e53914a))) (q (q (w 0x1e6c199871e9cab 0x1424287844506de 0x1c94126824f0f1e 0x15745ca874b153e) (w 0x168445a88a9111e 0x395e45c88a3113a 0x395c1918ba91145 0x70c11e4e579172)) (q (w 0x396e35f88b29cb3 0x356a72ec3291751 0x22c24eac1cb13aa 0x398612a8e5f8912) (w 0x22d445b84ff1a35 0xa043894d1b8b46 0x3996100827c9cc7 0x191c6078bf51a61)))) (q (q (q (w 0xb9c44f4d318cb2 0x1bec2068bba9ccf 0xa646184e698dee 0x24c0f18d7a9cd7) (w 0x5426bdc0350222 0x2262736c005000e 0x26b244cc36f133a 0x206a737c31b1846)) (q (w 0xae40e04e718ff6 0x1400381569ce7 0x39de03b817e9ceb 0x399633f8e650cf5) (w 0x15ee2bd80f502fd 0x2e52719ce3306e5 0x9e46964e7984aa 0x9e4310856e9a5b))) (q (q (w 0xdac66b831c9cf7 0x17246c24cd78646 0x2d361028b4c9cfb 0x213a73fc28b0e25) (w 0x65451e4e81889e 0x2c2c7358be0947b 0x3a1670e85a69d07 0x1adc0838c8d06d9)) (q (w 0x1d2c4ba8b3d0f1e 0xa640e081ed191b 0x223c0a6831b0502 0x13fc5748cd91166) (w 0x228444f88b7116a 0x21c5d98e85114e 0x33660808361010a 0xc745ca814d1ac1)))))) (q (q (q (q (q (w 0x8e41048e851142 0x33641b0874b13f6 0x97442a4cd9913a 0x321418c425d99a2) (w 0x1d2c3ba856b0412 0xcd43074e8586c2 0x193c55a84590cda 0x25bc41a8807109e)) (q (w 0x183c74188b08c1f 0x3a140e581c5115a 0x183e36c8361115e 0xb3c084810719a9) (w 0x82402883190502 0x1463a587750ad6 0x2cf2307c0db0c1d 0x1cb41408717020e))) (q (q (w 0x14c09b80890636 0x22cc2498af10a7e 0x440e588ad0c1e 0x1f3c12e80a300a2) (w 0x22dc44e8361133e 0x10a444f85390a9a 0x20a431a88ae8023 0x22b419c86f101b6)) (q (w 0x8d40e581c506da 0x1443c78aa11166 0x1d2c387897515d2 0x22d468d84ff033a) (w 0x22dc2d384290022 0xd8445388a1113e 0x4666c8539113a 0x14638b87390281)))) (q (q (q (w 0x1f3c584805381a6 0x156c4cf8a3d15de 0x2de418e408987c6 0x8e445982090926) (w 0x9743e789fb0c1e 0x22b42ad899f0e96 0x22741b0889f13f2 0x83c1408c8c8283)) (q (w 0x7240e288af0632 0x8e411d80db0412 0x1d2c57489fb1166 0x13fc1b089f9115a) (w 0x229c44f8141116a 0x22dc0088cd9113a 0xd8410780888023 0x4600888a08283))) (q (q (w 0x2ecc3c18d611729 0x8d644e88a906c2 0x1046a5839f07b1 0x22b45ee85fb08d6) (w 0x70c0e5870b0dc6 0x25bc74286a9104a 0x22b212ec36112ea 0x974447439f8bee)) (q (w 0x13fc71981951bfa 0x229c2d38bb3116a 0x386a12ec53906c2 0x11ae384870b0c7a) (w 0x227c11a825d1139 0x9761768c7c846b 0x1afc6d2865d0a62 0x4411a88a08c1f))))) (q (q (q (q (w 0x8d614f88b28023 0x8ea38bc29f1861 0x15ac4fd8141010e 0x8e2396c3610e96) (w 0x35bc0084739809e 0x22439c8b088023 0x7243e789fb0282 0xd84396899f0e96)) (q (w 0x169445288b707c6 0x22644f85a11152 0x16ac0a0cc3b0e15 0x21c028472d8aaa) (w 0x4dc0698cd7010a 0x6543968aef0a82 0x2ecc45a8b9506da 0x1d2c3e7878f13f6))) (q (q (w 0xf8c4508361133e 0x22942d088a9115e 0x22645780890b4a 0xb2439cc1cb1159) (w 0x16b45d28012947b 0x1aac574868d0a1e 0x1fac3cf88b30b9a 0x71445687fb01b6)) (q (w 0xdb474281c90396 0x20645d988b5172a 0x1d2c42487b30f1e 0x229426a8361133e) (w 0x22dc317889f0b4a 0x1cca009c5a11152 0x2e9429f41c58892 0x33402847338a82)))) (q (q (q (w 0x335c1408085167a 0x71439981370636 0xdb445680db1166 0x65439681c90396) (w 0x1f3c4e5878f13f6 0x267c3a58b951d0a 0x2ecc45a88a106c2 0x228444f80890026)) (q (w 0x169445285a11152 0x4644e80111ade 0x1aa45228c850d3d 0x19340e58b2f0bc6) (w 0x19fc2fd88ad0baa 0x11c42b7855b15fe 0x22c412588a50202 0x1dd4129885504aa))) (q (q (w 0xd8438789810e96 0x175468c81c08027 0xea445640899616 0x22445985d91c82) (w 0x22c41258dd50026 0x22dc129885504aa 0x4e44f88af06c2 0x1b8c044c5fb1089)) (q (w 0x209400988b509fe 0x22c4125836112de 0x16ba009c8a704aa 0x209439686e318ea) (w 0x267c4b78a9f1396 0x22d40e4c4ff019b 0x92c1b080131cc2 0xea645382551162))))))) (q (q (q (q (q (q (w 0x3262399c65b16d1 0x17ec30186811036 0x36c371871f115a 0x22cc4e588250d6e) (w 0x2ba44cf896f12ea 0x93c126824b06c2 0x13fc45b82551162 0x229c5d98603916a)) (q (w 0x37823cfc89d0752 0x1e7c607865908fa 0x228445888550752 0x4412982550496) (w 0x2c3c39243a9913a 0x1a0433e84430c9a 0x1e7e4b788350496 0x1b8a2f2c1cb0bc9))) (q (q (w 0x156c3cf481b89fe 0x19641e78de08f3f 0xea2585cd93181e 0x34ac16443a99ade) (w 0x193433f8443085e 0xc7414082090c6e 0x2a8458481370636 0x1c3c3d987cf0eea)) (q (w 0xf8c125899f0e96 0x22a42d288a5115e 0x2c262d088b7113e 0x22b2587c61f1c8d) (w 0x33a406d874d134e 0x1b7c54086b71166 0x20944c08b0f116a 0x1e7c4b7870f0bf6)))) (q (q (q (w 0xd8445b8b090c5e 0x168445482551162 0x39f445649a7913e 0x8cc0e586390866) (w 0x2a8416481c30462 0x1d2c38787b30eea 0x30c41f18281133e 0x227c4d38b0b115e)) (q (w 0x954458824b06c2 0x168445485a5114a 0x269e3ef88b28463 0xea44508d6f0461) (w 0xdb2008c89d0022 0xd84118c74b0f1e 0x2c2644e83a98646 0x2da644781951ab9))) (q (q (w 0x180c19182f51816 0x229c4508b090026 0x2412009c011113a 0x2ea2584c9030c9e) (w 0xd844478ba5832a 0x30ee191889d069a 0x2282642c39511bd 0x4e00980111876)) (q (w 0x148c5b48ae11815 0x22a445b8df50d52 0x302a5b4c3230b42 0x223c12588b11a0e) (w 0x7140ca836d1866 0x19345b488b51752 0x272c3c788350dfa 0x15344cf874b12de))))) (q (q (q (q (w 0x16841918361116e 0x384a5b4c5a5114a 0x395c447819506c2 0x2da41a6888f032a) (w 0x22742d288a50646 0x35bc00880131142 0x206c04488b08023 0x209412582550c06)) (q (w 0x2ecc45a896f18ba 0x4e45b88a706c2 0xe6a044c1951879 0x1c7c3ac879b091a) (w 0x18262fe86090e32 0x116422a8327064a 0x20942d7836d1036 0x1cb43e189cb0f1e))) (q (q (w 0x4044cf874b12de 0x2d12396c4ff1c66 0x1aa432686e11016 0x169c2c0870b0e1a) (w 0x13fc1b0872d0852 0x177462388ac8e5b 0x8345e0856b0b92 0x17ec3268659115e)) (q (w 0x1aa413c881b0e12 0x25d406688251542 0x13fc1b0896f0e1e 0x38cc6fe872d1162) (w 0x22c2396c4ff06c2 0x1cb412582550392 0x72645a88a706c2 0x1aa44e58d050e15)))) (q (q (q (w 0xca41b7876b0f1a 0x13fc0e4888f032a 0xd840098bb3116a 0x72600888a7113a) (w 0x1a4a396c1951125 0x224e145876b8926 0x31725b4c2e70391 0x289a61dc8b706c2)) (q (w 0x1adc1068aad01a2 0x180c4ba8ae9115e 0x13fc61d824d049e 0xd8445b88b50656) (w 0x229c44e8b69058a 0x1b8a068c1c90022 0x16bc22c84550c12 0x267c4e587c309fe))) (q (q (w 0x2e2a301c96f104a 0x1aa432686dd04a2 0x15642ab870b0e1a 0x201c27f86030aaa) (w 0x9461b0896f104a 0x37f406682db17c1 0x15540a0460395d6 0x387412888b10c06)) (q (w 0xc9c1b084ff0852 0x16040a04251864a 0x22d427f82510b4e 0xd84044888f05ce) (w 0xd843a5878f06da 0x95406688b08283 0x13fc1b081410496 0x229c44e82e7116a)))))) (q (q (q (q (q (w 0x33606881c90022 0x2272068c1f903d1 0x2472009c0110026 0xea20a0c93f0ab6) (w 0x227400980cd1cc2 0xa2c26288b28393 0x2ab41c585c90502 0x1934457847d1782)) (q (w 0x19f45188d930d02 0x92c12a85fb1162 0x2a846fe836d1036 0x1c3c5d4878f104a) (w 0x227c1b0874b12de 0x11c433f41e9916a 0x94603a800a83f3 0xd544da4327817e))) (q (q (w 0xd845d2888f0753 0x22740e4832303d2 0x4c0668011114e 0xa2c6a384b68027) (w 0x1a7c07389b6819b 0xa9434f41c98d3a 0xa2c45941e98d3a 0xe2c44f811d054b)) (q (w 0x19342a58bf50752 0x8345568aa9144e 0x1684454870f1542 0x28c419185a5114a) (w 0x3c0668d66823b 0xb8c644400f86c2 0x474457800f113e 0x95412988b110aa)))) (q (q (q (w 0x27ec26a81230496 0x26043a587270eea 0xdb419183610e1e 0xd843a5878f0646) (w 0x13345ee8592819b 0x476384870d17ea 0x193432c8aa9115d 0x22c442a8a31023a)) (q (w 0x22a4125825504a6 0x22d428486dc823b 0x17743dc8da50936 0x22b438e8a450b96) (w 0x2bbc2a08c1101a6 0x1724354855517ba 0x18e40e187090e1a 0x15ac04280870c9a))) (q (q (w 0x8344d48aa907c6 0x267c3e78303115e 0x25bc412874b13f6 0x1a3a1d4c70f1542) (w 0x1c34354858f18de 0x22c45a2864d0e12 0x183c459828b0912 0x169445282e7113e)) (q (w 0x1b1c5ef449b8b42 0x2f745fa847d17c2 0x1964384870d06ca 0x36c15f86d086cb) (w 0x19342fe8709115a 0x22c42278b450ce2 0xea424d88b506ca 0x33408e8089111e))))) (q (q (q (q (w 0x267c3d984d50606 0x25bc403874b13f6 0x212440c870f1542 0x22941b085a11152) (w 0x172435240cd8b4a 0x18e424586870502 0x8341f18aef155a 0x476354870f1542)) (q (w 0x227c06d82e31499 0x2c3c540800f1166 0x92c12a88b10f3e 0x1dd44fd84d50246) (w 0x1c3c4c0874b0e4e 0x25bc41a86fd0c9a 0xcac6fa811d115e 0x1684454854d116e))) (q (q (w 0x31741b085a5114a 0xd8400980cd116e 0x1c6a007c011113a 0x1a5c3844011827e) (w 0x18cc104864d0632 0x4e2e485d90c72 0x42007c00f1155 0x70c6c24011827a)) (q (w 0x3e00788a2819b 0x70208ec48f14f5 0x19dc45743658402 0x123e22888548753) (w 0x3a24dc4b71141 0x2be41be400f9382 0x182601381348c07 0x8ec0b1c1631161)))) (q (q (q (w 0xb0c34f460f93f6 0x13d42794687856a 0x1b4669288548d4b 0x95e482825710bd) (w 0x1c923cfc44f1161 0x1a5c19047b99562 0x4dc18e49a99aca 0x1b1c22649b78412)) (q (w 0xc6c50b8150955b 0x22240cd88f4961f 0x2da60cd8874968b 0x2e9643a818f111d) (w 0x2f0643e85131211 0x2142608c44f12f1 0x2f04228886f0a26 0x228a61dc5b10b66))) (q (q (w 0x6644294c3d9b46 0x3e222dc45b10e6 0x144c4a3485381b2 0x25dc61d4873911a) (w 0x243c2d08d8a988f 0x156c6c44c6f8b52 0x21d2646c5b50b62 0x21ca64cc8a70a02)) (q (w 0x245a66acc3b0ab6 0x323266bc88d0a02 0x337445a4c8d99aa 0x336616888ac99ab) (w 0x16cc5e0844f12a5 0x21d266ec5a90b62 0x349642a8d1b8332 0x351e47e808310c5)))))))) (q (q (q (q (q (q (q (w 0x352e4858b090df9 0x5f40c184cf01f1 0x2a1e54388ae899f 0x378a6b0c0211599) (w 0x323472489251b16 0x106c2c84c8d9876 0x239c106893e9acf 0x29461498a509b0b)) (q (w 0x26963ec84511349 0x17f4537c96f14dd 0x2fbc16f834e9b13 0x25bc377898285bf) (w 0x113c2fe898917b6 0x369630a88449307 0x17f44ca4de384ee 0x24e47218d4e9c27))) (q (q (w 0x193c5974d4f9282 0x21e428088d89c37 0x1eb611787ac91b3 0xc3a186c9610619) (w 0x2584188430f92c2 0xc2e4b0830a8623 0xbfa716c0df1c59 0xd9c4fc42ff86c2)) (q (w 0x38ce1b38e7893f3 0x1eba59dc9611675 0xd9c21d47af92c2 0xd7e1af8b948877) (w 0xc72513c961144d 0x25843f140eb81d6 0x4e31780128fc7 0x1a72307c0330c1d)))) (q (q (q (w 0xd844ce4e418ba6 0x1cae1b0872a933b 0x2752721c3611ca1 0x114421749d586ce) (w 0x37a61c38de89ca3 0x353e4a18d4f1265 0x216c46b80831ca1 0x39861c683d89caf)) (q (w 0x24a273ec7270619 0x141c43a4e838c9e 0x96e12d88ac9d0b 0x356a743c3951235) (w 0x202c4b64e8988a6 0x74450e480b9bca 0x11e1eb8046943b 0x245a1ebc6d11155))) (q (q (w 0x3112368c92f09fe 0x294614f85d514a2 0x277c1868b9b19a5 0x394c4554c458eee) (w 0x37bc1c54de58066 0x223c0c588549ca7 0x13fc495418b90ea 0x202a489c9431226)) (q (w 0x3a1445a480b8c9a 0x208e35788229d0b 0x26f2745c1d100c9 0x2da445149bd811a) (w 0x3a3e0cc885c9d1b 0x21e2748cd59046d 0x2b3243cc8d50336 0x15743df47618ec2))))) (q (q (q (q (w 0x18c55281c09d27 0x85403883210696 0x3a3c43d4e95853e 0xfee10c83fa9d1f) (w 0x5f274bc49f0d41 0x33e46324e998342 0x23b2632cae701c2 0xd340b24cf98926)) (q (w 0x3a764bd8d629d37 0x397274fc7851009 0xd8472a4e5d92c2 0x3a8604680569cab) (w 0x22ba63bc49318ed 0xe2a751c8a515de 0x9b47454b439686 0x3a960198b2c9d17))) (q (q (w 0x3a9e13681d10485 0x30fe4b78785187d 0x3402754c1f70601 0x23ac47442b98572) (w 0x188456a83d891d7 0x3aae0dd849c9a03 0x2142158c0e30561 0x2292428c19d0336)) (q (w 0x1534756c8af0cee 0xcac6fa4eaf9152 0x358c0a48e9c9d63 0x3ace56d85909d3b) (w 0x15ec062804107f1 0x3a8403a808d14ce 0x125c08e43f984e6 0x125e14089ea823b)))) (q (q (q (w 0x202a2bdc1e316ad 0x202e385870d0d52 0x91a4f5c95d1161 0x87c6c04a6794ee) (w 0x19745bd4b578602 0x103422f4b7b870a 0x3a5e3628e969d43 0xa8475ac4a90d4d)) (q (w 0x9fe13f80c28543 0x22821e4c3c90765 0x193452c4a399472 0x3ade131885494b3) (w 0x229a75cca671139 0x2fac3254ebb9c16 0x2d9c3e48c429d7b 0x108432147c995b6))) (q (q (w 0xcec55a4ebf882a 0x3b0e3088c4c9d83 0x1a8e26184cd0d45 0xdb267fc21519fd) (w 0xaf407d4ec58e46 0x355c44e4ec7826a 0x3b2e75188a89d93 0x65c43a4ecd8916)) (q (w 0x3b466f48d669d9f 0x21f45e0819915d5 0x22aa769c8ff10be 0xcac6ae4d259a4a) (w 0x24a276bc8a31dab 0x258462d4ed98f72 0x3b6e4ef867698b7 0x18dc33b83071569)))))) (q (q (q (q (q (w 0x25bc55087cf106a 0x193c4b0860b133e 0x23cc0cd8886860f 0x2ad41ce883e8c17) (w 0x228c19588b1089e 0x1fc028439d915e 0x20fe2288e511746 0x8b64b08e630459)) (q (w 0x174c2108adb0b31 0xe1c2c84599982e 0x26942d94ba3870a 0x2d6a4d2c4510106) (w 0x65c4324e638d86 0x3b5a428c8511106 0x3b7e2ce8edd99a2 0x8f2770c24b1851))) (q (q (w 0xa723aec1cb0eba 0x19445ea429d8aaa 0x272c09e8633038a 0x267c1168ecb0ff2) (w 0x2e242e488b5164e 0x106c2c884b315b6 0x25843428555053a 0xa7645783e31156)) (q (w 0x261e16b8091130d 0x167426a82730539 0x3b7c4558e8d001e 0xcac2ce8ed7114a) (w 0x3b8e139800e853b 0x164420d84210cfe 0xa7474685d515b6 0x167476b8edf1156)))) (q (q (q (w 0x3aca14ec8a91146 0x3ace60b85d30842 0x11142248ce70d71 0x2cb4392878f0976) (w 0x1a0235cc74b1bea 0x7bc53e4b6b96d6 0xdb42f183990452 0x2dcc36d85c90bc2)) (q (w 0x25c4221841b0b5e 0x4f435b86fd0c9a 0x281c4e587ef027e 0x21241168df50f1e) (w 0x22d43a58b27133e 0x22b419589610aaa 0x37d4354825c9dbf 0x22ac7468edf1156))) (q (q (w 0xa747598ba312c2 0x167476b88a50656 0x106c407429d9146 0xa7614e88a8901f) (w 0x7144018229135d 0x281c4e586b50dfa 0x2c9c4cf8df50f1e 0x22ac45288b50e96)) (q (w 0x2f52114c9610656 0x143c2228eaf027a 0x2cb43928a2b096a 0x22944b08b271d96) (w 0x22d445586850aaa 0x200e2e48c0c896b 0x704606c2e91a49 0x16546f1834f17de))))) (q (q (q (q (w 0x2b6c6154edf8312 0x12d476f85d51d96 0x359a25ac9610aaa 0x12d25c4cb9f1712) (w 0xa742ce84d5174e 0x227c30288be896b 0x193416f85d10dfa 0x21543a686b70346)) (q (w 0x282c734887512e2 0x110c22284510f36 0x2cb439285090a26 0x281c456862f0cce) (w 0x71442487ef164e 0x22d44b0899f1396 0x1816210897085bf 0x270469248bf8836))) (q (q (w 0x359e0c48bef1857 0x1bf413b864d1a0d 0xb7c6b38323069e 0x1a142aa8b27140e) (w 0xa745d1859512c2 0x167445584b51d66 0xa7614e8ba7114a 0x2ca216fc27b1581)) (q (w 0x2c1a1a7c00701be 0x9ec0d3868305e6 0x12d621184210836 0xa7645b829d1151) (w 0x352e474832b1a95 0x22bc183c3e3060d 0x281c6a58d679162 0x4ec1164d4b964e)))) (q (q (q (w 0x359c4524e698662 0x3b7e14e8d678aaa 0x2f6c70d86db1451 0x3b7c45446db889e) (w 0x3b9614e88b09dbf 0x2244195854b0459 0x2ef2448c5551cd2 0x228c6138ceb076e)) (q (w 0x1bf437d86b70d6a 0x281c3a5878f0aaa 0x228a1dbc961164e 0x22441db8ee78656) (w 0x333a1dbc8b51dca 0x224645288ab038a 0x22c44488c271145 0x1d2c3c786fd0df6))) (q (q (w 0x267c4e58b27140e 0x1bc45f3489192c2 0x7144b38509177a 0x23c447785fd17b6) (w 0xcac19688e911ea 0x272c40388251122 0x22d44b0899f12de 0xa742aa83b71d66)) (q (w 0x69c6f243b79dbe 0x2c5c0e048918312 0x122c448837d03fa 0x1554116853f0646) (w 0x25845938a2b0b2a 0x2d241cc871c845b 0x142440685c90f36 0x260c0e285fd0f92))))))) (q (q (q (q (q (q (w 0x4f445588ad114a 0x267c4e58555027e 0x21243f7896f100e 0xedc458822d12c2) (w 0x3b7c2ce8eb31746 0xfba116c8b5053a 0x6f448d87950722 0x193432a86b7182e)) (q (w 0x1bf437d837f0896 0x281c3d98c271866 0x1d2c593899f0f1e 0x23f431789610aaa) (w 0xdfe491891f0656 0x352a116c22d1151 0xe4614e89610aaa 0x2fc42cc8ceb1d65))) (q (q (w 0x1bea1c8c22d0722 0x2e8c31486a91dce 0xe445938a070b3a 0x8b414e89610aaa) (w 0x2f0c1c68c628723 0x298452a8d970c66 0x113c41a883d1446 0xede1f18ab50c9e)) (q (w 0xfbe37585e90d39 0xa742ce8eb31acd 0x2ac455e89e08b33 0x23fc4828b0910be) (w 0x1e564b08eca8cab 0x1f2631486c31631 0xa742cc859d1746 0x22dc454822d0722)))) (q (q (q (w 0xa761ce88aa845b 0x228a1c8ce831255 0x8a631786670452 0x22ac45689831161) (w 0x8a645a89610452 0x316a1cecbd7115d 0x16c42ccc7e50f1e 0x3a34451855509ea)) (q (w 0x113c48f480d9156 0x2f6c458483d91fa 0x3b724f0c8a51123 0x229414e801704e6) (w 0x3c4a584f50aaa 0x13242dc8ba30a6e 0xdfc476429d845a 0xa7475988bf0452))) (q (q (w 0x155429b89c1114a 0x16442028ba309ea 0x8a611684c90b72 0x19ec2ea86e50d39) (w 0xf8c57e429d973e 0x1b9645888af06ff 0x22944b088911155 0x13242c88421053a)) (q (w 0x155427a84e51296 0xa7611685b90452 0x16e411485231019 0x272c076480d845a) (w 0x355c11c875f01db 0x34941258271113a 0x25842aa84b5002e 0x27844554abd89ea))))) (q (q (q (q (w 0x8244068abd162f 0x8a4291829d0c8e 0x16444a58ab90842 0x15542dc85951746) (w 0x8b426484f512c2 0x122c5774229916e 0x152c1d4422d96ce 0x25845938a2b1152)) (q (w 0x2d0443e429d914a 0x182e30589288753 0x3ab2406cd631155 0x2af65938ab99456) (w 0x2c662aa854b12c2 0x227a5dec273048d 0x1a84451835f052a 0x1bfc0ff824b0382))) (q (q (w 0x184c55783d90d02 0x22c42458bdd0746 0x1c94221844f0f2a 0x229458c822912c2) (w 0xa562aa859d1156 0x19ea557c273197d 0x1b1c5fa836586ca 0x122c34e8bdd0dfe)) (q (w 0x110c22787951162 0x22ac14a85d50e4a 0x8a44b08555114a 0x2ab214acb190b3a) (w 0x2fc13581c106aa 0x44c0058075011a 0x1e5424584f3021e 0x20340c483a3155e)))) (q (q (q (w 0x22ac7468041001e 0x2fd25ebc59d19a2 0x43c09a4bf184e6 0x26d46994c6381e2) (w 0x122c34e86c718c6 0x1045eb85d50f2a 0x15544558e8d17ba 0x33440c483030452)) (q (w 0x22a42ce8295101a 0x1e5632c8bf4852b 0x174c2108bff0b25 0xe1464a4bd7982e) (w 0x1e7e3cf88a4992b 0xc8c1408e7d0fc9 0x110c6f08e970b66 0x196445f89710b26))) (q (q (w 0x333e2d48c950aaa 0x333c6a5c79f0e49 0x2f5c4b085550a96 0x22a4667c2290b52) (w 0x58460f84f29acf 0xd7c2898323113e 0x228c45a8aeb1476 0x1e545f9824b12c2)) (q (w 0x15544b08d4b0cb2 0x359c2c7858d0716 0x58611482951ba6 0x258444b8b8d19a5) (w 0x379612a836c983f 0xb25f8c65917e1 0x30941d280910386 0x172410c800b0bc6)))))) (q (q (q (q (q (w 0x178e0208b730c8e 0x174c6b786ff0391 0x26f41fe41c9982e 0x19c4326824b0bc6) (w 0x17f440387ef12ce 0x22c43cf896f1092 0x2fc40e488ad116a 0x3a34007804118c6)) (q (w 0x163c2c6838b1ba6 0x16744528cd1101a 0x258414a81610312 0x2f2a0b0c2290606) (w 0x726477892b180e 0x178e4288e8f11dd 0x13ca428cc4514e9 0x1c8c6aa43ef87de))) (q (q (w 0x31040e04723933a 0x2f5c314865912cf 0x167435f8ae1192a 0x22ac4b08d4a94eb) (w 0x311674688aa97e3 0x187470a82ed17e2 0x167414a8a7517ba 0x15540b086bf0dd6)) (q (w 0x2d2445641618452 0x22ac5d28cce852b 0x16742aa829d1382 0x229214ec1611152) (w 0x1f6424589df073a 0xacc4558c3b0d42 0x6240d381a30d8e 0x9c41be8b850382)))) (q (q (q (w 0xa741a9859d0aaa 0xe76181822902c2 0x328453ac6ff0d41 0x9c08d81e501be) (w 0x184c1d184f30bee 0x13ca5f8c59d001e 0x1a9c37f80df17e6 0x2fc42ea869d1a66)) (q (w 0x122c7514bf397ba 0x25842aa839d17e6 0xc0c14e81610452 0x1f6c692439d9152) (w 0x30ee66e8bf38312 0x22ac4b787d9141a 0x1f62650c35312c2 0x2ac46ab8ed31c76))) (q (q (w 0x69c4558cdd1db2 0x22740078ac90312 0xd4c55689611942 0x16742aa839d1152) (w 0xe761148161053a 0x1e54384827717b1 0x25dc61d4bd98cb2 0x27044b085551156)) (q (w 0xd4c5ee8bd90b3a 0x34bc6204c3b8452 0x254c1be8ac90496 0x337444881890b5a) (w 0x1f6440388a51156 0x30ec007896112de 0x2f745ec859d0aaa 0xa741ce822906a6))))) (q (q (q (q (w 0x152c186429d82c2 0x5846d1829c873b 0xd4c5ec8bdc853b 0x254e5708d9c8b5b) (w 0x8a40b0829d0d7e 0xa7628d89e482c3 0x22fa28dc72d11d1 0x21f2396cc9517ae)) (q (w 0x2f6647488c51bee 0x1c4a4d0c9a111e9 0xca42458989162a 0x24ac60f89270276) (w 0x258449688ef112e 0x2f6c1d488e89313 0x13d45758963168a 0x1cb46b389888753))) (q (q (w 0x8a42aa8b1917ae 0x2034264859309ea 0x262645481610b72 0x5c12583731145) (w 0x25841d4894b12c2 0x3a342d887e50f1e 0x163c4b188ab09ea 0x8a40b085b91312)) (q (w 0xa7445543a98aaa 0x349214ec22902c2 0x2bac0c4898997de 0xd4c27a89610aaa) (w 0x2c6414e81610b52 0x163c4b183a90452 0xea60b08b190452 0x15541d4896113c1)))) (q (q (q (w 0xea614e816109ea 0x15542c9872d13c1 0x132427a822912c2 0xea414e85a902c2) (w 0x163c54489e0962b 0x155414e83a9162a 0x58427a822912c2 0x113c5a2429d9152)) (q (w 0xea62d885af0a36 0x152c1ce8b9b0a7d 0x1f644ef87e50e4e 0x63442843a98752) (w 0x220c44b88ef0276 0x148c35f851d12c2 0x12241d4451b8646 0x148c35f84f50a36))) (q (q (w 0x34f44548ba70646 0x155411486bf0992 0x2f740b0829d0a3a 0x8a40b0829d0a3e) (w 0x8a62e4837e82c3 0x228c43a818d111d 0x1fe43548b64853b 0xf8c5938e1b15de)) (q (w 0x146e2ce85948753 0xdc228ec1611141 0x8a434e437186c2 0xea445242298916) (w 0x1bda28fc8af1162 0x162472945959612 0xf8c4d248518b0a 0x13245cf8536912f))))))))) (q (q (q (q (q (q (q (q (w 0x33946e049a59746 0x2c566108cb293c3 0x2c6647f8bc117b1 0x14a5a2c7251155) (w 0x14f433b804f0102 0x1f6451189df085e 0x21541f184510b66 0x22945cfc8af16cb)) (q (w 0x339418d4bc19156 0x5642aa8bc097b3 0x307e0b0851b10a2 0x45c005821506ed) (w 0xa7c0ef8d9b05ae 0x3abc284898c9877 0x263651588b51d96 0x1a82650c1e119e5))) (q (q (w 0x194189800b0952 0x704659c1d51a3a 0x277458a8349158a 0x9cc6508afb1be2) (w 0x146c28e8c1f199f 0x307c6678cd0983f 0x22a428d88510a3a 0x23cc44b885c983f)) (q (w 0x26b453c489791d2 0x2bac4c68b26999f 0x26365a284450892 0x2bbc219848b16c1) (w 0x26344524b4587c6 0x28fc455868509aa 0x155428d8c1f10a2 0x33ce08c8acc96c3)))) (q (q (q (w 0x1a44bd4d2f83c6 0x26926aac07118fe 0x132429185910836 0x21445b089a59712) (w 0x21444554b618a36 0x2e240078e8c9713 0x146c60f8b6110a2 0x2e8c45f859096c3)) (q (w 0x2d842ea8adb0b3a 0x16446ef880e9713 0x2b6c28e8d190b3a 0x307e5c48b610baa) (w 0x326c35c850b1775 0x281c1df893f110e 0x2c9c575872515de 0x23141e5887c8d73))) (q (q (w 0x133a443c8ff11d2 0x4dc1a78be10376 0x122c19186770d4e 0x1ae451d8a2b09ea) (w 0x199c3428b2715d6 0x22ac457824b0baa 0x19fc451824b110e 0x346436c8555001e)) (q (w 0x108420d84051746 0x14742ce85910846 0x175456d851b1712 0x1ae660f8a3f16c2) (w 0x346435c8c0319a1 0x14742ce85910842 0x2d842ea8adb1712 0x2c343738b028d73))))) (q (q (q (q (w 0x16742c8841b0d72 0x175456d8b890a3a 0x70235cc8a916c2 0x1a842ea82b31bc6) (w 0x164426184cd15b6 0x221e138859d101e 0x2f542e486510c65 0x203c2c884b315b6)) (q (w 0x71472b80d304f6 0x1fe43ec87b10cee 0x2c9c4b7870f1456 0x23746d183f715e2) (w 0x1a142aa84d510a2 0x146c35c8887113a 0x239c46b88e107c6 0x38e457741c582c2))) (q (q (w 0x175456d8b670916 0x235c47088e5038a 0x71635c81610aaa 0x378c328cce51861) (w 0x26dc11c493f868a 0x1c3c51589ed0a7e 0x38e444e8d57164e 0x108433f824b04f6)) (q (w 0x122c2ce85910836 0x24fc2ea8adb16ce 0x221c2aa81c5068a 0x26920e2c51b0d72) (w 0x2e7c455485190a2 0x22944d2cd25110f 0x12d417981590aaa 0x175456d859d0b22)))) (q (q (q (w 0x146c0e2816110a2 0x27841be41c58d72 0xd146f1893f04e2 0x16744078590927f) (w 0x351c4fc49b784e2 0x108433f824b04f6 0x231c2ce85910836 0x2b6c4db88bd14a2)) (q (w 0x236c49f85d51236 0x146c35c8161038a 0x218c68d8a4e917b 0x16446d184b51b3e) (w 0x2b6c2ce89b71232 0x22f417988510baa 0x155435c81c511fa 0x204441441c58a36))) (q (q (w 0x2a8441a837f0dee 0xce43e689df14aa 0x193c1f187290a7a 0x20d442b8bc2896b) (w 0x1ffc53089cb100e 0xdfa35cc44f0c9e 0x167446e86b91006 0x238c47284b50916)) (q (w 0x235c47088e711aa 0x18b225ac5db0aaa 0x13cc09680211b9a 0x2c52394c3ad03c2) (w 0x3b62401cc2112f6 0x2441048cd10ffa 0x1a6c3168dcd0632 0x784394812d0916)))))) (q (q (q (q (q (w 0x1ca62e48a131006 0x32ca408ccd11781 0x704408826b1942 0x15543948349158a) (w 0x12d44528c3b02b2 0x4b46668ca08e53 0x9ac659485183c2 0x200c1a48ac50382)) (q (w 0x12d4408872910a2 0x2d9a25ac55502b2 0x12d625a8adb17d2 0x24bc49483a91255) (w 0x1ca4746898c8e53 0x28fc0078685114a 0x13bc566472989aa 0x1ca2408c7df03b2))) (q (q (w 0x16745d184b50aaa 0x12d60b0851b038a 0x201c257836b156d 0x113c3ff8a611396) (w 0x15476d88068e53 0x1d5c12c8213156e 0x2bf431b85cf0fd6 0x113c19c83350e52)) (q (w 0x23741f183b70c9e 0x238447388d511c6 0x1ffe11785db11ae 0x24ac1bf8a6b1569) (w 0x17da428c92f1252 0xe9e1d681e1074e 0x13c410a80e90015 0x2b842fb86971b06)))) (q (q (q (w 0x5e40e081d50c32 0x32041d3880302e6 0x240c584863481d3 0x182c25741799216) (w 0x5e43fe89291272 0x277c1768aa10fb2 0x82429f81c10f9a 0x172418d8319026e)) (q (w 0x1a6c34a8ae11816 0x16742aa80e90916 0x5e60ea87c681d3 0x13942748c810382) (w 0x1a142ce87ff01d2 0x7842fc40e98aaa 0x283c0e043a7875a 0x15543ff80e91a32))) (q (q (w 0x16740e281610d0a 0x132074c51b096a 0xdfc12a844f0e52 0x235447188dd113a) (w 0x13646b88e111ce 0x21f40cd8c091c05 0x23fc4748905118a 0xdfc3fb899c8337)) (q (w 0x24bc49488ef1256 0x2334701893889e3 0x2984305ce2b11e6 0x16c43f287d90f1e) (w 0x133c104818909e2 0x17240058149063a 0x2a1c3f044f189ea 0x1b9637288b68d2b))))) (q (q (q (q (w 0x5ac0608cd1110d 0x24ba394c1590aaa 0x13d40cd43918722 0x1a5c02f83ef09e2) (w 0x2c08d82990d36 0x2774687831b063a 0x186417b43ef9aaa 0x320427980270bee)) (q (w 0x17240268d2f075a 0x13c62aa800f02c2 0x134278869b1861 0x13c62aa81610b92) (w 0x4dc18e82090c15 0x1e3c4ef8a611d5a 0x3a342d887e50fb2 0x13c427a819b1156))) (q (q (w 0x3c44e83ef1a5e 0x167407485c9009a 0x5840e2851b096a 0x3245cf419b8aaa) (w 0x1f0410185910836 0x5847468ae1099a 0xbd42aa85c910a2 0x17da1f7c8a502b2)) (q (w 0xfbc27484f183ee 0x18640ba817b0646 0x1340cd83490382 0x71428d859d0b92) (w 0x3a425a855502c2 0x1f840078878809b 0x238c46e889d0c9e 0x235c47088e711aa)))) (q (q (q (w 0x16cc50c88968337 0x182e4ee8cce87df 0x16740cd8d1918cd 0x12d4074804d0aaa) (w 0x13645481c502c2 0x238c44e83f70751 0x3a646b88e111ce 0x27740cdca710381)) (q (w 0xea61a2837d03fa 0x1d5c005804b0425 0x2d9c1d387eb0952 0x17242e7822315b6) (w 0xedc35c8afd0c6e 0x239446e83e30c9e 0x235c47088e711c6 0x8bc2ed86850aaa))) (q (q (w 0x78466385f68097 0x12c1a28803075a 0x368c074404b8b3a 0x69c4d28ed281d3) (w 0x355400783a91422 0x12c074834502b2 0x5840e2859d1746 0x84e28d804d0aaa)) (q (w 0x88e1be81fd0ca1 0x88c0b5821f0639 0x3a41a28213000a 0x15542ce8ba30096) (w 0x1340e2851b02c2 0x9a41048d688097 0x4b42e4862d0c6a 0xd1440181e1074e))))))) (q (q (q (q (q (q (w 0x368c6cf86da81d3 0x2e8c48c86b901d2 0x247c491864f0b3a 0x23f449288db123a) (w 0x146c0b085550096 0x3322025c04d038a 0x217c32a825709ea 0x23fc4858b09120a)) (q (w 0x15540d389a481d3 0x34945cf421382b2 0x84c1be82eb1996 0x5642aa88a51156) (w 0x2284109c2f3068a 0x13402588a90b3a 0x3b2a025c51b02c2 0x122c2aa804d8066))) (q (q (w 0x12c2ea8adb16ce 0x22dc509851e8447 0x286a12bc555038a 0xa7c6cd8d5502e6) (w 0x1ca466880e882e7 0x740118a790182 0x13bc3b08acd000a 0x2b9c0b9889d1b82)) (q (w 0x155412b829f0542 0x146c0e282231142 0x1644211841b02c2 0x12c2ea8adb0b3a) (w 0x584450859d0426 0x12e45482230a36 0xdbc12583231ad1 0x287a0b9c35f01d3)))) (q (q (q (w 0x1a020e2c421082a 0x2c68a808d1da2 0x9b4121824503a6 0x2ddc16542138382) (w 0x88e49388c91692 0x33442fe8bbf1bb1 0x229422784af115a 0x201c4cf89cb0446)) (q (w 0x21243f789d712de 0x88e45888b51426 0x88c50483451ad1 0xa0414c82a30426) (w 0x13243ef86a10b92 0x164426184cd15b6 0x85c2ce8eb3038a 0x1474025851b0aaa))) (q (q (w 0x21244eb8a3c8427 0x21dc6708b408447 0x230a12bc2231192 0x275c12b88f10ede) (w 0x1a8414082579092 0x22fc2c884c3099a 0x155445c889d001e 0x16747598ba30426)) (q (w 0x18f44b843a98096 0x5ac0d3831d1da2 0x2b6c35082991592 0x3c2c884c3099a) (w 0x146c1d48345117e 0x3acc5d182130a3a 0xa421d4c04b0b3a 0x150400680d507ca))))) (q (q (q (q (w 0xc6c09b89dd0a7e 0xa043428323066a 0x954746892a81ab 0x228c06a836d06de) (w 0x95c5158785116e 0x3c593896f1632 0x5842aa88b9113a 0x3acc109851d0a36)) (q (w 0x3561d4804b0b3a 0x22aa148cd570471 0x2b240c483f799ba 0x147e4cf89cb096b) (w 0x2b2409b82bf1641 0xd142aa8dc10636 0x194414c84b48ca3 0x2c9c4cf8a2b1396))) (q (q (w 0x3c50883450aaa 0x147428d83a901aa 0x1f7a06ac59d0426 0xfda1d4c4c3099a) (w 0x33446ab860f0fca 0x2b340e180230fa2 0x227445f84ef0ec2 0x146c2aa800f1b82)) (q (w 0x1644211841b1746 0x3acc1d489b10fbe 0x3546d1829f0096 0x35628e82130b3a) (w 0x203c323824b0e7d 0x2c5a109c4150842 0x320463e43f79422 0x146e26184cd096b)))) (q (q (q (w 0x183e0e285911896 0x92c0e583cb1109 0xbda109c80f0426 0x130c2668c8115c2) (w 0x27ec109889e8ca3 0x19442c888a30e96 0x3992109c0331156 0x13942108c811806)) (q (w 0x22741098c4b1296 0x3acc450860f001e 0x58402580d50b3a 0x16446258d268427) (w 0x2da4721460f9746 0x229445188b11156 0x183c0e2800f113a 0x5842aa88a10426))) (q (q (w 0x16740258eb301aa 0x203c13b8d9c8427 0x195428d85908cab 0x5c6408af88a37) (w 0x146e28d894b09ca 0x7141fb84f50f91 0x84c28e851b0c1e 0x3acc5d180d50aaa)) (q (w 0x352025c04b0b3a 0x12e454804b015e 0x356407824b06bd 0x8cc00a804f0ea9) (w 0x2d147158677066e 0x3f4067836f1706 0x1dd43d88aa11456 0x2c9c1af8b3d0f1e)))))) (q (q (q (q (q (w 0x22bc577874b0e1e 0x3a5c26485c90502 0x155406a859315b6 0x20340b088a3111e) (w 0x56452859d0096 0xaac2288be110c5 0x256c4e58cbd0b66 0x1e5c3c4878d103e)) (q (w 0x17ec287850906e6 0x203c33d8b970496 0x1554202841b0842 0x35603289ac819f) (w 0x218c00783ad17c2 0x3f42288d8b09e6 0xb2c2d985b10386 0x1e3423089cb1706))) (q (q (w 0xa6414089190f0a 0x256c3068cbc8427 0x16cc4b587dd0a1e 0x1fd441084430d76) (w 0x7b430a871f0d02 0x92c19b83330382 0xa64109837306de 0x12cc2618e970992)) (q (w 0x23b448c80cf0b26 0x229400a88951246 0x1a142aa8667101a 0x167428e804b0dda) (w 0x82471540158bb6 0x2a842e48173019f 0x1d2c387869d0f1e 0x22aa0b9caef0916)))) (q (q (q (w 0x54109c80d1a96 0x5644f859d0aaa 0x164c20d8c951685 0x12c00a85d517fe) (w 0x15542ce82130b3a 0x16745eb40159426 0x64442a42138096 0x72c3984191911e)) (q (w 0x249c4a687890467 0x26f2199ce43133a 0x287c6f483fd04e6 0x2fa19bc65912e2) (w 0x81c1fe806100ce 0x3c6c98647036e 0xcdc5f081c10626 0x164c6f4834b1d2e))) (q (q (w 0x196439689711bc2 0xdca19bc04b192a 0x1f9c27940e981d2 0xb2c0e180fd1332) (w 0x3a43c284611706 0x3a5c2648281042e 0x12c0e285930986 0x390c49643f7992a)) (q (w 0x2274199c8b10666 0xcdc44f855507ee 0x54109851d114a 0x228c2ce880d0b3a) (w 0x38cc49540159426 0xfde4bb8cdc866f 0x184c30d8aad0381 0x200c0f083a7025a))))) (q (q (q (q (w 0x2694431412d869a 0x2e541258253197e 0xcdc72188b08a1f 0x298400943378a1e) (w 0x233c2d888010fb2 0x21dc72183e30a26 0x231c46888c9119a 0x22740078b19066e)) (q (w 0xcde1a68159025a 0x3714287cecd09e5 0x15540e0826d14a6 0x146e1d285d50e76) (w 0x5cc4b786a91315 0x24a4496892b129a 0x44c28741739232 0x5cc1d283f70a42))) (q (q (w 0xcdc45288030a36 0x162c1a68bdd02c2 0x155428e80150096 0x13cc089887682e7) (w 0x2bac24584f50a26 0x234446488cd15de 0xe944528173118e 0x162c1a68bdd1006)) (q (w 0x1554025851d002a 0x2bbc24b825682e7 0x2c642ea88af1152 0xcdc0b9889d001e) (w 0x2f742c581610aaa 0x58602580150a3a 0x175439d8d950381 0xd34401812d0122)))) (q (q (q (w 0x95e5b488aa82e7 0x5846688173001e 0x5428e8bdd0b16 0x3b43c641618096) (w 0x33441ec84f506e6 0x9ac10081ff090e 0x196412582990382 0x287c6b48319074a)) (q (w 0x3b61a682171006 0x257c39d861b0381 0xa420b9c3a30ba6 0x7043c2827912ca) (w 0x92c363820906e6 0x19643ca87090c8e 0x232472188ce866f 0x95c45283370666))) (q (q (w 0x3b444e800f02e6 0x15540b08c2307fa 0xd345ee858b0b1e 0x228c02580150a3a) (w 0x20e41ff40159426 0x27bc45740ed868e 0x278a0b9c42d02c3 0x22940b98a230fb2)) (q (w 0x2fdc2fb8443071a 0xa640e0861503ee 0xdec40785931d2e 0x5ce2aa8189036a) (w 0x2b2412bc2711cd5 0x16741a3817306fa 0x5cc556851e82e7 0x147400a83470aaa)))))))) (q (q (q (q (q (q (w 0x22aa0b9c59d0096 0x106c0c48b4307ee 0x2ffc39d85931592 0xd1c2aa81730baa) (w 0x3254025851d002a 0x5ce00a89c10b3a 0x2f74401812d0a35 0x147400a834702e6)) (q (w 0x9dc529412d8096 0xa6434d8bf10382 0x2b22199c8011b82 0x3b3434e43379cd6) (w 0x175457c8bf50dfe 0xcdc6e083330532 0x5cc5ee8555025a 0x12c28e8015068e))) (q (q (w 0x69c62388aa825b 0x4b45568ac90312 0xd1c0b9859d0aaa 0x2704025851d002a) (w 0x37844b8412d802a 0x385c1ff41738cb2 0x2ca2199c347042e 0x14dc73684a91c5a)) (q (w 0xd1c74b831b01da 0x108424080c281db 0x54402e864700c6 0x32541a38c1317d6) (w 0x1a5c31e840e866f 0x2ffc75f859286f7 0x332c10183368903 0x2b241bd81b50382)))) (q (q (q (w 0xd1c07682990546 0x3c2ce8481192a 0x325410981730666 0x12c28e8015068e) (w 0x3102076c12d0b3a 0x2b24109c73b0c7a 0xcde1a383ff1b82 0x13bc1ec81fb0059)) (q (w 0x2dcc37f869d09ca 0x304c243809d06f6 0xe9401e816b034e 0xa644d681c11592) (w 0x2f742c7859d066e 0xccc1a38c230b5a 0x147400a812d01da 0x4b4199800f0096))) (q (q (w 0x5428e804b0b3a 0x132432840158066 0x2b641f788ec81db 0x4b63d6845b1562) (w 0xcce0e0861f191d 0x80c064812d1155 0x1afc57084f50f82 0x17540bc81b7113a)) (q (w 0x2b8427284e90d3a 0x106c21181c10666 0x164c19187050696 0x1afc2aa80ed1a7a) (w 0x148c12e40ed8b3a 0x5435f851d01da 0x26fa076ca130096 0x7041898ae109ca))))) (q (q (q (q (w 0x1c141a584150c8e 0x167435f8d3d0b26 0x130c26484b4825b 0x1afc28e80ed025a) (w 0x254a076c04b002a 0x3b420784211896 0x12c00a86bf0a3a 0x1bac30e866081db)) (q (w 0x22c2096c6bf1896 0x1eb445181c90e46 0x5ac0b88b0719a2 0x22e43e0889d063e) (w 0x7041bb829905da 0x193409686490c7a 0x162c6dd85fb15be 0x163c62586eb0c3a))) (q (q (w 0x36741a68bdd0d7e 0x162c6438bdd15be 0x1afc076858f0b1a 0x56025851d002a) (w 0x2b1463f883300e1 0x1c2076c2a1161a 0x2b32034cc7f00d2 0x4b60ef8e9515c6)) (q (w 0x285c0e087031021 0x45c0a84171853e 0x2a740b88ccf173a 0x10846978d6f025a) (w 0x45e1d4859d0b26 0x12c08b85d501d9 0x87a076c0150a3a 0x355403880691b36)))) (q (q (q (w 0x147414f80ed069a 0x19c2034c0150096 0x75c3b040ed8856 0x86c0e08ae3159a) (w 0x10540e28647153a 0xea45eb85930842 0x45e2ce804b002a 0x35bc0eb82130601)) (q (w 0x35540388119159a 0x1a428e8117069a 0x546d180150096 0x1a9200ac015015e) (w 0x12e59e897501fa 0x702034c0b105ad 0x1f0c27040b19b02 0x46675d889e822f))) (q (q (w 0x322a096ce630381 0x2b820b8c6bf138a 0x33043e241b78d82 0x84e4ea889e8393) (w 0x91a18fc02303d5 0xcce0f580650136 0xcde221807d1ab5 0xdde1218b390489)) (q (w 0xdee1f187a91221 0x1e6a1f7c2171d79 0xbda1ffc50b0a22 0xa41d842f7857e) (w 0x11142ac85b2881f 0xd3e2d2834e8847 0x210a1f6c3ed06e5 0x252c064442b89fe)))))) (q (q (q (q (q (w 0xf6c621445b826a 0x125e0048e0e8903 0x1dc0bf81310191 0x6bc3da85c68263) (w 0x3ae0758646835f 0x15d225ac1df0bf1 0x30841f7450f8d56 0xfbe2cf859b1b62)) (q (w 0x138a288c9dd1cdd 0x275c4f882cf019a 0x315430a8b42819b 0xb3e1c2838908e6) (w 0x2b8228dcd0918e1 0x22d228eccb90b7e 0x10541fe451f8912 0x164e15d8c7c8a47))) (q (q (w 0x16b618d8a2b16f1 0x2272307cd8114c5 0x41446143bd877a 0x894187461390f6) (w 0x94c43742258456 0x18766d681c08457 0x28bc5a78c6d0bb1 0x27e446046518c3e)) (q (w 0x14fa32ac7af11be 0x124c27146718926 0x1a962498c608d37 0x395235cc6591bc1) (w 0x104c5b94197832e 0x2e5445144138c86 0x2d541e285ee8e47 0x160c37f8b928e53)))) (q (q (q (w 0x16742cd859f182e 0x13d4405472d8ba6 0x514525473f8b8e 0x70c6ab823a8eab) (w 0x1d86131866e8eaf 0x37e23b7c5651cd1 0x34341f7815f0d0e 0x85c2cd859f0ba6)) (q (w 0x38444f98d3882bf 0x70c2e485f087df 0x1e5e3e184e28f1b 0x3b2a3d4c033164d) (w 0x2c9c24988170d22 0xa0401988a71166 0xdee1bd842e8d23 0xb0e16182b50d41))) (q (q (w 0xd0603782990681 0x85c1388db71ad1 0x24401a80c68f5f 0x1f2655f870e8f8f) (w 0x1f362dc8e770f69 0x16c23f0c5891ced 0x8409a47e78ab6 0x1fd630a86808fd7)) (q (w 0x11de03b84770191 0x1baa3fbc0250761 0x25bc59842f785ee 0x153c25647fd8c9e) (w 0xc6c35384c501ca 0x2cf23ffc2990d0e 0xc7c12148018232 0x85c074431f848a))))) (q (q (w 0x204622785b49017 0x35aa410c5fd1451 0x10dc34048339882 0xf143fb47678ece) (w 0x7543fa82470be6 0x196441848398c2a 0x20c66208d8114e2 0xa645ec8d870d41)) (w 0x421c11f037e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12214837311),(1,98966315344009),(7,15033811097),(8,1824007880823758854),(9,109417121750045719400374346),(10,1094496220117393614),(11,1085489020795486384),(24,134154512908402),(25,63),(35,8892123369431062618246),(37,532377692803698938758025371698),(38,1053962173397303378),(40,2139948428184489377798),(41,3062420740409147867142),(43,1085463728873414798),(50,96768768655499),(52,7932924208295196278922),(53,6899893027718909018257),(54,130305953980587),(55,8670811983992216232071),(56,1094478076094898346),(57,846779546565165170),(68,3578961118364252373021),(69,279803768429039432424491483185),(71,113809252556943),(78,113261375783055),(79,117659959230615),(86,16711606440),(87,2039991),(88,12550750376),(90,5313207290912582672409),(102,8539466439743022005193428015923222),(103,13356212883732445225039),(104,126455515504777),(106,73449143430113391803678854),(109,16309379303),(116,96720965439677298989580320),(117,71335294322376649089564828),(118,111225344837124339421208624),(119,103367622207080622914215958),(128,737358),(133,1085495067438227601),(139,1932092624492609558),(140,117659959230487),(142,34759827421229969580310534),(143,1099011912359174291),(146,76473708765688922161774772),(148,76473708779200820958544060),(149,8154424767462272884882),(150,9187573055923462799528),(152,36558171682014199202284711022618157201),(156,111834567592453638510764082),(160,9298212975316300472413),(161,7674777890850203615367),(167,12765664862997775466522),(169,119859250954395),(170,123709286916303),(175,8966176092743968186543),(176,128657490829387),(177,131951059410991),(178,6936818045460759527558),(179,4612231017210392854588),(182,121508115734677),(184,76473745663681218024767700),(185,76473708761182573486997692),(188,1121523314097250473),(197,85772108693537),(200,85771571175457),(203,35737282224145),(205,12550733978),(213,1032515441575152628765896966170),(215,8302025739450220486801),(219,1121529912375287977),(222,222104838832168),(226,1058467422225785007),(228,1544768760739840022),(231,10847144907794660253719),(237,8892398125847945208020),(243,126456052433063),(244,9003105606937009897652),(252,1085497266461343889),(265,450641307349827296994112430094),(273,1035862002847072303),(274,1414190210337841178),(276,7342836464707931695615793362001999),(277,9150233644881339097135),(278,41875712506513726834139524463116017726),(280,35738289143856),(281,1042418959786412277015595376687),(282,102816619585650),(292,797233352721899662),(296,707145415577936006),(299,601711705507272119599546933425),(300,1842034374364004401),(301,126457662332999),(302,136905573990553),(304,56831271426894235342291427456484769871),(306,1067421837338067004),(319,4868293345967603185066011176042632),(327,36573585126059736195104793),(328,91281500088015305449005098),(330,13208904651218371756102),(334,105563586494497),(336,1094498968694874259),(338,133044866834483),(339,8929070911221920907410),(342,921139219441970303187357958226),(344,133605830647955),(348,139102986346675),(353,133604757184693),(359,76473708761182573151494313),(360,16309346410),(362,15503081578),(364,62476251402708055010567876863376916520),(367,1085473625216385169),(368,13023802172143867002909),(379,75264192533143952200892568),(381,136352328237208),(383,1441187618040840209),(387,37783101309053563839307835),(388,7505387856700126030729720984199195),(389,1414163272303001642),(390,1414163272303001626),(391,1414163272302936090),(392,1414162721943142426),(399,8486322025807343861928),(403,435803256654173686345998860422),(409,569514684466392652439331405958),(411,12323366372182095224911),(416,581900431904289392926215250055),(423,69521204589670402100715667),(430,5050916748228279694518374927654944),(431,35737819283488),(433,105565600006207),(434,1085497266528485553),(440,11806425149670160719904),(442,36573843357957120254591001),(443,8597218666330316988586),(444,1139513522210095258),(445,827014676889547573699134742542),(447,109412398870107956041179215),(449,220457719136328),(456,9298240005718076661856),(461,846849518089030855946956030024),(462,11585257889863274291250),(463,127556637737062),(464,355825057190625294),(467,1040455773166362759),(468,1094496219781619895),(471,4665484109443757495728421985124487),(475,4685546137609459657245335354990652),(478,52592258131882136448753690),(481,53198639723788536736989320),(484,1049465170840576134),(485,436884901674221593),(491,123155772473377),(501,8486484121854260568154),(502,5131915129334377353029298963218464),(503,614090803558139187331616596134),(506,4464634531228745654297),(507,614090802635468652944632037408),(508,4888602985113667842125120987603083),(509,1058470171944280203),(511,1837521980254421017),(516,1504253408134668358),(519,963883583378350231),(521,8707921672962785812686),(523,129207784546474),(529,12986944727088460570656),(533,4464548965584940433470),(538,96768767647783),(540,941366133386502310),(541,3837386676579804241942),(550,1139544862251368636),(555,4243165518152533000218),(557,4482848325663525781442146834940040),(559,29017319088589939268976656),(560,3383607),(561,132505379938511),(562,116562259992721),(563,279805883901564223847603159054),(565,626471413319574997075018350763),(566,8892272009660383592600),(571,72845344589573134576918664),(572,132506252378321),(576,9298240006267967610955),(579,1080987069898670224),(580,16980582641),(583,79171347423311),(587,96768768565387),(589,1396218146784206886),(590,66498447197151379519078544),(595,9187577560622870315190),(599,12987016787981905813536),(602,1040455772025577647),(603,1396179110363324454),(607,8633913992795529732231),(610,133605831123122),(611,132506789404852),(613,133605831155925),(615,465519862336850895076083253388),(627,119861331779735),(632,127558852591785),(647,13872514559911175839769),(648,8966176069101917806726),(653,76473450479738445022986409),(654,1121530463808921769),(655,16980516984),(657,995415378242396298),(664,136903761952921),(677,85768014356507),(678,138553095626845),(680,12987052816778924785689),(693,279249568330498086),(694,29017651170518961222123548),(695,1085495067438088337),(697,123709890977992),(698,1693419988130127897),(700,1139544312226996437),(701,1040455772629557383),(702,139103053766856),(703,121510733349021),(713,136905573990589),(714,940906974040069923420387377230),(715,12987016787981636993041),(716,1589839392301080608),(726,126037453512867799282442322),(731,102816552321087),(753,1008911879848984609),(754,108202698242195238399959087),(758,134156727894197),(769,1085473625686311072),(770,74962293182699961126068424),(772,65288156192370657376403591),(773,73450877460084016800678022),(775,1089974476467519658),(777,7084369463005371957271),(782,98967859093646),(788,9187577558973267247304),(792,7708172341677700124820318760296474),(804,9335174031210683580598),(808,9335174030110903435433),(810,747786514375157185341655736334),(811,33853944816841031007215656),(820,36574175444400737622671392),(824,12765664863547799822362),(827,12765628834750780792858),(835,133605830926517),(840,5132048863433090933067232409182299),(842,39881586266913896232825322364620628000),(845,12618090910408099020822),(849,1094498969097773234),(850,4280162592939940962366),(860,9335137998013873062076),(862,12618009843415447429145),(869,132505379938449),(870,139104932823221),(872,9298167937122211668057),(874,9298280542513307254996),(877,309521583996834510408291835966),(882,109417084915129649931706447),(890,8389369885),(903,3473470),(904,213856219643910),(905,32989308665882),(906,216055242899462),(907,8966171565502290649262),(908,213308745809960),(909,222652312666118),(910,224851335921670),(911,224853617901608),(912,1896113853574864934),(913,105557277409312),(914,436899746759032864),(915,3547451),(916,8560329705974331482318),(917,36574175493948579860832288),(918,9335147005214604402909),(919,3481873),(920,1042418959786412277015595376678),(921,1085496716571312273),(922,3514649),(923,1396214295138066470),(924,126447528566823),(925,1139544311555645621),(926,134155586912370),(927,42041399453615274471311982268812943408),(928,138554573168781),(929,3318049),(930,3350817),(931,102816485367922),(932,1085497267669303441),(933,3539006),(934,3187043),(935,846779546028261515),(936,3186983),(938,601707171445247329423250923675),(939,91281500191643177794797615),(940,3187015),(941,23878683284360327426474001),(942,3800308532600788828174),(944,13577312604387119996945),(945,33851841631294956146851856),(947,9150670541882943471783),(948,9298276025712023183453),(949,13651108582384393183282),(950,284754017687187866719820660758),(951,1094443435035156509),(954,3547447),(955,3383611),(956,3416379),(958,111829918476942290041921591),(959,940907276197679328177546821692),(960,1581176),(961,9335169514413695025309),(963,1139544862318485692),(966,127558851780647),(967,3547457),(968,218258695880776),(969,195168951697480),(970,1139543212648112304),(971,1932092074401251350),(972,1090000867430719627),(973,224306009833544),(974,1824024375511933004),(975,131955220553809),(976,4243233078742872473638),(977,76473745650166570851860680),(978,1950092727203282982),(979,100949254004974105169363023),(980,416),(981,3088719),(982,1080969473349263407),(983,1085496715766096047),(984,3481935),(985,3514703),(986,123709622419609),(987,186372858675272),(988,72543149884007797647458336),(989,3383639),(991,284755528881373903497283764246),(992,131954281685166),(993,3514711),(995,62870636662092568835793031),(996,486447588594663466),(998,557138607807800470738551603345),(999,3514715),(1000,594274090083935931278956806284),(1002,1085496717980950733),(1003,623996742093032377856328007761),(1005,869298093920878737),(1007,1099011913835569335),(1008,68009641239055374371422353),(1009,940939013525403965817992208413),(1011,12987070831177367224352),(1013,65287897906425678936473735),(1014,3383655),(1015,3449191),(1016,792729753027199111),(1018,1085494517749383337),(1019,963883583378350223),(1020,3416427),(1021,1842040971433844776),(1022,4612208498113751007292),(1023,1094498968627798197),(1024,7896026202246914433074),(1025,8965964399368870273158),(1026,11806208975238712262685),(1028,563013731270246460),(1029,96722736381154319414050848),(1030,123158188490785),(1031,132505983885488),(1032,12987016787981637378080),(1033,69521278372144197561409710),(1034,98967926202513),(1035,3416435),(1036,3449203),(1037,1693419987324903511),(1040,37783396483988588098879550),(1041,299616854830509825973505589292),(1043,12987052816778052313120),(1044,37783396502000237560561704),(1045,7084252354570109820987),(1046,1040455772629491847),(1047,15053088161831360036940),(1048,1139543209426722990),(1049,1139547061408858300),(1051,563009333223735356),(1052,596756922740528242234702028969),(1053,846779546430816403),(1054,8855419053355559501905),(1055,55497358152393660452468120672593395729),(1056,74962256293718159898493070),(1057,73753441109525380510212277),(1058,1135039612953886896),(1059,3121214),(1060,3440702),(1061,2629694),(1062,2809918),(1063,4612194984014522073136),(1065,954862089062776981),(1078,8929151952371149840465),(1081,9298275989428407902297),(1096,8854874055127880818750),(1097,111829881506892948957519927),(1100,792357796324418850234189602848),(1116,105565331505215),(1117,623987673340987277690309951520),(1119,9150670554528803823816),(1132,7896044216647773003834),(1141,8486466157489234174016),(1159,1117015867252736089),(1161,9150666047630171045977),(1162,9298212923638247186507),(1176,109414243783225349371682914),(1178,8929260079443331440723),(1188,100949475365906288218857546),(1189,14832836817),(1190,9150621011627119288416),(1191,9150621011629736509529),(1192,37783211921949166332543005),(1194,139104597278901),(1195,83571004678233),(1196,136349643186265),(1197,3449209),(1198,36574175471422335386771488),(1199,1094503917638443206),(1200,516155),(1201,119311441690777),(1203,16980476072),(1204,36574175471427284195606553),(1205,4464634536726706651168),(1206,13872496542763753201752),(1207,3383358),(1208,9150670557827942711496),(1209,1080981022584717456),(1210,66528238829630),(1212,436897547735777312),(1214,131951059804241),(1215,3099395317540793450536),(1216,3481959),(1217,309521583996816496009513918526),(1218,100617260703894),(1219,601694173906050288695307788426),(1220,72846045642424522569351201),(1223,1117024664621293736),(1224,9150666051479267770566),(1225,931042135330241528719900909616),(1226,508963937866727472),(1227,1053962173196869770),(1228,1058448728514674830),(1229,76473524293741835720483018),(1230,1441214007527989280),(1231,3506238),(1232,8855301932278463569979),(1233,129204092354606),(1235,1098993770350174322),(1236,623995835472481667524687380634),(1237,4464548962835691454496),(1238,1094477525801844870),(1239,1441220604597854256),(1240,138555110105300),(1241,72846340956976084891861126),(1242,12282396825),(1244,1139543212648366288),(1245,132505110650929),(1246,1058442681200550027),(1247,1139547611231568050),(1248,1581209),(1249,842269899086766219),(1251,11806208973588706598929),(1252,103914385932352),(1253,3514721),(1254,2892097),(1255,309514329630138468605683433504),(1256,2744382),(1257,360331405597065230),(1258,255041945181199821217651351566),(1259,3449143),(1260,8929066404873044705419),(1261,12483739711),(1262,102814874558598),(1263,3383643),(1266,139103322218696),(1267,1040432131049119914),(1268,1474727),(1269,72540013752862732687106080),(1270,3481903),(1272,3449175),(1273,8523413693231168536719),(1274,824255500577259655),(1275,981899631557959818),(1276,463901001410535438),(1277,3547439),(1278,64685131804301781553561614),(1279,1040432131183337622),(1280,136345952133207),(1281,136354474958935),(1282,3579060206902842753046),(1283,3416445),(1284,106114953126063),(1285,213310893555784),(1286,12953485465),(1287,1121523315976298665),(1288,12215238719),(1290,1139516821147631770),(1291,103366643826827),(1294,8670811988390934077609),(1295,1062978718233223343),(1296,1094504467595583658),(1298,9187573052624927580329),(1299,32989308600346),(1300,4612194984016132833342),(1301,3416411),(1302,1562797455048327190),(1303,1139547611231748312),(1304,1139543210634641553),(1305,1085494517078286505),(1306,1044962120432017583),(1307,1040432130981970062),(1308,1135009371148263485),(1309,292768064666468384),(1311,12886327359),(1312,13208413754460270542886),(1313,128650578813027),(1314,133056611278947),(1315,116560246309013),(1316,13577312602188029632529),(1317,8966135553199758000274),(1318,9150670557827942449320),(1321,132505715417264),(1322,3481969),(1323,15680277460337350541360),(1324,586817733727446183434565058592),(1325,1135030266030686301),(1326,8892371093803075444872),(1327,138554573168849),(1328,3383659),(1329,8929070911221921120426),(1330,1135039612953428137),(1331,98967791911054),(1332,76171477306278366437310632),(1334,129756332163184),(1335,66527433523262),(1336,12550840474),(1337,76171219011303095710113958),(1338,9335147006313444819122),(1339,1474737),(1341,3099395317538511470598),(1342,1918659564040838266886),(1343,1693419988130209817),(1344,138555109056627),(1345,13651153631026661179442),(1346,8633913992245169733770),(1347,131957099831405),(1348,1139543212648243404),(1349,108202661326189092844003375),(1350,9335169527061367455956),(1351,129207784136843),(1352,129207784038539),(1353,13872496541113814540313),(1354,1035927981732978822),(1355,96723400612527874823929888),(1356,1139544862318485724),(1357,1117027414004408500),(1359,76471494611385897223438368),(1360,3481963),(1361,139104060407989),(1362,96218677321870),(1363,1139544860908855477),(1364,109411771653779054783848495),(1365,139102986403949),(1366,9335147007963584495797),(1367,1085494517279613073),(1368,1080977169931051089),(1369,1139544860908855483),(1370,14020088508102268911676),(1372,15385638513042443165722),(1373,136904298930380),(1374,8634004018602950770714),(1376,106115020226720),(1377,17833685210871661313736710),(1379,66801195268999683409158331),(1380,74960522106096258303393944),(1381,70730683680984159992750246),(1382,1094477526070509718),(1383,1094477526070542490),(1384,139104060383445),(1385,1085495067035623600),(1386,954875282531164297),(1387,977398780709625990),(1389,133605831188693),(1390,1139544860908757149),(1391,1121530462063894697),(1392,136905573990569),(1393,118209782145162),(1394,1135043461982658740),(1395,1094498968359362743),(1396,563016481593032766),(1397,436899747295903776),(1398,414381199000584218),(1399,3948017612972844769342),(1401,27506161805062804009533446),(1402,127007620407462),(1403,11806479192865823260701),(1404,132504104632497),(1405,138554371817693),(1407,1121528813870252208),(1408,7626978365443625745080110658600992),(1410,134702725243050),(1413,1139543212648005808),(1414,1099011914909311159),(1415,8043627195683594010770),(1416,13577312604388663763017),(1417,9335137998015349260457),(1421,8966176068551893532811),(1422,37782916796576828725092377),(1423,1085494518957400233),(1425,12987052816778924392473),(1426,396364600662540310),(1427,3407934),(1429,4612122915973915475997),(1430,4612122917624927993888),(1431,563013732344234046),(1433,9187577559523492823249),(1434,1589839395724034140),(1435,29319661219450040407744537),(1437,32438948806682),(1438,34088551858198),(1439,1657439569421631592),(1443,16711606452),(1444,13208413754460270772294),(1445,129207784259659),(1446,15503999145),(1447,136904701657257),(1448,1139547611231649980),(1449,73450914556265487358607560),(1450,8560329705974331457736),(1451,614088988730388065260259180682),(1452,1466536),(1453,1121530463808970968),(1454,1139547611231781084),(1455,1085491219280551951),(1457,4462655053787590042416666524139660),(1458,2920931931414093348862553334480924),(1459,9298276039463033012434),(1460,83569393803297),(1461,1121528812326518960),(1462,130302598029450),(1463,1612416766616289350),(1464,73752592536779443454320793),(1465,8707921672962785788108),(1466,1139544312227045589),(1469,1139544861915750605),(1470,9298244509318174605513),(1471,851278747542053002),(1472,1121528814205984976),(1473,1396151622304153638),(1474,1139543209359564969),(1475,9150666051479267770439),(1477,299615645535660739432410349608),(1478,2842686),(1479,73753441096000287909757084),(1480,299615645535516606649866469382),(1481,9003105606939157643476),(1482,35738289045536),(1483,596758433233301074223645048864),(1484,133602609111123),(1485,134156726722611),(1488,1139540462862344379),(1490,85772108308513),(1491,2040001),(1492,35738289143840),(1493,2007217),(1494,129207783759947),(1495,1139544860908806301),(1496,409872651034017818),(1497,2039961),(1498,792729753094414482),(1499,225331384385924658206408327174),(1500,76473450479738995181469900),(1502,1085463728604979342),(1506,9335151511563212128460),(1507,3579078221850369851421),(1508,75264524642109967228846280),(1509,34155991687204314250870816),(1510,1139543212648267957),(1511,544757697290793403921059741836),(1512,8707921672962987213006),(1513,29319808829428677921341469),(1516,1094478076094775450),(1517,4169401060405654708286),(1518,139103053611165),(1519,626470808782878213465190285513),(1520,132503232192657),(1521,9335169527061367455961),(1522,11806353092076257116185),(1523,1693419988130340905),(1526,14020088509750865256508),(1527,1085473625686147217),(1529,8265010643115799937057),(1532,76171477315286115515269330),(1533,103375480398456633684475911),(1534,16644243545),(1535,1139544311555875029),(1536,1139544311555596466),(1538,846853145309220565352855535686),(1539,8265069165717538734161),(1541,103916399558813),(1542,1008912431550955553),(1543,1139543212648169648),(1544,4169401058206027333664),(1546,128655344132265),(1548,1089975025887764626),(1549,8929066404872709161106),(1550,1139543212648243401),(1552,846779546028187787),(1553,1058449279075721355),(1554,118207768879242),(1555,11806479219254303875113),(1556,562985691509030944),(1557,123158255501345),(1558,1761358),(1559,12618036865563303231567),(1560,1053945679448522926),(1561,63144820480378256494233441151901745212),(1562,132505715417257),(1563,73450914551752541345202310),(1564,13577366650333038239821),(1566,1499200),(1567,76472675203001665288912928),(1568,16980476085),(1569,9298240006267967611082),(1570,123158188458017),(1572,8929061901822569136274),(1573,136903762043084),(1574,8560329705974532849870),(1575,9298280542513307295960),(1576,76171514204273961841959128),(1577,9298280542513911234761),(1578,8892389116998885998797),(1579,16711581849),(1580,1139541013624946888),(1581,1441220604597854240),(1582,562985691710447664),(1583,1139547609687875765),(1584,522480785270915134),(1585,65289927079803932852248712),(1586,73450582312183786793984147),(1588,136904701190243),(1589,136905372827817),(1591,1116976276981891161),(1593,102816619585704),(1594,132502963167313),(1595,111829881547431942942285874),(1596,34760417753075723381891134),(1597,3039294),(1598,136905573990580),(1599,1094478076094898330),(1600,1121529911972421813),(1601,1914087023150121030),(1602,8486339991271142645818),(1604,1548456),(1605,76473745663681218024734920),(1606,7140032177226632345236223594078240),(1608,76473708765686172778922184),(1609,14020088512500852293692),(1610,1008927827197239452),(1611,93696068076206600116166678),(1612,117657945514073),(1613,7707625170669437038695704552898632),(1614,1121529913046393045),(1615,132506722107561),(1616,1040428282691068039),(1617,1139543212715114672),(1618,1099011913835520147),(1619,1044962121035997319),(1620,9335169527061703000269),(1621,100615582834826),(1622,12618090910408166268950),(1623,12618090910408166268998),(1624,13577348635934461657136),(1626,1040445325188653191),(1627,1139547609687883957),(1628,136905372598441),(1629,1139544311153000629),(1631,1085494517279621265),(1633,8892375600151817486536),(1634,284754017687187866719820660761),(1638,1117024664621359281),(1640,123158188392481),(1641,12765561280206010277917),(1642,74958012939024632014700569),(1643,9298122867041077305433),(1644,16308322406),(1645,1058448728716075162),(1646,871584749913088801011032358944),(1647,14020088505352482938909),(1649,481939041164967978),(1651,11806479192865823432736),(1652,1747432393037717551),(1653,123709890822301),(1654,1819489987075645487),(1655,102816485294234),(1656,1085481872895901865),(1657,8966085996559346221191),(1658,1058449279075868826),(1659,72846451542859436610936974),(1660,8043645170493577388096),(1661,72846377854976078946623630),(1662,136353803935833),(1663,69520134529876093897367686),(1664,4888595568657767060404891605606545),(1665,1044962122311000233),(1666,1585388571379564576),(1667,132506990280873),(1669,1094478076094881962),(1670,8670987648019868237962),(1671,1094478076094660755),(1672,76472675500278829288685715),(1673,8117414157133615882380),(1675,76472675504782428916056208),(1676,1121529913046163637),(1678,1040428282691272873),(1679,103366643761299),(1680,544755278406032920444406988938),(1681,96218677100583),(1682,123155504037921),(1684,124258908258418),(1685,3288653839),(1686,1085494517682217105),(1688,626470506330012834728263368848),(1689,8966135548799832473746),(1690,13208386729564038815782),(1691,15772475506),(1693,1040450824424702118),(1695,932341891634348167),(1696,129206173147179),(1697,1121528812326486185),(1698,936862535503691847),(1700,127008760782983),(1702,6490680583568602322033173172912160),(1703,7505115550093248009750285254524978),(1704,8928638512874759110682),(1705,12322934001327489499150),(1706,8965964399369407144070),(1707,113259361722383),(1708,105560699969583),(1709,12322888959833724805134),(1710,4362567712),(1711,8264843975289668640829),(1712,8965959893569615552647),(1713,105563586043937),(1714,1135039063265132714),(1716,846779546095444138),(1718,12282298521),(1719,1499289),(1720,68723839074333),(1721,9298276039463032807607),(1722,4464634536726975152160),(1723,109420848037343917704527946),(1724,136352328212647),(1725,8523328107792261324935),(1726,8523413693231168536710),(1727,1094503917638443174),(1728,12550840490),(1729,11745444009),(1730,9298212957725321977899),(1732,544997684231733310),(1734,1085495068646342832),(1735,1843290),(1736,138548934615072),(1737,1139543212648366256),(1739,12322906976431257542726),(1740,12322906976431257542670),(1742,16711688360),(1744,9187573052623585460403),(1745,1581239),(1746,9298244509318174343337),(1747,76473561182700542774075563),(1748,9335133468574245888175),(1749,123709286916241),(1750,96768768680078),(1751,1139542662825083061),(1752,71032730812578761746538634),(1753,1058470170803527855),(1754,623989487689213108793859620896),(1756,1135028616763613340),(1758,129205167055017),(1759,1843286),(1761,127558516785254),(1762,96768768532615),(1763,123703179026457),(1764,9335133471323024957615),(1765,1843278),(1767,1040455770549117063),(1768,123709286932626),(1769,1761376),(1770,9298280541963685331113),(1771,792729753027223687),(1772,6899893028269067485329),(1773,96217066512527),(1774,123703447494685),(1775,132503232192687),(1776,1139540462124204220),(1777,9298244509318174482601),(1778,11806425149670295044143),(1779,1908916),(1781,111225640025577860217970735),(1782,65289410570967669760229521),(1783,9298244509318174744777),(1784,1121528814205984944),(1785,3948013103325701980174),(1786,4612208489316584243260),(1789,1053967119455477927),(1790,123154966519841),(1791,1103511113872875695),(1792,1008925627905581208),(1794,7600761199081552486428),(1795,1053944579198673062),(1796,8633913996644156047535),(1797,83568722632727),(1798,824254950418817166),(1801,4464621029225822404656),(1802,1139547611231617204),(1804,76473745663672971553325268),(1805,4612208498113751253054),(1806,1695834),(1807,522480784197009458),(1808,1062978719843827886),(1809,932341339932188806),(1810,12618554794363924963398),(1811,4280162589091381624882),(1812,62871780364736984255660168),(1813,13355924648408021327914),(1814,103366643605651),(1815,9298276030114096889970),(1816,1058449279075877039),(1818,9335137998014611202235),(1819,8892389116999019921579),(1822,123702776389715),(1823,1794144),(1824,1099011915513651410),(1825,34155733486838174628306976),(1826,3800425643785434152982),(1827,16711483545),(1828,9298140877039728304144),(1829,134702188167317),(1830,981870491076804751),(1831,1693419988130340967),(1832,12322861933837510909966),(1834,35737282281489),(1836,11142585555746354970638),(1837,139104933027954),(1838,35738087587869),(1839,16980582512),(1840,8560262142083443261511),(1843,16711360566),(1846,119857237680263),(1848,37782510950181813489213480),(1849,16443138216),(1850,119859250946183),(1852,508942496181903392),(1853,1085481323140030609),(1855,517946946456313882),(1856,37783101309056311812931632),(1858,136349643120727),(1859,8486484108109022879815),(1860,100949475365900790123339790),(1861,1085468127255666827),(1862,105563317608481),(1864,91280983439569653065924646),(1865,284755528844466903997535723542),(1867,1139544310817661106),(1868,56825306493165181198278796),(1869,76471457997153916479946886),(1870,7084391982655930638369),(1871,15200409884801269760029),(1872,32946770737707701399781392),(1874,563003285842886688),(1875,1085468127255675049),(1876,1116998272785113240),(1877,4543804506497560939118584090755216),(1878,12766200854575686836250),(1880,37783211944481458322128955),(1882,1094498968694833299),(1883,79172421034033),(1884,98967187734574),(1888,114852565058373786924490781),(1889,75264524642109967430238414),(1890,1661864000788856880),(1891,534854175943384603354314457224),(1892,113261375782927),(1895,83567246057489),(1898,68723839295520),(1899,105561505357856),(1904,797205857883873312),(1905,1085490667378122897),(1907,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4aa3e4c3e30f91 0x4ae18d86a70562 0x130c2a480e50959 0xc6410b85d48a93) (w 0x1e963d2874a90a3 0x22cc24983e30a85 0x215e45288a9115e 0x13de27b84fd0f35)) (q (w 0x2c0227ec9d10f4d 0x1e6a3d3c785104a 0xdf2223c44b088e 0xcac41b444b94ee) (w 0x21e63558b2e906f 0xcf619e833f0e31 0x59a19fc50712e9 0xa6c45947198066))) (q (q (w 0x221e019872290fb 0x2cea44bc2cb1191 0x58c11c48bd8516 0x16c03d48c193f6) (w 0x37b202dc0c70192 0x8044dc48c78342 0x7d44cc48cd981e 0x298a46bc217048a)) (q (w 0x1c7246fc70b160a 0x175c6d840cb8196 0x9ac04a808d1a3a 0x3932470c8d7042e) (w 0x5140be490381c6 0x149c2968c90927f 0x2596227896892a7 0x110221dc5fd0875)))) (q (q (q (w 0x354c485463f8c7e 0x252c00b4977925e 0x25ee51d88a2802f 0x4e24c5c3e319c5) (w 0x4e645987a9102e 0xa4601987ad0521 0x22a24c6ca5f0825 0x1a6a352c8b30d4a)) (q (w 0xd8445149a5872a 0x391449a84de936f 0x26e64db899e926b 0x22aa075c21b01d5) (w 0x357c47749c58a9a 0x2ac4603892a93c3 0x22dc4e2869493c7 0x22c445288ab1146))) (q (q (w 0x62405f8cd08d2b 0x284e10d8d6493df 0x228a50cc24b1729 0x22664b787851132) (w 0x168450dc5a50029 0x1a742a28b929447 0x255c4bc4a3d95b6 0xb0e16188b292af)) (q (w 0x293e221867f0f3d 0xb7e0c482df1a49 0x28fc14e88991139 0x1e3c4ce88b09133) (w 0x29462298430947f 0x66a535c1a9018d 0x4142704a7983ee 0xe3424584dc953b))))) (q (q (q (q (w 0xac0148acc956f 0x2b160118d60957f 0x2b66168884f116d 0x2b6e14f8a7905ad) (w 0x25b2578cc77115d 0x6444514afd89fe 0x2c0e1c48c549603 0x28f2583c6bf0d39)) (q (w 0x6a43f04a3d9446 0x20164b088048fc3 0x22fa044c9610111 0x39c1a748bf870a) (w 0x20de4b08836869f 0x3a424a9c52f12a5 0xe1c6804b09936e 0x4c60d08130962b))) (q (q (w 0x4aa41cc26d1071 0x6841fc412b8d46 0x1a8e01988c087f3 0x912075cc2301d5) (w 0xd9c3ae48c1842e 0x11f623e8b1486cf 0xeda0a5c14b07f1 0x14143cd43b78ab6)) (q (w 0x1f6468243f989f6 0x1fc604c87f08ebb 0x2c560e585fd06e9 0xc6c55985490d41) (w 0x96c2704b17868e 0x2c8604e802c9633 0x1f944b5878f152d 0x1c2a54bc811089e)))) (q (q (q (w 0x258c09a4b299912 0x1aa45594b3180ee 0x10c4743890c9673 0xd4465d437b86f6) (w 0x22b412d8a409677 0x2d0645388b51162 0x22a445a84931505 0x247c744891a9507)) (q (w 0x2d2a5a1c90d10c6 0x27447444b458412 0x137612d84dc9697 0x140466b855b1101) (w 0x135626a85b50b66 0x2c8e4558b231169 0x2d8645584af1cbe 0x227a5bbc03312dd))) (q (q (w 0x2ddc3ec4b799b46 0x15744528b611713 0x2d8645488ab111e 0x228a5cec03319a9) (w 0x2e746b88b9f974e 0x16945d28b61116e 0x22a42ce88ab111e 0x235a5b0c8750b42)) (q (w 0xae40e04b9d9522 0x28840ed8d651747 0x17e400581d50432 0x127c34f83a712be) (w 0x39042e984a909da 0x2e746d841db9446 0x26b474b838a92bf 0xeb470380650cbe)))))) (q (q (q (q (q (w 0x75433e8da50746 0x288630a826d1466 0x2dca509ca131b61 0xd9433f4b9d8cca) (w 0x19921b2c65b0826 0x16942d08b7317fe 0x2c7445046658712 0x21d445588b7138a)) (q (w 0x8bc61e800f163b 0x13ca5ddc59d0b42 0x91c00582d3004a 0x227413681d11d16) (w 0x127c5ff829f1776 0x131406d834f0c9a 0x19940e084cb070e 0x16842d2838916e6))) (q (q (w 0x6240c0829c9777 0x22ac66a88b6977f 0x2efc5e0c8751152 0x2a3c18e4bbf862e) (w 0x6245e04bc39a1a 0x2f0c5df827706fa 0xcc0e0895f001e 0xecc08d84f2977f)) (q (w 0x2efc1898d0d000a 0x2eec699895f001e 0x36c1a786650382 0x288c2ce85a10b4a) (w 0x13145ff84cb070e 0x127c34e84d1193a 0x251c53f888c8ccb 0xac533488d925e)))) (q (q (q (w 0x2eee08984f3004a 0x8543a78a951ad1 0x234e59e88d28e9f 0x225c4698bed1151) (w 0x1d2c3ba896f106a 0x1d3c07e83230066 0x2eec1d9800b09e6 0xd3c14085a5001e)) (q (w 0x1bea3a7c59d0b42 0x22364468323138a 0x1f5e2d987d719b9 0x1f5c0c48ac91d19) (w 0x1d3c44689c51156 0x25bc3ec8825106a 0xe242d280331a66 0x1a74354859d193a))) (q (q (w 0x2ffc2d08665093e 0x132c1c384c5069e 0x223663789748e9f 0x22342ad887312e9) (w 0x25bc3ec87d70ed2 0x2a123ebc0331d1a 0xecc012802b000a 0x1f5c007811509e6)) (q (w 0x1d3c6d1829f1156 0xe241c3859d0b4a 0x1aa42628c9d0996 0x1684332849f0d3a) (w 0x81417c402b97fe 0x13144da8d790be2 0x61a08ac02b193a 0x54e0ab815300ba))))) (q (q (q (q (w 0x2f023a7c3590301 0x2ffc2d0859d193a 0x45608a8e8d0066 0xac64e8b4d05f9) (w 0x34723ebc1151b46 0x3c50481c10442 0x368c69980090fae 0x199424f859d022a)) (q (w 0x4562ce88ab0056 0xc8c18e81371d59 0x854019855b1bea 0x267c3e788b7135a) (w 0xe9c45485a50066 0x199424f869d0d52 0x131408a802b0b42 0x2b221d3cdd317fe))) (q (q (w 0x6247468ba5068a 0x17e401384f28faf 0x7d46d24027875a 0x131c2f841e583ca) (w 0x1f5c01383f703ca 0x374c1d3800f138a 0xac08a829f0066 0x2ffc2628c9d0cca)) (q (w 0x16842d2849f0996 0x144c4ba40278b3a 0x4561a688028057 0x79668182011a39) (w 0xe9e0e187a5113d 0x228a1d6c403084d 0x22a445088b7139e 0x100e5a681c087ef)))) (q (q (q (w 0x3a3224fc18516c1 0x2dca262c8ab05e2 0x702263c0770e82 0x3ad407d45f1898a) (w 0x106432140fb9c96 0xd3c3534419884a 0x6146da434f8952 0x10641a780f902ae)) (q (w 0x22ac3cf8b9d070a 0xbd417885f106b2 0x7046b282190dd2 0x288c2d085a51426) (w 0xcc2ce8403004e 0x2714721434f894e 0x30b445588a31162 0xbc426285a10b3a))) (q (q (w 0x22742ce800f0b3a 0x2f021a7c1c1069e 0x284c00788ab0fae 0xcc1a786d703d2) (w 0x167401385a10b4a 0x2c345a389b0869f 0x1064547849e8be3 0x288c5ce821d06b2)) (q (w 0x167400780f91b46 0x9c1a782a10be2 0x17c66b285a10b4a 0x612332ca8f02ad) (w 0x2d843a781bb098e 0x9c511859d01f2 0x284c1ac82a10cca 0x368c2f885a50b42))))))) (q (q (q (q (q (q (w 0xd3e1a789b5069e 0x131e58682e50dad 0x1a9c5bf849d16c1 0x2740dd802d09de) (w 0xf41d2847d03ce 0x3e4178838b1896 0x3c2018a23000e 0x343410e84c70b3a)) (q (w 0xd3c1b281c1004e 0x1a9a0f3c5a10b4a 0x39622f8c4a90546 0x355c3f2802d13f6) (w 0x11f43eb8c8d013a 0xe9427284ef1156 0x79c1c58b67007a 0x82426385f10016))) (q (q (w 0x7040138d0d043a 0x3c2d085a506ca 0xd3c019889d0b3a 0x79e7558b60807b) (w 0x13b4178847d06b2 0x7a469986d709ca 0xd941c581c11446 0x2407c85a5069e)) (q (w 0x86c2ce800f004e 0x127a263c5a1007a 0x131c6d1849f86b2 0x2a3c511821b00be) (w 0x1674007800901f2 0x127a02fc027007a 0x2a3c5118da31636 0x1674007800901f2)))) (q (q (q (w 0x17c3258061004e 0x16845e0449f807a 0x19962ce8d25098f 0x6ec190874f16c1) (w 0x11f433282f11b42 0xcc51184e509da 0x3c00480f9151e 0x704013838b0b3a)) (q (w 0xd3c2d085a506ca 0x17e01e849f00be 0x312c27981fd1365 0x127c08d805f16ce) (w 0x14004838b0c42 0x9c2ce800f007a 0xd3c1b281c10806 0x2d8201ec5a10b4a))) (q (q (w 0x6ec0038e75099e 0x864123809b00f2 0xd646c181f70d96 0x1b5c17a82f11a86) (w 0x9b4013859d03d2 0xd940e0803d12be 0x17e2d285a1069e 0xb8c04880f903cd)) (q (w 0x16740138a230016 0x368c1ac8e8b0542 0x17c0e8824712be 0xd940e0803d04da) (w 0xf61a785a10b4a 0x1a5202fc1fd14c9 0x382444e88ab1d1a 0x368c17182e51ae6))))) (q (q (q (q (w 0x16842d2805f03fa 0x17e0e0803d0b3a 0x156c48d8821123d 0x79e01987248237) (w 0xd3e55882a1938a 0x168424fc2a11155 0x1c004809a8ccb 0x3ad2410c0f90e9f)) (q (w 0x2492439c0f901b2 0x271455e488d922a 0x1f2244bc0331152 0x246447f89290722) (w 0x251444689768723 0x46c36d488d9216 0x10bc1f18923123e 0x2ac444688a5115e))) (q (q (w 0x2ecc4cf87b30722 0x91c121807d0412 0xf420185a514ee 0x167400780330b42) (w 0x34c0c9883e8237 0x225c42a83e315de 0x22a445689c50542 0x22bc019899f0f66)) (q (w 0x9b46a1822c8327 0x11440e08e4910c6 0x22bc01981930886 0x1bbc36f4193914a) (w 0x122c4248aef12b6 0x8245b3892d0f92 0x21141218dd50bf6 0x704497892904da)))) (q (q (q (w 0x46c0c9891911fe 0xf420180270b4a 0x3c18180330b42 0x1ac007411b8b3a) (w 0x17c408d81c10b3a 0x10cc1cc80508237 0x83c026815901a6 0x27145b0889707c6)) (q (w 0xd9c45288a9115e 0x267c3d9859d0b4a 0x14a069c5a10066 0x21c042804d02b2) (w 0x22944e28b61112e 0x34c2ce85a10b4a 0x227444f8053915a 0x7042f8830300d6))) (q (q (w 0x100c01e805f0236 0x22740c9834e80d7 0x1ac692889f00a6 0x100c013859d0b4a) (w 0xc0c02f85a1007a 0x27a42ce88ab0236 0x167417a84c480a7 0x216257859480d7)) (q (w 0xcb44bf8b111235 0x193c3fe88db065e 0x5042ad85670ad2 0x272c5038807010a) (w 0x22dc4cf8b2712de 0x1ac45881ed0066 0x1ae2d085a50382 0x1ff419582f111dd)))))) (q (q (q (q (q (w 0x24bc49488dd1256 0xcc2ce806b0382 0x22746ab865480d7 0x92c136827913f6) (w 0x7040198dd50e96 0x7a435486d700d6 0x169401e805f00a6 0x3a01ec403004e)) (q (w 0x147c53f8875182a 0x1674019884912b6 0xf42ce81c11156 0x22ac4ab88b480a7) (w 0xcc00786cb1a4a 0x8aa02fc67f0886 0x110c4558a3b12ae 0x188423e86811a4a))) (q (q (w 0xe2c0e084e509da 0x3c19187010d3a 0x197c019889d187a 0x16740138e0900be) (w 0x1b2c678405f807a 0x7f402f406b8716 0x1c2c27281710382 0x14c354869d03d2)) (q (w 0x14e01e80271446 0x222202fc0331bc9 0x1e3c02f892b17ca 0x2160198c3d0e96) (w 0x92c692803312f5 0x21444e8e0904d6 0x2aa445040859b46 0x1fe445288a9115e)))) (q (q (q (w 0x345c5b040878f52 0x2274704826b0376 0xc8c386864d010e 0x169401e8a23010a) (w 0x368c2ce80530b42 0x21601382e310e6 0x22ac457879f1be5 0x2032043c8a51152)) (q (w 0x21a069c1890306 0x702043c03300fa 0x253436f4085810a 0x22d208dc92b125a) (w 0x22c40a0c8ad1c9e 0x100c424895b0d52 0x7a435f817193b6 0x14e029803d010a))) (q (q (w 0x216424895b0281 0x289a0c9c8b113b6 0x21445841bb8a96 0x5c60b881e8810b) (w 0x3042107c3651771 0x8ae4808933129e 0x22c43cf896910e9 0x22ac74680330456)) (q (w 0x70417188b51b46 0x16742d285a1041e 0x14c107840302e2 0x5c62d285a1007a) (w 0x14c0b88b470c91 0x13945704053807a 0xf435f8b070382 0x8ae6c1800e82e3))))) (q (q (q (q (w 0x1c2c1a6831316c2 0xf4511859d0d3e 0x9245da422d80a6 0x926190815100c6) (w 0xb409a80910371 0x85400581d30072 0x9c2d080fb0492 0x13b427780530be2)) (q (w 0x1674007822d0d32 0x9263e488ae81f7 0xcbe452832d9152 0x1c3418c864d0412) (w 0x288c01980fb069a 0x1674007895f007a 0x1a642d285a100a6 0x23d207dc2ef045a))) (q (q (w 0x23c447b887b12ca 0x3aaa1a7c8ef11d2 0xd9632f838b08fa 0x21d44588513152d) (w 0xd3c45288ab116a 0x1f5c45543918066 0xd3438683650722 0x21d405a88b086cb)) (q (w 0x2d645588ad116a 0x9a40fa81ff1641 0x364c019832e83ff 0x69c0ff8205016a) (w 0x2c10483651592 0x1c3450b83190c9a 0x3ec4398b61069a 0x100c0138a230b3a)))) (q (q (q (w 0x17c42d285a1007a 0x13b4277817100a6 0x2b3207dc22d0d32 0x14c27780fb03ee) (w 0x1b2c1e2848281f7 0x7fe33e86810cbe 0x10740078ba105f5 0xf1405d838b14ce)) (q (w 0x8ac17d422d890e 0x8ae3868ba10626 0x16740078bbb01a9 0x2f0a06ac6a700a6) (w 0xecc1c286610436 0x30c05a432f800a 0x288c2ce822d01aa 0x2b9c0b88403004e))) (q (q (w 0x2d602985a5007a 0x2d4007837d05f5 0x941c58a67084a 0x7fc19789ad074a) (w 0x168420180270b3a 0x2b9c35381710b4a 0x1a7401e870100a6 0x227c02588b4816b)) (q (w 0x1aa435382810066 0x1a740b8805315ce 0x814101822b016a 0x288c2ce81fd03ee) (w 0x2b9c3538171007a 0x14a025c05301f6 0x1e9205ac6a7135a 0x35644288770396)))))))) (q (q (q (q (q (q (q (w 0x354111802b11a1 0x1c04115402b9156 0x13943538ae70d3a 0xf402981710096) (w 0x2d206ac59d1446 0x30444a140b589ca 0x197c4ba8909125a 0x1674019880d12c6)) (q (w 0x1c340b886a909ea 0x1a742d28a23007a 0x3ee06a804b09ca 0xb44b1865f010d) (w 0x308405a803903a6 0x13ac2ce89c101f6 0x354386804b09d2 0x14c4af8a23007a))) (q (q (w 0x294a01cc5a50b42 0x14dc1c2866104da 0x16842d2895f0072 0x5c402980270b3a) (w 0xf406a870d0096 0xac44e40279446 0x1aa40138033001e 0x1a9c34e8ae70502)) (q (w 0x100c2ce804b09ca 0x9e0e0817100a6 0x18ca015c79f07ed 0x1e7c150403987c6) (w 0x22d42898c3e807b 0xcc45588a310ea 0x834715404b988a 0x21e3268a4e80a7)))) (q (q (q (w 0x30a441b87250496 0x271445088a3016b 0xd7445a40d5916e 0xcac1db828f1162) (w 0x2284451887505a2 0x22a445588b7138a 0x3ee6228033114a 0x228c0b8ceb71161)) (q (w 0x3834571898683a7 0x375a111c1c103a2 0x2e140c9422b84d6 0x18f45ae87070d52) (w 0x174c5118243042e 0x9ac4de80270446 0x8b60e081f70382 0x19fc340863d06ed))) (q (q (w 0xbee4b18c62851f 0x624746832f807e 0x6de28b81b686bb 0x110c150835d1019) (w 0x8ac0058733051e 0x1674455826b137a 0xfc631435d8b42 0x6244068e8d09ea)) (q (w 0xd743cf82a10b5e 0x22ac4e2896f0fb2 0x88c115800b045a 0x16842d2826b137a) (w 0x174c01981c10b3a 0x17f45e54223804e 0x8b64518033116a 0x2d740db8adf18b1))))) (q (q (q (q (w 0x127c11682a18d7e 0x21543cf88b104c6 0x169445588a3115a 0x174c0e08a230b42) (w 0xd762ce8cd1004e 0xa860e08a230541 0x28721aec22306b9 0x18f4683436583fa)) (q (w 0x27121c8c26d1d4e 0x1c9427a84f31336 0xcc51185a112f2 0x94455859d19a2) (w 0x91c320809b1b8a 0x16742d2824300ca 0xe966c9849e8137 0x33442d0809b03f6))) (q (q (w 0x9c0e0835d04da 0xa3c221859d0446 0x7041ae826d0722 0xe9204dc0270ba6) (w 0x16740078c450b42 0x3c622866483f7 0x219a1aec59d0447 0x1e2442c886f0466)) (q (w 0x2294451836f0eb6 0x311469882090066 0x8cc36588cc8467 0x5cc54c83230d8a) (w 0x7ec2fd862106ba 0x174c0e08a230b4a 0x22742ce800f004e 0x75c67941fb8136)))) (q (q (q (w 0xd6431e8acf13ba 0x8146c9867d06b6 0x2c72119c1c1004e 0x19f4326863d00e2) (w 0x2f021aecc3d1b26 0x8cc1ae862102e6 0x174c0e085a103f6 0x3c6228033004e)) (q (w 0x127a0b9c59d0136 0x7f40b941fb988a 0x26c11141738382 0x5ce0b982a10b3a) (w 0x88e33f82010cf5 0xcc2d0861f1781 0x167404d800f188a 0x7040b98443119a))) (q (q (w 0xd760198bc08467 0x5cc2218233193d 0x1e7c45541738382 0x16742d085a503f6) (w 0x22c412a822c83f7 0xd3c45588ad0f3e 0x174c2d281fb0542 0x3c622889d004e)) (q (w 0x26e0b9859d0136 0x338a0b9c2050bed 0xb4445083e3041a 0x175401985c91152) (w 0x22942d0809b004e 0x305444e41fb8b4a 0x7ee04d81c103f6 0x2294454898b05a1)))))) (q (q (q (q (q (w 0x360c119c209045b 0xcc2e485a10b4a 0x9c04d85d50382 0x1a541a683ec8543) (w 0x1694227825516c2 0x311445588a30066 0x26c45885a10b3a 0xa84007889d03f6)) (q (w 0x7ee2d288a50b3a 0x2ebc150c6971861 0x9e45b2434f869a 0x5641a78da5138a) (w 0x22a445582d116c2 0x3c6228a230b42 0x9c2ea81fb1442 0xc0c2ce81c10136))) (q (q (w 0x194461a8c8a869f 0x3c511804b036e 0x7040fd8a210b3a 0x3ec04d80270baa) (w 0x3c2d085a5069e 0x17540fd8a210b3a 0x22940e0809b004e 0xd1c150404b8b4a)) (q (w 0x834116409b9566 0x227404d82d11142 0x16942ea8da51442 0xcc2e48a230b42) (w 0x12c01381c104ee 0x1e541a986b8804f 0x1dfa04dc277119a 0x25bc1918205106a)))) (q (q (q (w 0x22dc4e2818906fa 0x16845b0809b1782 0x9c13b80330b3a 0xbbc02581c105e2) (w 0x2b2a013c04b0382 0x12a04dc5d51bf6 0xd4c5b040fb941a 0x7ee134809a836f)) (q (w 0x21d445a85131821 0x62445288ab1162 0xcc6d18b511592 0x288c2ce85a5036e) (w 0x6de07d80270096 0xbc45ed85131169 0x22ac4588875138a 0x9c2d085a5114a))) (q (q (w 0x6dc025803301f6 0x2cc2013c59d0382 0xd244018187006a 0x3cc2ce800f1446) (w 0x22da025c1a1004e 0x3ee0138a23154e 0x9c07d86c7116d 0x6de15f802681f7)) (q (w 0x21d416f85131121 0x22d445289c51782 0x3ec17580010dda 0x16942d0859d1ba6) (w 0xba40134001804e 0x1bb401540018002 0x20346e985a10b4a 0x3c139824b0002))))) (q (q (q (q (w 0xca452c40fb8b3a 0x236c48f883d1546 0x8b64768925112a 0xa860138a2312a9) (w 0x239c5e982e1095d 0x23e452d889b128a 0x3ec11682a11216 0x9c51185a10b4a)) (q (w 0x440680331ba6 0x167400782730496 0x3ec363802a81f7 0x374c01385a10b4a) (w 0x9cc1258001101a 0x2c3a015c59d001e 0x6dc35084a90576 0x9c2d0802b0532))) (q (q (w 0x2174044885a8057 0x229439284511c0a 0x20340198dd30b4a 0x16742d08a5b0002) (w 0x2242548b0e8113 0xaec15982a10d42 0x1684125802b057e 0xaec5c7402b804e)) (q (w 0x1ee2044c299057e 0x9c0df85a5008e 0x91a07dc0331ba6 0x4d407d801d0032) (w 0xaf435084e509de 0x168452d82bf0566 0xac007880d004e 0x66000859d0372)))) (q (q (q (w 0x9c00c86c70541 0x23411982448033 0xcc2ea8ca10016 0x18f4526803c81f7) (w 0x6fc2d281db063e 0x44068dd3004e 0x1684150802b001e 0x12a4652403d8b3a)) (q (w 0xf407d41b7804e 0x167400785a10b4a 0x17b40db80190056 0x17242f64019804e) (w 0x9c17680270032 0x22dc05a88a08033 0x9c15f80188057 0x1b1c56e401996c2))) (q (q (w 0x2d60a98180807b 0x352015c9c50055 0xad414d80b50312 0x16842d28299056e) (w 0x40198dd30b3a 0x288c0138019007a 0x32042458aec81ab 0x1ea410b8ab881f7)) (q (w 0x4dc07d8bc1001e 0xac1a4831b0632 0xcc45488a3138a 0x374c2ce85a10b4a) (w 0x9c00c803d0002 0x1a82015c0d51446 0x35601380d5057e 0x12a402582bb0169))))))) (q (q (q (q (q (q (w 0x311407980d509de 0x64015818919a2 0x288c2ce85a10002 0xcc2634001804e) (w 0x16746d182db188a 0xafc15d870b05ba 0x651180270002 0x45a00ccbd10b8d)) (q (w 0x27fa013c773071a 0x17242eb86930502 0x252c661402b8d0a 0x2754499404b8992) (w 0xca41ce40d5920a 0x355c23340fb911e 0x110c6d5815502c6 0xa7208bc8b10066))) (q (q (w 0x214a0a9c347069a 0x5560c0831b09a2 0x2ebc0aa81451bb1 0x1f6c622829d0b16) (w 0x55640a818902a6 0x32418a8b6d0e19 0x4d42dc85bf1b06 0xfc0a280dd01ae)) (q (w 0x343c34841638012 0x6de4548e310636 0x96a0dcc3131b05 0x1ecc2e484331afa) (w 0x1f4120899f19c6 0x82445388a50066 0x76c1a683c283b7 0x336c19088af07c6)))) (q (q (q (w 0x240b181b70372 0x22942ce822b1bb2 0x20542cd859f1152 0x2540264163807e) (w 0x22a406388a70926 0x16042c7894b12c6 0x344409a88b30aaa 0x1c0788e2d022a)) (q (w 0x3764116c34d1c62 0x58c01f8815101a 0x5544e0818902aa 0x9644178a6e82ab) (w 0x2ad41b685690b56 0x1adc35a8a070f0a 0x22bc3fe87a912de 0x58e45888a30066))) (q (q (w 0x29cc0b189a30485 0xbd40fb8205116a 0x8ce45b8303045e 0x8ca14dc2ef1156) (w 0x55417788ab0646 0x1e7c4274233902a 0xa6c1b5867f1162 0xbbc45188b70066)) (q (w 0xa6e04a88af1156 0xa8645484930099 0x5f457d80b90535 0x3a7400580f10302) (w 0x20344558091011a 0xa6e718818905de 0xa6c15ac8151b59 0x8ce40a81550466))))) (q (q (q (q (w 0x3c471687cd0269 0xa84453429b828a 0x22cc2ce859b0dea 0x26c2150c88f116e) (w 0x35c09a85270a5e 0xa84687811f1c5a 0x38c415a829b012a 0x47e40a8dd9007e)) (q (w 0xf8c0fb81db048d 0x22944548cdb115e 0x166c0a283210b3a 0x47c1ad81b90b3e) (w 0x20546eb8dd905de 0x47e0aa81890466 0x55644f859d1001 0xcc18d81650502))) (q (q (w 0x1f6c14e81450012 0x1f220b2c0070312 0x5946ec41b98412 0x22ca0edc815023e) (w 0xdf462242339006 0x20540c481db0537 0xd145d241db823e 0x2ad2150c8ab188a)) (q (w 0xad65938a071bba 0x22dc15bc033115e 0x268c6c142df9162 0x7dc1028a7305be) (w 0xd14137888f0382 0xc8c181822f0686 0x336c390884885bf 0x90c44f89dd0386)))) (q (q (q (w 0x23044d18a1d0122 0xb861818033045e 0x275c166859d0231 0x70c0e8889f1092) (w 0x22a20e8cc0b0066 0x166c2e488b106fe 0x22bc45b8a0f1baa 0x1a8455b85f6868b)) (q (w 0x29bc45986a90bf6 0x229c283850f0aea 0x25bc412899f0f86 0xd142ce88b50066) (w 0xcc59387f9116e 0x1434208856c868b 0x324c31a8e2b0a2a 0xcc4598a4515d2))) (q (q (w 0x141c722434f915e 0x31941c8c8a70232 0x21d4019834f0be2 0x1f24454434f8412) (w 0x22d46ea859b150e 0xd1445685d5069e 0x229459387f9140e 0x91c1048313012a)) (q (w 0x22bc0e88dd90486 0xd24605881505c2 0xb7c451829d031a 0x54c45b82a10b52) (w 0x63643a80330646 0x22920e8c1bf03b5 0x1fe42cf8d69019e 0x376468c8a45164e)))))) (q (q (q (q (q (w 0x22bc019859b1152 0x3622067c5d5115a 0x11fc16688b1024e 0x740ee80c7113e) (w 0x24401981890386 0x22d442489d7048e 0x59400580cf0122 0x62461087db188a)) (q (w 0x22b40c688750066 0x2c0b2829a803b 0x62400e8ca11386 0xa4c0aa401d831a) (w 0x9bc62280330502 0x2a8a067c01d102a 0x193454388b70b16 0x1dc2cf83ac82ab))) (q (q (w 0x17ec6e1416588ea 0x295431a866d148a 0x1764593870f0ff2 0x372a0edc8af0066) (w 0x22a410480330f92 0x5540ed8bd9029a 0x33c18c8209047e 0x9bc40a88b1188a)) (q (w 0x22bc00e824b04e6 0x1ba00ec18d03a2 0x2c1408293074e 0x308c40a81450632) (w 0x744d18e3119ea 0x6341818033045e 0x743ed829c803b 0x2ad200ec189031a)))) (q (q (q (w 0x19846f0406f908e 0x11fc23a847b1c62 0x22dc19d82b4819f 0xcc23f88b1019e) (w 0x38c445789c11146 0x1be019806e819f 0x1bc45882650e91 0x22bc019833b0aca)) (q (w 0x215a0aace311152 0x267c2e487cf0ffe 0x8240db8ce3026e 0x7046b488a70016) (w 0x55445b859d1386 0x228c01988a907c6 0x38c445788a51382 0x32242cd80cf0f8e))) (q (q (w 0x2704406859f111e 0x47a067c189003a 0x22c208fc01d037e 0x228c45b833b056e) (w 0x268c6c041559382 0xc0c1178155031b 0xc0c117818c82ab 0x9cc6d48154831b)) (q (w 0x33c40a82bb102a 0x744e0888f101a 0xd046b240cf823e 0x9cc40a83190016) (w 0x268c7188c231a3e 0x22b20aac303045e 0x229431a8a45105a 0x176459387c90ff2))))) (q (q (q (q (w 0x2e420dbc8af0066 0xce44c988a7092a 0x58c2d28aed06d6 0x167c45a88ab138a) (w 0x18dc2e483e91a32 0x295441288a50c6a 0x1c3c4b787c90ff2 0x27044518033164e)) (q (w 0x22c415588af003a 0x302c0aa88b7150e 0x3445480cf023e 0x514454800b036e) (w 0xc6c1048137029a 0x22dc54382b30632 0x47c6058c2102aa 0x11c444b400d819e))) (q (q (w 0x5344ee87c708fe 0x345388273026e 0x302c0aa801d0312 0x47c0e0811f019e) (w 0x6346058dae801b 0x38c46d7415584e6 0x8b4612812082c7 0x10446382db0f8e)) (q (w 0x16345ee80170d96 0x1b2c3e341b781e6 0x2ebc68886cf0016 0x3cc0aa8163036e) (w 0x340e08c0b1842 0x62400e811f019e 0x21d40198390801b 0x33e0b88a3a803b)))) (q (q (q (w 0xcc447829d15ed 0x281c3d4411f9146 0x22dc2aa88b11d82 0x228c675888f13ca) (w 0x18440258c5082ab 0xdbc173829c8097 0xcec019896f0f0a 0x33ac4478da31146)) (q (w 0x1c620b1c9e5116e 0x223c6d188a30676 0x6420dbc8b5116e 0xdbc326824b0e92) (w 0x281c3c286fd06da 0xcc0c8c7a912de 0x22dc44788a30676 0x6dc45982d102aa))) (q (q (w 0x15544f28ceb02c6 0x6440aa41639b46 0x155401983690676 0x33ac44789e5116e) (w 0xd0c12b415585a2 0x16ec57d81c10cfe 0x20d45158630836f 0x152c4b78b270376)) (q (w 0x378c0db88a10662 0x15cc45485550066 0x33ac44789e5116e 0x55445180db05a2) (w 0x2294114804c82ab 0x2c9c35487f90b3e 0x36c0aa88b11c36 0x22a42aa803305a2))))))))) (q (q (q (q (q (q (q (q (w 0x5564f288b70ae6 0x167c30781b91149 0x2ad445083230066 0x20d43938a2b0fc6) (w 0x2a1c4b7874b164e 0x22a42aa8033115e 0x22cc675888f0ae6 0x22dc458816302aa)) (q (w 0x152c3b641b793ca 0x172471e868c8373 0x193407585231886 0x2a040b388790646) (w 0x228440b8555116a 0x22cc5938a2b0fc6 0x15cc454896f106a 0xcc2cf874b0e4e))) (q (q (w 0x223c0aa89e5116e 0x14f2075c1b719d6 0x138c12585fb01da 0x4641be8c4f0926) (w 0xbcc2de85b9114e 0xc8c19d88a30b3a 0x201c2cf88a50aaa 0x2c9c515899f0f86)) (q (w 0x15cc454896f1166 0x5544f288b70066 0x3b6675888f02c6 0xa0418d85b90b25) (w 0xf6c62185c90d26 0x205c576853d026e 0x2c9c51587e31142 0x1d2c39385731152)))) (q (q (q (w 0x1bec3548ceb111e 0x20d407580ed1166 0x55401981b712de 0x15544f288b71162) (w 0x22cc2b988a91c7a 0x1c6445940eb82aa 0x55402588b50aaa 0x3b64f288b701d6)) (q (w 0xba443a8dc715d1 0x22d4019837d15f2 0x74624983f4836f 0x6dc0d888751b7e) (w 0x3b4191833b1146 0x3ac02588b51502 0x58c44f81551166 0x279445b85731152))) (q (q (w 0x25c2025cceb111e 0x1714075c8790c9a 0x12c45b85550066 0x3b645989e5116a) (w 0xcc1be832302cd 0x2d7c4fc4155916a 0x92c13880eb113a 0x155401980ed02aa)) (q (w 0x279445b804b115a 0x3ae44f88b3116a 0xcc451829d12a1 0x3ac04240ed911e) (w 0x33ac2aa803301da 0x2794540804b116e 0xcec0b340859166 0x2144e080eb9146))))) (q (q (q (q (w 0x223c45b85550066 0x22cc4f288b519d6 0x2146d180ea810b 0x22dc2aa8033116a) (w 0x22cc675888f13ca 0x2eb429e4085974e 0x13441a8a2b0dfa 0x229c249896f164e)) (q (w 0x1554019859d0b3e 0x175c45985731152 0x214451833b0096 0x279445b8ceb111e) (w 0x3ae2ea8b92810b 0x3b62e48c830e1d 0x167c32185fb04b6 0x108420a80eb1606))) (q (q (w 0x22b42b980330712 0x12c2ce88a7010a 0x28f42fd80ec81d7 0x2aec2cf86eb04b6) (w 0x214456803301d6 0x3ae025859d114e 0xc8c19d86031145 0x1aa4361880901db)) (q (w 0x15542de80eb0066 0x2794675888f116e 0x350466f40eb810a 0x33dc45083310376) (w 0x1f404183db113a 0x356c2168855115e 0xcc221847f09fa 0xa640764155911e)))) (q (q (q (w 0x337c37e86a11142 0x25c41c5864d0986 0x96c0aa888f117e 0x25bc41a870f0f62) (w 0x229400a88a70066 0x12c456808501d6 0x15cc45489e5116e 0x28f2076c55519d6)) (q (w 0x167c07641558baa 0x1dbc45040ed8b7a 0xe2c23c860482c7 0x12c07580ed099a) (w 0x18043a6833c81d7 0x229c54585e50ba2 0x227c34288a5002a 0x167c19d88a31b46))) (q (q (w 0xcc445081c5113a 0x386c37d838b115e 0x15cc2aa86a9099a 0x12c4568ceb111e) (w 0x1c3c4c0896f106a 0xcc4f288b71162 0x286a00ac08501d6 0x129a076c0850ae6)) (q (w 0x29042f388b50b92 0x6c616281cb02cf 0x58c3ef83a91025 0x22a411781b1113e) (w 0x22b4675888f0ae6 0x22c438789810096 0x3ac01989e5116e 0xe2a0b1c085002a)))))) (q (q (q (q (q (w 0x1dbc45081c50752 0xf940658dda8363 0x10c42198855088e 0xe2c03e84b31696) (w 0x32e01981c51332 0x8942a080591585 0x152c0dd839d19be 0x73406588a10662)) (q (w 0x227c0b381c3038e 0x96c0b1889d0362 0x3b4453859f114a 0x223c2b988a90aaa) (w 0x267c3e787b319d6 0x25bc41a804b115a 0x1c3c4c0874b0e4e 0xcc4f288b71162))) (q (q (w 0x55400a808501d6 0x5600a80850096 0x2284025c80b1139 0x2e542a5878504aa) (w 0xcc459845712de 0x275442f40599152 0x22c2042c85910ce 0x23ca065c85508a6)) (q (w 0x393c47b40eb86e6 0x20945ca88f511e2 0x32c447b40ed92de 0x23a422988f511e2) (w 0x2d220aac8f510ba 0xc620b1c3950b96 0xd2c14c8aad08d6 0x17ec0178e6082cf)))) (q (q (q (w 0x1ec452480b714a2 0x98c2298a550e5e 0x2de15e8134805f 0x22cc1048a750c8d) (w 0x3ab4187828107b6 0x3ec2a0848b0926 0x228c669813b0652 0x1ddc2aa888f1142)) (q (w 0x322467a40fb93be 0x4dc02d87c104d6 0x124c0268bdf08ae 0x2c3a0d8c0331166) (w 0xd2c14c81b79c5a 0x6c402d8a77016e 0x162c2aa859b0b3e 0x16e42de85bb0b0e))) (q (q (w 0x542ce88a71b1e 0x6ee3508d508363 0xca41b6824b00b5 0x223c45181b11142) (w 0x16f42dd85870b16 0x16e5bb87850066 0x6c618e89030631 0x228407d8785138d)) (q (w 0x2d620e2c8a3111e 0x7f464481b703fa 0x71c05b81c0838f 0x229c42a81c503fa) (w 0x166c2ce859f0496 0x363c2dc85bd0b16 0x5b418d41c780b6 0x5b609a80b7148e))))) (q (q (q (q (w 0x2274230878505fd 0x48444f8dc50596 0x38b40db828105a6 0x228c019816d01fa) (w 0x91c764802e82db 0x19fc0fb878b1162 0xc8c3828c8906de 0x2154580803302da)) (q (w 0x3a7a017c8a3114a 0x228c01788a101f6 0x167c453888f002a 0x16ec2c1859b0b3a) (w 0x363c01985b90b7a 0x71c2c5805b1602 0x846b78120805f 0x16c017874f1d8e))) (q (q (w 0x160c2c5859d0b3e 0x2012017c5b90b7a 0x228c45080fb0f0a 0x11c0b8405b911e) (w 0xec42a81c50496 0x162c2cf80450082 0x1674453802f1b1e 0x2c3a023c8a313ca)) (q (w 0x240e0834b0566 0x114023858b0b36 0x227207dc02f002a 0x15240dd416d9caa) (w 0x70414b8a71057e 0x11c6c780330aaa 0x2c2ce88a7008a 0xbc00a803b01f6)))) (q (q (q (w 0xec09b819a8077 0xbc00a8045008e 0x2e6c459402f9382 0x152c0dc871315da) (w 0xc8c3818ac71142 0x15540e082f11592 0xee6d1889f1152 0x122c4508a2d19a5)) (q (w 0x11645386a1162e 0x32b445085ad0f79 0x11445984930372 0xacc15f88b50a0e) (w 0x227c01d835105d6 0x1554454888f10ea 0xcc6d18119114e 0x160c2c5859b0b3a))) (q (q (w 0xee01785bd0b0e 0x146c022c0591161 0x228c4598493009a 0x167c0e08d8f114e) (w 0x160c2aa859b0b3a 0xbc01d829d0b0e 0x27ac45640478b16 0x146c1b2872d113a)) (q (w 0x16c28385870b06 0x21d445182e5116a 0x1674453802f053a 0x166c2c5803b1152) (w 0x2e644ba40598b3e 0x16c14f8059009a 0x155417288b50a0e 0x22a42c5829d0066))))))) (q (q (q (q (q (q (w 0x21d42ce88a70b36 0x1662cf803b005e 0x1a9c35087030025 0x2cf424587f90502) (w 0x22bc02683e3164e 0x4e45288a90aaa 0x22b207dc623145d 0x4c396819b803a)) (q (w 0x16408c889f00b6 0xcc2dc80fb116a 0x162c017803b053a 0x1674453859b1152) (w 0x70400a859f114a 0x1afc5704013808e 0x1663638166808f 0x1e1c3638bdf13c9))) (q (q (w 0x4c2dd859b0b3e 0x229c02288a281f7 0xbc01d829d0aaa 0xd2c07d80590b16) (w 0x1162ce859b0026 0x215a02cc857114d 0x29c207dc99f0f9e 0x229c01980fb026e)) (q (w 0x4c2cd859d0b3e 0x1b1c4214045808a 0x4c2ce834b008a 0x167c02d88a88027) (w 0xbc01d829d0b36 0x167400988a70b16 0xbe2e48c608027 0x246c49183951691)))) (q (q (q (w 0x1166d581ae8077 0x228202dc47f035d 0x223c4518b011cba 0x6e628387a682cf) (w 0x16c14e887512de 0x229c0098a310a3e 0x11fc45180330b3a 0x83451341bb82ce)) (q (w 0x2f8444e8bcd115e 0x152c00981bb04e6 0x2284194859b1152 0x6ee0b388a3111e) (w 0xca40e2c0330461 0x228c12a888f1142 0xb320e3c1bb1162 0x1f444f843309b6))) (q (q (w 0x90c12281c303be 0x122c35086c7102a 0x1ecc16883e30a86 0x1d2c3ba899f0f9e) (w 0x90c600881483b7 0x2d045a481c30b92 0x89645688b1116a 0x8945a886cd06ad)) (q (w 0x229445381db04b6 0x1fbc0dd81670b3e 0x1c4c14080331092 0x22a42a58a270412) (w 0x228c44788a10652 0x166c00981c7113a 0x23465541bb8b3a 0xac1b78a37053a))))) (q (q (q (q (w 0x227c1ed864b0bae 0x215c2498e7f0a86 0x82444e81bb1166 0x71c3e7878f1032) (w 0x267c3a58849144e 0x152c01988a70b3e 0x223c45083291152 0x16742cd81671146)) (q (w 0xcc2cf80fa8057 0x59e2ce88a70b36 0x1f2c1888b450a85 0x270408c80cd0ef6) (w 0x229c2498da30066 0x224a066c28b0b3a 0x59c06685c918f6 0x229c2cd88a90066))) (q (q (w 0x227c45088b30b3a 0x1dd416540cd9b46 0xcc08c84e30f8a 0x229c2cd88a90926) (w 0x227c450828b0b3a 0x96c4598da31382 0x22a4450854b019a 0x1674453802b0b36)) (q (w 0xbbc00e40cd8b3e 0x22940e082f1116a 0x22b42cf8da30b3a 0x7ec1de401d81b6) (w 0x7a432681c10646 0x22846d187070e16 0x88a0b3c8af1676 0x1e745fd41bb88f2)))) (q (q (q (w 0x3ab40de8ac30ac6 0x1f3c14182110416 0x1c4c51387b30f86 0xc8c0e081ed133e) (w 0x16744508033114e 0x22bc1f18da3113e 0x167c452859b1152 0x8343e441bd916a)) (q (w 0x22a40198c15113a 0x166c450859f114a 0x4c386864d115e 0x59c35f81bd0382) (w 0x2cec00e88af07c6 0x2294450854b019a 0x166c2cf88a9111e 0xfba00ec02b0026))) (q (q (w 0xae2e98e2103aa 0x1fd2066cabb008d 0x31e42e6416784ee 0x15c425e84fb18c2) (w 0x1c4438d87d30fd2 0x150c29f83dd07ca 0x6f608180ff0926 0x1c2c45a82bb168d)) (q (w 0x1a343cd86a90d5a 0x31e465785cd071e 0x71e1fc84930066 0x1c2c16b82bb1d51) (w 0xab435482810db2 0xe542e6868d0d26 0xe041ee853d0812 0x1c743f4881f038e)))))) (q (q (q (q (q (w 0x1bb40de813f0022 0x56401980130b52 0x124c2cf88a5003a 0x3fc07e859b1152) (w 0x167445388750206 0x205c3e787c30f66 0x22720decda30f52 0xe3455481c7896a)) (q (w 0xdb20edc4090822 0xa1c4ff889d19da 0x12f470f8281060a 0x22b43e981db0ae2) (w 0x4fc00885cb0e22 0x2bbc42b85d90612 0x1e3c0de862f07c6 0x1ea43a587f9102e))) (q (q (w 0x56401985a90dda 0x124c2cf88a5003a 0x228c459859b1152 0x40c07f80fd1b46) (w 0x1ecc2ce88a710ea 0x2bc45a41bd8f9e 0x6f43e180ef03b7 0x227c43a88b3133e)) (q (w 0x1674453859b1152 0xcfc45a40ef8066 0x22d20dec6a90d7e 0x22b445880cd1526) (w 0x4c06d8a9916f6 0x3824554889c83f7 0x19340fe81fb115e 0x256c0e081bd0e0e)))) (q (q (q (w 0x21d43d487f91092 0x167c45488a5113e 0xcc2ce88a70b36 0x4c00e80ef007a) (w 0x21d42ba88b481df 0xe0a0dec84912b6 0x185440e8bc5080a 0xeec25d85f70d76)) (q (w 0x122c27184df071a 0x1aa40f486a10baa 0xa0414181c3037a 0xb143768b3d059a) (w 0x1f0c3a587750d0a 0x6f67058033133e 0x138430c838d09e1 0x2b840f484f50baa))) (q (q (w 0x267c3e181bd0d7e 0x6f670582c50066 0x4c5ae865d0199 0x19645ba851a83f7) (w 0x22d40cd8dca841b 0x70416281bd03f6 0x3bc00e8013007a 0x6f406d859d114e)) (q (w 0x74009803d0382 0x36e2ce88a701de 0x382c01982a51679 0x36c2ce88a701de) (w 0x3be4e080db9142 0x37403c80030269 0x2d40c081870012 0x1b4c54d838901ea))))) (q (q (q (q (w 0x345c03b80448007 0x36c0d28013030e 0x2bd40c940dd803a 0x4cc2e3841d0716) (w 0x8140fb8d8d01ba 0x36c0d282e303fa 0x1b14354870d003a 0xc0e080130e16)) (q (w 0x166c00e80db034a 0x17da001c0130e16 0x175410081f50fee 0x10945c980c10192) (w 0x4ce1c28389083a 0x1c04099805b0cc1 0x4c2cd859d0b3e 0x36c01f801d034a))) (q (q (w 0x30403384268337 0x1146d5807702ca 0x4c2cd819b16ea 0x36c01f801d034a) (w 0x1aa4171819282cb 0xb3c5bd865d0056 0xae06d859d0b3e 0x22c4456825b0875)) (q (w 0x2274106889f116a 0x8140908dc516a6 0x3f407082e303fa 0x1b1407a813509a6) (w 0xac02287b5070e 0x4c2cf803f02ca 0x229c00e80db034a 0x114c52b402b8b3a)))) (q (q (q (w 0x215445681710e1e 0xcc45188b51162 0x228c0b8823082cb 0xdb20cdc0ef0066) (w 0x2e1444e40a7814e 0x356c66c41bd8106 0x197c3da42119b32 0x69400985c70446)) (q (w 0x10ba111c01d01b6 0x267c1f187b3037a 0x22a44528855115e 0x11cc10681bd8066) (w 0xac0cd82230886 0xc8c2cd859f0382 0x1aa4017402b8006 0x6f42498a99041e))) (q (q (w 0x4c2cf88a91166 0x229c015859b0066 0x32a406d805b0b3a 0x88a017c02b0026) (w 0xbe0e0802f0886 0x8140fb840f0bed 0x66e1c380f5026a 0x66c64881f715e9)) (q (w 0x254c2e3859d0b3e 0x7406d81a50026 0xfc4b98c908337 0x12c20dec59f07a2) (w 0x3d409a84d301c2 0x8346d58164841b 0x66c2eb84130e02 0x167c4a985c7037a)))))))) (q (q (q (q (w 0x7406d81a50026 0x166c0178dcb0006 0xe2ce802b01de 0xaa407180d902fd) (w 0x24d45c38b2481c7 0x29f2077c99f0f86 0x82c3be81090d5e 0x227c09e813f0f92)) (q (w 0x22cc45a8857115e 0x3f44c288a91142 0x171c27a80e301de 0x19341c2841d084a) (w 0x167c3698a8d178a 0x36c0d280330026 0x28ac0178dcb003a 0x229c2cd87a9102e))) (q (q (w 0xc2ec81ed0b3a 0x2d340c940e38056 0xe245e286a905c6 0x4c00185d901c6) (w 0x704017802b01b6 0x1c2c36780dc8007 0x36c009835501e6 0x315c06d401d803a)) (q (w 0x3ea001c01d0006 0x96c34d401d98b2 0x1a32015c8a91166 0x22cc015849318d2) (w 0x267c40b87c31152 0xcc57086a90f52 0x464453859b0b3e 0x70417a859d05ca)))) (q (q (q (w 0x4c0018c5f1c2a 0x22a465688b2805f 0x1c8a06dc99f0f86 0x91c06ec89d0f5a) (w 0x17542fb83b1004a 0x386406681fb0266 0x229c08c815301b6 0x7dc383870b0a3a)) (q (w 0xb940fe82050406 0x166c2ce859f0dd2 0xc17880330026 0x149429785c109ea) (w 0x317c0e0802f0a56 0x2152017c0030026 0x1ecc1c688b114a2 0xcc100899f0bee))) (q (q (w 0x175c03e81d51a3a 0x85c470895f11ae 0x36e1b888a2819b 0x18c18e832302a6) (w 0x940b940e3913a 0x6bc0ec80e30142 0x191c325865d0bae 0x10c4219844307b6)) (w 0x22744dc87b30026 0x27403e896f0f0a 0x166c0018dcb019a 0xef8b3e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1990871),(1,16980385978),(6,102816082436129),(7,15033811097),(8,1824007880823758854),(9,16980386013),(10,15101305032),(11,132505983983792),(12,4787230566592869173743951543910560),(14,42041744296671521085612079841473445914),(19,1400728891425480726),(21,103372086837130244748140566),(23,16980582625),(24,134154512908402),(25,63),(28,13355929156955920883791),(29,7261716725888061477607420839256143),(30,1139544311152943261),(34,8302025741649243742353),(35,1139547611231617193),(37,96722736381093846073065504),(38,1053962173397303378),(40,2139948428184489377798),(41,109411734719758510718410799),(43,1085463728873414798),(44,104581012674759272970174490),(45,8892344074404132757649),(47,1441214007528095791),(50,96768768655499),(52,7932924208295196278922),(53,8892285518811005001873),(54,130305953980587),(55,563012083009683516),(56,1094478076094898346),(57,846779546565165170),(66,38219483505848382429570116017480400910),(67,927838287577227345),(68,1094494568769298588),(69,279803768429039432424491483185),(71,113809252556943),(77,70730536107033769406750889),(78,113261375783055),(79,117659959230615),(83,96716463925156080678739983),(86,16711606440),(87,2039991),(88,12550750376),(90,544759510679549847462585991314),(91,7969808679346279465096),(101,131951059673167),(102,4908937406334996835747127090290767),(103,8855085709465215270944),(104,126455515504777),(105,67707963330606158870315041),(106,39881505337821465389931389586980069390),(109,11806780960429002055712),(110,8855301942176215711776),(113,53174251756451857576655183701028724849),(116,96720965439677298989580320),(117,96722699510146236779200544),(118,614090803521092522911132418080),(119,23112693357174047479990584179183721121943359373374),(128,737358),(133,1085495067438227601),(138,9335146978822566682758),(139,72543851166588946727952422),(140,117659959230487),(141,113648177709826071799431264),(142,34759827421229969580310534),(143,1441257444345053309),(146,76473708765688922161774772),(148,76473708779200820958544060),(149,73450582465323217091780786),(150,9187573055923462799528),(152,4462667441652123926058495919726737),(156,1089999768120098866),(160,1693489814769139825),(161,7674777890850203615367),(165,72845861093901949281116299),(167,12765664862997775466522),(169,1139514622124163105),(170,7464540824947335871627681333772336),(175,8966176092743968186543),(176,128657490829387),(177,886401642377635721902182555727),(179,1085494517749522601),(182,95661873954833),(184,131951059542065),(185,127006881947814),(188,1121523314097250473),(197,85772108693537),(198,129205167104175),(200,596755106768853766925153976380),(203,35737282224145),(213,1032515441575152628765896966170),(215,8302025739450220486801),(216,8043627195683057139855),(219,8043627195683594010775),(220,8356949506672030891834229574074393),(221,1085497267669598377),(226,4362567728),(227,1040455772025577518),(228,1544768760739840022),(231,10847144907794660253719),(232,36574286205931623916429337),(233,131954281414705),(237,1499256),(242,1040455770481967273),(243,53332488618016),(244,9003105606937009897652),(252,1085497266461343889),(255,626470506219332373586554446000),(264,100954271465316759145930766),(265,450641307349827296994112430094),(277,96218610016391),(281,6936818041062914310258),(282,102816619585650),(292,8633562665288907341866),(296,707145415577936006),(300,1842034374364004401),(301,126457662332999),(302,136905573990553),(304,56831271426894235342291427456484769871),(319,4868293345967603185066011176042632),(327,596758131813980357348623253679),(328,91282754745906969293742122),(330,13208904651218371756102),(334,105563586494497),(339,8929070911221920907410),(344,133605830647955),(348,139102986346675),(353,115461405974642),(360,16309346410),(362,15503081578),(364,62476251402708055010567876863376916520),(379,75264192533143952200892568),(381,64987289796530653948436616),(387,37783101309053563839307835),(389,1414163272303001642),(390,1414163272303001626),(399,8486322025807343861928),(403,435803256654173686345998860422),(406,8634058070593766932522),(407,532375878345234023470672797841),(409,569514684466392652439331405958),(411,12323366372182095224911),(415,544999332425220121),(430,9298276029017135185952),(431,35737819283488),(433,105565600006207),(434,1058448729051619497),(435,463901001343385614),(440,11806425149670160719904),(442,36573843357957120254591001),(443,8597218666330316988586),(444,1139513522210095258),(445,827014676889565655717609332750),(447,109412398870107956041179215),(461,846849518089030855946956030024),(463,127556637737062),(464,355825057190625294),(471,4665484109443757495728421985124487),(484,1049465170840576134),(485,436884901674221593),(491,123155772473377),(501,8486484121854260568154),(503,614090803558139187331616596134),(509,1058470171944280203),(511,1837521980254421017),(516,1504253408134668358),(521,8707921672962785812686),(523,129207784546474),(524,129207784546445),(529,12986944727088460570656),(533,4464548965584940433470),(538,96768767647783),(540,941366133386502310),(547,1837530776011939919),(549,106115490021536),(550,1139544862251368636),(555,4243165518152533000218),(557,4482848325663525781442146834940040),(559,29017319088589939268976656),(560,3383607),(561,132505379938511),(562,116562259992721),(566,8892272009660383592600),(571,72845344589573134576918664),(572,132506252378321),(576,9298240006267967610955),(580,16980582641),(583,79171347423311),(587,96768768565387),(589,1396218146784206886),(590,66498447197151379519078544),(603,1396179110363324454),(607,8633913992795529732231),(613,133605831155925),(615,465519862336850895076083253388),(618,871585958027008451779867836448),(622,12618608887587232473170),(627,119861331779735),(635,1837521980254511180),(638,32342566113845914806902846),(647,13872514559911175839769),(648,8966176069101917806726),(655,16980516984),(664,136903761952921),(678,138553095626845),(680,12987052816778924785689),(693,279249568330498086),(695,1085495067438088337),(698,1693419988130127897),(700,1139544312226996437),(701,1040455772629557383),(702,139103053766856),(703,121510733349021),(715,12987016787981636993041),(716,1589839392301080608),(731,102816552321087),(753,1008911879848984609),(772,65288156192370657376403591),(773,73450877460084016800678022),(775,1089974476467519658),(777,7084369463005371957271),(782,98967859093646),(788,9187577558973267247304),(799,71637525718743957326094478),(811,33853944816841031007215656),(820,36574175444400737622671392),(824,12765664863547799822362),(827,12765628834750780792858),(835,133605830926517),(849,15975961310911032279054),(850,8929205980172441542718),(862,12618009843415447429145),(869,132505379938449),(872,9298167937122211668057),(874,9298280542513307254996),(877,309521583996834510408291835966),(882,109417084915129649931706447),(890,8389369885),(903,3473470),(905,32989308665882),(906,216055242899462),(907,8966171565502290649262),(908,563016481593065532),(909,222652312666118),(910,224851335921670),(911,224853617901608),(914,436899746759032864),(915,3547451),(916,8560329705974331482318),(917,36574175493948579860832288),(920,1042418959786412277015595376678),(922,3514649),(923,1396214295138066470),(924,126447528566823),(925,1139544311555645621),(926,134155586912370),(927,42041399453615274471311982268812943408),(928,138554573168781),(929,3318049),(930,3350817),(931,102816485367922),(933,3539006),(934,3187043),(935,113259563843727),(936,3186983),(938,601707171445247329423250923675),(939,91281500191643177794797615),(940,3187015),(942,1855604549021794336),(944,13577312604387119996945),(945,33851841631294956146851856),(947,9150670541882943471783),(948,9298276025712023183453),(949,13651108582384393183282),(954,3547447),(956,3416379),(958,111829918476942290041921591),(960,1581176),(961,9335169514413695025309),(966,127558851780647),(967,3547457),(968,218258695880776),(969,195168951697480),(971,1932092074401251350),(972,1090000867430719627),(973,224306009833544),(974,1824024375511933004),(975,131955220553809),(976,4243233078742872473638),(977,76473745650166570851860680),(979,1020135437826175646525613916192),(980,416),(981,3088719),(982,1080969473349263407),(983,1085496715766096047),(984,3481935),(985,3514703),(986,123709622419609),(987,186372858675272),(989,3383639),(991,284755528881373903497283764246),(992,131954281685166),(993,3514711),(995,62870636662092568835793031),(996,3984978655114472964138),(999,3514715),(1000,594274090083935931278956806284),(1002,1085496717980950733),(1005,869298093920878737),(1008,8301958157414907936913),(1011,12987070831177367224352),(1013,65287897906425678936473735),(1014,3383655),(1015,3449191),(1016,932341891634372743),(1020,3416427),(1021,1842040971433844776),(1022,4612208498113751007292),(1023,1094498968627798197),(1025,8965964399368870273158),(1029,96722736381154319414050848),(1030,123158188490785),(1031,132505983885488),(1032,12987016787981637378080),(1034,98967926202513),(1035,3416435),(1036,3449203),(1037,1693419987324903511),(1040,64080669308865220405493903),(1041,299616854830509825973505589292),(1043,12987052816778052313120),(1044,37783396502000237560561704),(1045,7084252354570109820987),(1048,1139543209426722990),(1049,1139547061408858300),(1051,563009333223759931),(1052,72846304045474638944657577),(1053,846779546430816403),(1056,74962256293718159898493070),(1057,73753441109525380510212277),(1058,1135039612953886896),(1060,3440702),(1061,2629694),(1062,2809918),(1063,4612194984014522073136),(1064,8486524694388450672815),(1067,104581012674759272432328730),(1078,8929151952371149840465),(1084,4612231017211466842174),(1086,99517816004722),(1091,12885295136),(1097,111829881506892948957519927),(1100,9298239982624977420440),(1116,105565331505215),(1117,623987673340987277690309951520),(1118,517946396431958042),(1123,65289410557456870878118033),(1131,1058448728514699406),(1132,7896044216647773003834),(1135,76473487305652255388516522),(1141,8486466157489234174016),(1159,1117015867252736089),(1161,9150666047630171045977),(1176,109414243783225349371682914),(1183,56826413324833400558870668),(1188,100949475365906288218857546),(1190,9150621011627119288416),(1194,139104597278901),(1196,136349643186265),(1197,3449209),(1198,36574175471422335386771488),(1199,71032730812578761746538665),(1200,516155),(1201,119311441690777),(1203,16980476072),(1205,4464634536726706651168),(1206,13872496542763753201752),(1207,3383358),(1208,9150670557827942711496),(1209,1080981022584717456),(1210,66528238829630),(1212,436897547735777312),(1213,864725217342521376),(1214,131951059804241),(1216,3481959),(1217,309521583996816496009513918526),(1218,100617260703894),(1220,72846045642424522569351201),(1222,76171182131347190468714702),(1223,1117024664621293736),(1224,9150666051479267770566),(1225,931042135330241528719900909616),(1226,508963937866727472),(1227,1053962173196869770),(1228,1058448728514674830),(1230,1441214007527989280),(1231,3506238),(1232,8855301932278463569979),(1234,103367400792108542871592982),(1235,1098993770350174322),(1236,623995835472481667524687380634),(1237,4464548962835691454496),(1238,1094477525801844870),(1239,1441220604597854256),(1240,138555110105300),(1243,12885418031),(1244,28724166703),(1245,132505110650929),(1246,1058442681200550027),(1247,1139547611231568050),(1248,1581209),(1250,138553499271261),(1252,103914385932352),(1253,3514721),(1254,2892097),(1256,2744382),(1257,360331405597065230),(1259,3449143),(1260,8929066404873044705419),(1262,102814874558598),(1263,3383643),(1264,8265006121920630620221),(1265,1080987069696835665),(1267,1040432131049119914),(1270,3481903),(1271,67706930240855147390500897),(1272,3449175),(1273,8523413693231168536719),(1274,824255500577259655),(1275,981899631557959818),(1277,3547439),(1278,64685131804301781553561614),(1280,136345952133207),(1281,136354474958935),(1282,3579060206902842753046),(1283,3416445),(1285,213310893555784),(1286,12953485465),(1287,1121523315976298665),(1288,12215238719),(1290,1139516821147631770),(1292,97311141642272),(1295,1062978718233223343),(1298,9187573052624927580329),(1300,4612194984016132833342),(1301,3416411),(1305,1085494517078286505),(1306,1044962120432017583),(1308,1135009371148263485),(1309,292768064666468384),(1310,134156727894237),(1311,1950190584409219104),(1313,128650578813027),(1314,133056611278947),(1316,13577312602188029632529),(1317,8966135553199758000274),(1318,9150670557827942449320),(1319,1062962773569052753),(1322,3481969),(1325,1135030266030686301),(1326,8892371093803075444872),(1327,138554573168849),(1328,3383659),(1329,8929070911221921120426),(1330,1135039612953428137),(1331,98967791911054),(1332,76171477306278366437310632),(1333,68009751991577410062631048),(1334,129756332163184),(1335,66527433523262),(1336,12550840474),(1337,76171219011303095710113958),(1339,1474737),(1340,12550725786),(1341,3099395317538511470598),(1343,1693419988130209817),(1344,138555109056627),(1345,111834788881267204559659058),(1346,8633913992245169733770),(1347,131957099831405),(1348,1139543212648243404),(1349,108202661326189092844003375),(1350,9335169527061367455956),(1351,129207784136843),(1352,129207784038539),(1358,12617969311017995788313),(1359,76471494611385897223438368),(1360,3481963),(1362,96218677321870),(1365,139102986403949),(1366,9335147007963584495797),(1367,1085494517279613073),(1369,1139544860908855483),(1373,136904298930380),(1375,1094484123408851079),(1376,106115020226720),(1378,1094477526070321287),(1380,74960522106096258303393944),(1382,1094477526070509718),(1383,1094477526070542490),(1384,139104060383445),(1385,1085495067035623600),(1386,954875282531164297),(1387,977398780709625990),(1388,76171292793735102547345456),(1389,1094477526070411414),(1392,136905573990569),(1394,1135043461982658740),(1395,1094498968359362743),(1396,563016481593032766),(1397,436899747295903776),(1399,3948017612972844769342),(1400,111834271908550282834534450),(1401,27506161805062804009533446),(1402,127007620407462),(1406,113643491678320666228826199),(1407,1121528813870252208),(1408,105563586428961),(1410,134702725243050),(1412,11142698173774585741350),(1413,1139543212648005808),(1417,9335137998015349260457),(1418,299615645461887266240074211353),(1419,76473561196225635710099634),(1420,12618608887587232473110),(1423,1085494518957400233),(1425,12987624843750588809241),(1426,396364600662540310),(1427,3407934),(1428,139104597278888),(1429,4612122915973915475997),(1430,4612122917624927993888),(1431,563013732344234046),(1433,9187577559523492823249),(1434,1589839395724034140),(1435,29319661219450040407744537),(1436,1139531664957333621),(1438,34088551858198),(1439,1657439569421631592),(1440,108208011521560239842902054),(1441,6774919088359793276237139554197518),(1443,16711606452),(1446,15503999145),(1447,136904701657257),(1448,1139547611231649980),(1450,8560329705974331457736),(1451,614088988730388065260259180682),(1453,1121530463808970968),(1455,1085491219280551951),(1457,4462655053787590042416666524139660),(1460,83569393803297),(1461,1121528812326518960),(1462,130302598029450),(1463,1612416766616289350),(1464,73752592536779443454320793),(1465,8707921672962785788108),(1466,1139544312227045589),(1467,413),(1468,1581110),(1470,9298244509318174605513),(1471,851278747542053002),(1472,1121528814205984976),(1473,1396151622304153638),(1474,1139543209359564969),(1476,353),(1477,299615645535660739432410349608),(1478,2842686),(1481,9003105606939157643476),(1482,35738289045536),(1483,596758433233301074223645048864),(1487,2039872),(1488,1139540462862344379),(1489,139102986330280),(1490,85772108308513),(1491,2040001),(1492,35738289143840),(1493,2007217),(1496,409872651034017818),(1497,2039961),(1499,225331384385924658206408327174),(1500,76473450479738995181469900),(1502,1085463728604979342),(1505,71032730812578761813745834),(1506,9335151511563212128460),(1507,3579078221850369851421),(1508,75264524642109967228846280),(1510,1139543212648267957),(1511,544757697290793403921059741836),(1516,1094478076094775450),(1517,4169401060405654708286),(1518,139103053611165),(1520,132503232192657),(1521,9335169527061367455961),(1522,11806353092076257116185),(1523,1693419988130340905),(1527,1085473625686147217),(1529,8265010643115799937057),(1532,76171477315286115515269330),(1534,16644243545),(1538,846853145309220565352855535686),(1541,103916399558813),(1542,1008912431550955553),(1543,1139543212648169648),(1544,4169401058206027333664),(1548,1089975025887764626),(1549,8929066404872709161106),(1550,1139543212648243401),(1552,846779546028187787),(1555,11806479219254303875113),(1557,123158255501345),(1559,12618036865563303231567),(1560,1053945679448522926),(1561,63144820480378256494233441151901745212),(1563,73450914551752541345202310),(1564,13577366650333038239821),(1566,1499200),(1567,76472675203001665288912928),(1568,16980476085),(1570,123158188458017),(1572,8929061901822569136274),(1573,136903762043084),(1574,8560329705974532849870),(1576,76171514204273961841959128),(1577,9298280542513911234761),(1579,16711581849),(1581,1441220604597854240),(1582,562985691710447664),(1583,1139547609687875765),(1584,522480785270915134),(1589,136905372827817),(1593,102816619585704),(1594,132502963167313),(1596,34760417753075723381891134),(1598,136905573990580),(1599,1094478076094898330),(1600,1121529911972421813),(1602,8486339991271142645818),(1608,76473708765686172778922184),(1609,14020088512500852293692),(1610,1008927827197239452),(1611,93696068076206600116166678),(1612,117657945514073),(1613,7707625170669437038695704552898632),(1617,1139543212715114672),(1619,1044962121035997319),(1620,9335169527061703000269),(1622,12618090910408166268950),(1623,12618090910408166268998),(1626,1040445325188653191),(1627,1139547609687883957),(1628,136905372598441),(1631,1085494517279621265),(1634,284754017687187866719820660761),(1638,1117024664621359281),(1640,123158188392481),(1643,9298122867041077305433),(1645,1058448728716075162),(1651,11806479192865823432736),(1652,1747432393037717551),(1653,123709890822301),(1655,102816485294234),(1656,1085481872895901865),(1659,72846451542859436610936974),(1660,8043645170493577388096),(1661,72846377854976078946623630),(1662,136353803935833),(1663,69520134529876093897367686),(1665,1044962122311000233),(1669,1094478076094881962),(1670,8670987648019868237962),(1671,1094478076094660755),(1673,8117414157133615882380),(1678,1040428282691272873),(1680,544755278406032920444406988938),(1681,96218677100583),(1684,124258908258418),(1685,3288653839),(1686,1085494517682217105),(1690,13208386729564038815782),(1691,15772475506),(1693,1040450824424702118),(1695,932341891634348167),(1698,936862535503691847),(1700,127008760782983),(1702,6490680583568602322033173172912160),(1703,7505115550093248009750285254524978),(1706,8965964399369407144070),(1707,113259361722383),(1708,105560699969583),(1709,12322888959833724805134),(1710,4362567712),(1713,105563586043937),(1714,1135039063265132714),(1716,846779546095444138),(1718,12282298521),(1719,1499289),(1722,4464634536726975152160),(1723,109420848037343917704527946),(1725,8523328107792261324935),(1726,8523413693231168536710),(1727,1094503917638443174),(1728,12550840490),(1729,11745444009),(1730,9298212957725321977899),(1732,544997684231733310),(1734,1085495068646342832),(1736,138548934615072),(1737,1139543212648366256),(1739,12322906976431257542726),(1740,12322906976431257542670),(1742,16711688360),(1745,1581239),(1747,76473561182700542774075563),(1749,123709286916241),(1752,71032730812578761746538634),(1753,1058470170803527855),(1756,1135028616763613340),(1758,129205167055017),(1762,96768768532615),(1764,9335133471323024957615),(1765,1843278),(1767,1040455770549117063),(1768,123709286932626),(1769,1761376),(1770,9298280541963685331113),(1771,792729753027223687),(1772,6899893028269067485329),(1773,96217066512527),(1775,132503232192687),(1779,1908916),(1781,111225640025577860217970735),(1783,9298244509318174744777),(1784,1121528814205984944),(1785,3948013103325701980174),(1786,4612208489316584243260),(1790,123154966519841),(1791,1103511113872875695),(1792,1008925627905581208),(1795,1053944579198673062),(1798,824254950418817166),(1801,4464621029225822404656),(1804,76473745663672971553325268),(1806,1695834),(1807,522480784197009458),(1809,932341339932188806),(1810,12618554794363924963398),(1811,4280162589091381624882),(1812,62871780364736984255660168),(1813,13355924648408021327914),(1815,9298276030114096889970),(1816,1058449279075877039),(1818,9335137998014611202235),(1819,8892389116999019921579),(1823,1794144),(1824,1099011915513651410),(1826,3800425643785434152982),(1827,16711483545),(1828,9298140877039728304144),(1832,12322861933837510909966),(1834,35737282281489),(1837,139104933027954),(1843,16711360566),(1846,119857237680263),(1848,37782510950181813489213480),(1849,16443138216),(1850,119859250946183),(1852,508942496181903392),(1853,1085481323140030609),(1855,517946946456313882),(1856,37783101309056311812931632),(1858,136349643120727),(1862,105563317608481),(1865,284755528844466903997535723542),(1868,56825306493165181198278796),(1869,76471457997153916479946886),(1870,7084391982655930638369),(1872,32946770737707701399781392),(1874,563003285842886688),(1880,37783211944481458322128955),(1884,98967187734574),(1888,114852565058373786924490781),(1889,75264524642109967430238414),(1890,1661864000788856880),(1895,83567246057489),(1898,68723839295520),(1899,105561505357856),(1904,797205857883873312),(1905,1085490667378122897),(1907,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088121 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343410285f70bad 0x6ba07dc00503ae 0x17dc07185fb167e 0x175c326865d03b2) (w 0x2840338a910c8e 0x274077838d01f6 0xc6e580cd0026 0x25bc40387850b3e)) (q (w 0xc8c06d40678b36 0x1b4c2e3870b0312 0xec456b8387078a 0x25bc3c280130b3e) (w 0x7640b940e38b3a 0xf3c06187ac81df 0x80410386250cda 0x17041ec40fb8bf6))) (q (q (w 0x552021c0430182 0x201c3d68b011476 0x11ec021413392de 0x3dc2e084d28087) (w 0x23aa07bc1af0fa2 0x110c337842d04aa 0x4cc0218c9101ee 0xc8c1a6870101f6)) (q (w 0xf6c03084b1063a 0x192c3268009151e 0x175c32284171a1a 0x26e43d980e301de) (w 0x167c6e580cd113a 0x1674017896f100e 0x4c00181c100ce 0x356433740618b36)))) (q (q (q (w 0x31c0d4807a81f7 0x1dac43140c38186 0xa04061886d10c2 0x7c014898503fa) (w 0x142cd859d0b3e 0x30c3d641338886 0x17ec10082070cda 0x110c22981330bee)) (q (w 0xff4323864d01f6 0x75c3d488171b96 0x1468685d70b92 0x3242099c59b0b3e) (w 0x18409983850712 0x704066889d00ce 0x201c2cf80031b96 0x186017859b12de))) (q (q (w 0x19e0038e6d1835 0x10c2fb87ad0ead 0x36a099c59f0c36 0x110c07d40db9602) (w 0x4cc64880db01ee 0x175c326865d0e02 0x1740318a8f0f32 0x1e142588c1b02a2)) (q (w 0x1d2c4fd896f100e 0xd3403380e30646 0x33444e806111be 0x16746e580130382) (w 0xbc2cf859b0006 0x16fc2e087d080bb 0x1ec323870109a6 0x166c2cf838907fa))))) (q (q (q (q (w 0x1ee001834d0026 0x32445b6861b0085 0x36c021c07b151a 0x227400980d701ca) (w 0x25bc3c28dcb019a 0xc1a68323005e 0x167c0048d0d0bae 0x4c021407b8b36)) (q (w 0xd340178dcb019a 0x167c68685d70006 0xdc467c40438b36 0x10c4598b010d26) (w 0xc8414080e701b2 0x343405085c900f6 0x19c071805d0012 0x229c46f8323069a))) (q (q (w 0x22743d4881700c2 0x372c00981c1019a 0x25bc3c2859f0006 0x22c42ce802f0b36) (w 0x368c1a388de8087 0x174019804280bb 0x30a021c0030026 0x3ec00f82010886)) (q (w 0x26445aa89f31afa 0xcc4b788070b3e 0x37ac456401f8b3a 0x7c45188b500bb) (w 0x25bc4038b090386 0xcc3a589fb0522 0x1b4c1c388b10b3e 0x1c2c326865d0c7a)))) (q (q (q (w 0x33444e821b0e1a 0xc6e580130382 0x166c01780430412 0x17c451401f8b3e) (w 0x1e1400f83231162 0x334019896f113a 0x166c0018dcb0382 0x1a8c3a5401f8b3e)) (q (w 0x112c44e81b31aae 0x82400f8033068e 0x167c0e080cd0086 0x7e6e5859b0006) (w 0x7c1a582bf0e15 0x24e200fc0030026 0x922021c91f0f92 0xfac48e40618066))) (q (q (w 0x18448689210076 0x8243168b550086 0x198458281bf070a 0x1c3438581250c9a) (w 0xcc42487ef0bb2 0x10e019832c8077 0x110c27e8b4d1159 0x18601981890b8e)) (q (w 0x18403dcd5d1145 0x22bc19185d91b96 0x166c454859d114e 0x30e191807a80c3) (w 0x282030c01300c1 0x9ac033832100c6 0x3040648d6f0412 0x1ed432684250086)))))) (q (q (q (q (q (w 0xfc03085bf17c6 0x30c0c4829d1602 0xec1a6834b0382 0x372c00f80130006) (w 0x167c2ce859b005e 0xfc0fe80c88087 0x19e06788a280c3 0x109429a80611602)) (q (w 0x2f8c33083850712 0xd2c0e085bf0b82 0xc01d8323069a 0x372c00f80330026) (w 0x167c2ce859b005e 0x2c04019806680c3 0x3060c4807a80cf 0x4d406f82e31831))) (q (q (w 0x54c03d40c3807e 0x11d45e284d10186 0x19c06085c71b56 0xd340e0804300c2) (w 0x167c01d83230696 0x372c2ce859b0006 0xee009802f003e 0xae41bc81370039)) (q (w 0x198409283850712 0xcc5d08347114e 0x166c2cf801f0076 0x167401780030026) (w 0xc6c09b8058803b 0x1ea451580030b3e 0x24ea00fc59d0b36 0x22a43e489111c4e)))) (q (q (q (w 0x389c483403b8066 0x4e2021c8fb11fa 0xec1048a63163e 0xa045d182b90086) (w 0x1764001859f003e 0x1c2c354870d0c9a 0x74019859b0026 0x16c580401f8b3a)) (q (w 0x228c6ae803b853a 0x7c1a3834d0646 0x4c00e8ca90006 0x92c4bd401f805e) (w 0xc8c1a6803b1626 0x2f3438681c10bae 0x7c71a86591772 0x167c00e80331952))) (q (q (w 0xbc00180130b36 0x7e1918d5c803b 0xc1a3834d0076 0xc1a388a30026) (w 0xe2432f81ba8077 0xc1a581c10076 0xcc191836e8077 0xcc4ba88b48087)) (q (w 0x2c046d585c709ea 0xd34017801f0312 0x1aa41c48003068e 0xd1c45180130e0e) (w 0xe416840598006 0x1754454870f1542 0x19743808b930b92 0x16741c480590c9a))))) (q (q (q (q (w 0x372c019859b003a 0x22c4168805c8073 0xdbc3c58a55116a 0x96c14a40598066) (w 0x17645888b500b7 0x1e1402140618fda 0x57c4af85c900c2 0x18bc3268059113a)) (q (w 0xe433088a70b3e 0x166c1a581c10076 0xc017801d0646 0x3b1433740598b3a) (w 0x9546de889c80c3 0x6bc22188b100c2 0x198402c829d1602 0x7041a683230c9a))) (q (q (w 0xd1c01980130696 0xee01c803b0006 0x16614e80451601 0xec01c8b751752) (w 0xd3400983470066 0x228c00e83230006 0x21d201cc003068e 0xbc45a82ef067e)) (q (w 0x167445380330d52 0xe438586c70382 0x22b201dc013003a 0x22d416888b10e56) (w 0xa7c0db898480c3 0x16602c806080cf 0x72c39f85fd022d 0x227c45682550312)))) (q (q (q (w 0x22d416888b100c2 0x18bc32c8217113a 0x1c2c362803b1146 0x7401c870d0c9a) (w 0x1860098003005e 0x18414f875518fd 0x85c31e889d00b2 0x1b14326802f0b3a)) (q (w 0x166c001801d0e16 0x1964317803b1146 0x4c01c870d0cba 0xc6434b8bc28077) (w 0xc2cd859f0076 0x7400980390e16 0x28ac26b85428077 0xf8c3d48975167a))) (q (q (w 0xcc45488b5113e 0x166c6e588af114e 0x4dc18c82810b3a 0xe438586a9063a) (w 0xc017803b0026 0x1662298760805f 0xcc326859b0659 0xec009870d1b96)) (q (w 0xbe01c802f0412 0x19c6aa81fd1b89 0xbc14f89850e2e 0x1c2c36381c10076) (w 0x4c2cd801d0072 0x58c48d40038006 0x4e491891d121a 0x314a00ec2bf12a9))))))) (q (q (q (q (q (q (w 0x325c26f402f8d0a 0x18ca01cc7bb08c2 0x2bfa01dc407081a 0x3a030cdf1083a) (w 0x26b466d4067863e 0x1541cc8a7a8183 0xee424c84911c56 0x172c33b84330076)) (q (w 0x1ec41f18d9915de 0x267c3e7870f1542 0x29bc26c82cc8077 0x3361a18d0a8187) (w 0x22b2067c4810a79 0x10aa06bc4530426 0xd430440d98ab6 0x37e160818281b7))) (q (q (w 0x38e004807501f2 0x39e228819912f1 0x25e207bcda31889 0x334207dc92b1226) (w 0x2a040a041179b46 0x4ce7678854824b 0x2d5a09cc16d10a9 0x146d183ab01de)) (q (w 0x30f20a0c59f001e 0x4e62cf81170272 0x2640ee8a19048d 0x45c61e80330272) (w 0x81463941178b3e 0x19040a1413985ae 0x18ac3138d8108d2 0x50e2ea82050602)))) (q (q (q (w 0x5440b4816f0fa1 0x18ec56780710cf6 0x146d184410c82 0x1c655f8093000e) (w 0x54e496895d1255 0x54c2da8a3f0fc9 0x1c42218471115a 0x3dc48785d50286)) (q (w 0xa7c2cf800f1496 0x168c0038c3d1b46 0x1c644e81170126 0x3ec493895d1259) (w 0x11bc07b890f12f2 0x45c61e844308e2 0x208a07dc033113a 0x1b844a08227097a))) (q (q (w 0x1b8c4ae8be5172a 0x25bc412874b0f1e 0x22d44bc8aeb0816 0x22220a1c033187a) (w 0x54c0a1888b0cd2 0x243c07b8033187a 0x24cc33489268287 0x3dc4878143126e)) (q (w 0x117a0a1cc3d0066 0x25b41c9840d0d5a 0x32bc12a8e131bd6 0x384c7508dea82a7) (w 0x222428184f904aa 0x22c20aac03310fe 0x54a0afc5071b12 0x57c440888902aa))))) (q (q (q (q (w 0x229c45988ad116a 0x201c41281430b52 0x368c4dc896f0f86 0x227408b80a3187a) (w 0x168c03884290066 0xcc4b787a680e3 0x22d461e80f7121e 0x3c07d80710b3e)) (q (w 0x3bc4c740718b3e 0x1c41d58ca708e2 0x34b405840ef822e 0x190407b8e791162) (w 0x3bc220859f0282 0x1c41d58d7b0af6 0x24c61e8033113a 0x3dc5ca4071822e))) (q (q (w 0x774123824b187a 0xcc08b809300e2 0x1c47068d6d0b3e 0x1c605781170126) (w 0x24e4508c5b116d 0x23d2077c7c309bd 0x3de477885d0b2e 0x292c07280e115b5)) (q (w 0x33fa070c29f15ce 0x217a04bc005012e 0x355c1bd88e91caa 0x3ee019870f0f62) (w 0x45e6a481e11081 0x1ad44ba84b90ded 0x1e141b687fb0f36 0x19b4303896f106a)))) (q (q (q (w 0x20420a0c96f100e 0x22c20a1c99d139a 0x31820a9c8b71452 0x2bcc3f486b10b9a) (w 0x5561f283e30e36 0x31720afcac11bcd 0x82c414416392c2 0x157c2468aee82cb)) (q (w 0x85c6b2416d8066 0x155c224879a82e7 0x108c1ff8aeb12f2 0x2e520c9c99f1396) (w 0x141c54e4199849e 0x6560ca8bc68337 0x16d20dbc7fb1751 0x17da059c12f0166))) (q (q (w 0x30fa0ddc20103ea 0x56c64941bd8a0e 0x27446cb415b82ba 0x7662e5837e82bb) (w 0x282a0facda30231 0x387a0fdc5570ab2 0x2da444142018516 0x4a6094844c840f)) (q (w 0x27f2024c0491c51 0x243c0ff8a3304b6 0x1a046c6844308c6 0xafc36282fd040a) (w 0x44538119162e 0xc5c03e8ba71b46 0xcfa0ffc3471ad2 0x2e9c45388b50066)))))) (q (q (q (q (q (w 0x38c40ff844d0d52 0x7fe0008875068e 0x1f0c27085f704b5 0xcc28382cb0ee6) (w 0x9443a88b5113e 0xa044d682051a7e 0x9040ff8a1517b2 0x2e9c4538d69042a)) (q (w 0x46d18119068e 0x7043638b1683ff 0x82e53c81f7062e 0x410581ff048d) (w 0x7fe4e083471ad2 0x70406686c71b4d 0xd1c0ff827104d2 0x9a46e481c0819b))) (q (q (w 0x25e445541ff84e2 0x10e4340420b8066 0x122106c20503ee 0x2db40da8e6d08da) (w 0x29c400e816b192a 0xdf42d1820d0382 0x85441983471382 0x2e9c30782170252)) (q (w 0xd1c06681ff1b46 0x151c2d340498b3e 0x760018a71003a 0x6d43a7814d054d) (w 0x1a0412380bb0b4e 0x740e0820503ee 0x85c09480490006 0xdf45d3860f1382)))) (q (q (q (w 0x3341a38da303fe 0x126016800a803b 0x22b205dc0031155 0x227c45888b5162a) (w 0x229c44e8a1110ea 0x3366d18ba7003a 0x246c48f8d891245 0x155445984570a8e)) (q (w 0x29c45598b17026e 0x2b2441882bf0566 0xd1c6d188a70b6e 0x2e9c001890f003a) (w 0x1b1c14c8b1682d7 0x222408288ce83ff 0x17ec0858854841b 0xcc44e81cb06ea))) (q (q (w 0x83e00e88a7019a 0x42c10288310381 0x21bc10788668217 0x3345d3801d0216) (w 0x2cc11d40cd914a 0x1dcc4f687351396 0x2ce0e582cd0ee2 0x272c09780a50b69)) (q (w 0x2cc16687730e6a 0x62406688ad0396 0x243c0b58033113a 0x7d400e8003174e) (w 0x72427040a58176 0x29445681cb072a 0x2e9c4878033113a 0x7d400e88a70006))))) (q (q (q (q (w 0x2ce2aa8b38814b 0x368c44f80a510e9 0x13841c685f6814b 0xa0416587730f86) (w 0x17d205dcb131862 0xa0434b82cb004e 0x9e618844d0252 0x18f42f9838d1649)) (q (w 0x9c6bf860f1066 0x9d40fb82050176 0x9e6d18a11068e 0x25ac2da80390fb1) (w 0x3a4c45485a30f3e 0x69c45a88ab111e 0x7040ff88b31422 0x6cc4878119004e))) (q (q (w 0x2e9c0528b790312 0x20c46d188a7003a 0x243c08c80270382 0x2e9c00e88a70366) (w 0x9e5bc80a51b46 0x22a40e880b30f7d 0x1e0c43a851f1156 0x2de400e88a7036a)) (q (w 0x2e9c48780270312 0x1d7455940b39166 0x2ca01cc6a90072 0xcc05d40b383fe) (w 0x70413b861503ee 0x741a388a70166 0x2e9c48780a516f2 0x2960018da30232)))) (q (q (q (w 0x2844455897d12f1 0x9c0c48da3003a 0x2945d38003121e 0x63c01c8d74804f) (w 0x21d445a88ab111e 0x2de445387830232 0x15540ff88b30b6e 0x2b2448782bf1566)) (q (w 0xd1c0138ba71b46 0x115c454401d803a 0x22cc2db88a7003a 0x1554538813703fe) (w 0x368c56482bf1566 0xc1a38027174e 0x20c06a401d9382 0x9e21488cf10d6))) (q (q (w 0x3ba01cc7b31ab5 0x26fc45940a58916 0x2bbc3778c608167 0xcc3878aa10c66) (w 0x445940bb87c6 0x228c0b888868003 0xe1c6dc8044819b 0xb443548629070a)) (q (w 0x25bc41a8ec10df6 0x166c45b833b0dea 0x223c45188b10006 0x2c0414e852f0066) (w 0x263c3944045901a 0x181c2818a6e81ab 0x25bc3c288351866 0xc45b86f50676)))))))) (q (q (q (q (q (q (q (w 0x223c45188b1116a 0x2034019859d114e 0x181c5374045808a 0x1e6c12c836c8217) (w 0x1bd419d81908253 0xcc4478003116e 0x116451880d008a 0x4be00188a31b22)) (q (w 0x5ae08282070c25 0x22820c7c00d19a1 0x58e45188b702c6 0x2542d341918496) (w 0x104c07d41a7801e 0x110c2ce859f0bae 0x26bc45040fb8b36 0x274a0d9c8a3116e))) (q (q (w 0x94123889d1aae 0xcc2cf85f7071a 0x35c01341b59b96 0x22746ab87ad010a) (w 0x21606d81ea804f 0x31f206bc5c90d49 0x36e6d585bf0d82 0x3e20e4c5bf18f9)) (q (w 0x107c24e80790012 0x9c6e541d1979e 0x167c3a78d8d1332 0x7dc6bf81fd0886) (w 0x297a013c59d114e 0x348418a864708f2 0xc2cd859f13ee 0x26a20f5c5c30b76)))) (q (q (q (w 0xc10d81491b1a 0x9c07c81ea83eb 0x7441ac81f505ca 0x4bc00185bb1766) (w 0x7040fe85c305e2 0x72436086e701b6 0x22b401c875e804f 0x82444e82911aae)) (q (w 0x10746e58647143e 0x7d44fb802708e6 0x35fc45381d106b2 0xbc40fb81fd025e) (w 0x72436086e70382 0xc2ce859b0b3e 0x2ecc2e185bb0886 0x20840bf402781b6))) (q (q (w 0x167c10f8315048e 0xe62dd85c303a2 0x16742cf81b5075d 0xe46c1809d0c16) (w 0x80c0fb84430b3e 0x27c0fe8205025e 0xe620f83850b3a 0xe4004814916c5)) (q (w 0x4bc2e185bb083e 0x1f46ab8eb88073 0x2bd44cf87b306f6 0x1b046e58039090a) (w 0x7f457082e5108a 0x704178820503ee 0x110c019859d0b3e 0x9c06d8bb30b7e))))) (q (q (q (q (w 0x742013c0030b36 0x2b8409783590d82 0x36c01381c105e2 0x16fc2e185bb0006) (w 0x166c06b40279766 0x27c401540398066 0x46401c8b4f1092 0x2b8417286a9114e)) (q (w 0x166c2cf80270382 0x2ecc2df80330b3a 0x2f40728048804f 0x17ac2f480750172) (w 0x1a7c35081870302 0xe62e185bb025e 0x25bc3c2811f116d 0x134c25880e50302))) (q (q (w 0x11fc31480391b56 0x16ec00180330b36 0xaf415982eb0b86 0x167416e809f0576) (w 0xafc37583cf1766 0x265201cc5bf004e 0x110c01988b103a6 0xafc37585fb05d6)) (q (w 0x12601c85bf004e 0x3ec00383331139 0x134c0c5812f0962 0x2ccc23c8679093a) (w 0xe4024847316b6 0xaf415d82dd0dd6 0x9c0df82eb057e 0x16ec2ce859b0b3e)))) (q (q (q (w 0x9e5d985c30b7e 0x16a01cc64d0825 0xcc45a817115b2 0x22c442487ef1146) (w 0x229c22180330b3e 0x1b5c5c984790b92 0x16742cd80270006 0x61c20f849c8093)) (q (w 0x16ec02482bd0576 0x1be2024c12f0b86 0x17244578a070072 0x318442787a90656) (w 0x22dc45088b102e2 0x22a42498a811146 0x229c22180330b3e 0x9c459859b0006))) (q (q (w 0xe602484790b3a 0x22c402d837f05a1 0x12645a88b71152 0x212438787ef1542) (w 0xcc2cf8b930b92 0x372c2ce859b114e 0xc01389b108f2 0x227c249820080b7)) (q (w 0x22cc54088a91142 0xcc01c8da300b6 0xc2ce88a7004e 0xe340e340398b36) (w 0x37cc0ae88ad16be 0x193420988af148a 0x368c451832b0df2 0x1df4352889f0b92)))))) (q (q (q (q (q (w 0x22dc22186851502 0x166c454859f114a 0x212440c896f106a 0x16e0018033004e) (w 0x228c19580a718b5 0x9c4560861c813b 0x1f45af889d013a 0x1ecc02d88b30422)) (q (w 0xcc4b7899f0f0a 0x25cc45385c30886 0x215400188b70072 0x166c454859f114a) (w 0x211201cc59d1142 0x16e3d7827102be 0x267c12d87b30859 0x1594028409d85a2))) (q (q (w 0x53c29e808100fe 0x1ecc3e7828d085e 0x2a04249899f1c3e 0xcc2cf809d1166) (w 0x22dc01383030886 0x18bc2cd80031152 0x2d7c1b388ac80a3 0x19cc44e82090e52)) (q (w 0x104c6d9864b131a 0x22cc54086a50b92 0x167445380330b3e 0x227c2cd8003004e) (w 0x36cc2e4804880ff 0x1f46ab889d19ee 0x1fbc3d98aa11ab6 0x21244cf870f115a)))) (q (q (q (w 0x1441ed807f05a2 0x110c019859f0c5e 0x9c2ce88a70072 0x227c2cd800310aa) (w 0x17ec2e4872880a3 0x167c458815306fe 0x22dc22180330b3a 0x1fe2cd88a90006)) (q (w 0x17e42fd81c30185 0x275c453859f0e52 0xe34019859d1092 0x302c0f088028103) (w 0x176467d812f0bee 0x1fc02d8a330102 0x10bc03e8d57113a 0x1ecc55088ad071a))) (q (q (w 0x267c38784fd02ba 0x227c02888af02c2 0x166c2cf88b51152 0x170c22180030066) (w 0x9c2ce88a70072 0x18ca028c59f114a 0xf8c2e48aa10de2 0x38438789751752)) (q (w 0x368c45188a905a2 0x1fe2838ae880b7 0x65c2ea87850095 0x22cc070805b12de) (w 0x21d4099850700fe 0x215445b88b50066 0x1674453859b0006 0x372c6b78da31146))))) (q (q (q (q (w 0xe6013803900a2 0x22c417180d50249 0x1a942e4896f104a 0x11fc01388b31502) (w 0xc019859f0072 0x12e2ce88a70b36 0x19ac2b082271715 0xb6443c86f90cde)) (q (w 0x2f9c025889f050a 0x110c4598a811506 0x229c45488b7116a 0x201c6d584b31162) (w 0x20644b78835104a 0x166c01c847f1092 0xc019859d004e 0x19342098a868097))) (q (q (w 0xe423f859b0b3e 0x21d2028c003116e 0x22cc0258a810aea 0x25bc41288a7116a) (w 0xc019859d004e 0x17ec3948b408097 0x144337866b1a56 0x12c02482110b92)) (q (w 0x201c3f787b31542 0x25bc424899f0e1e 0x167c45488a71162 0xc019859d0b36) (w 0x11fc6e580270886 0x1aac63040278072 0x194c59740398926 0x1b2472040498ac2)))) (q (q (q (w 0x144c54f404b97f2 0x16e36388b280a3 0x22ca03fc5d31165 0x1a142ec4081935a) (w 0x27e25188b2813b 0x22ca053c4a51165 0x1b0445940b98956 0x30e15188b2817b)) (q (w 0x1b5206ac6850bad 0x2b3445940d78d0a 0x3e62bc88b281b7 0x22ca07dc68518a1) (w 0x132c459411f9726 0x54e3428c488293 0x22ca0afc68513b1 0x320445941719a1e))) (q (q (w 0x62e39d88b2830f 0x22ca0cbcb511165 0x6ac45941b59496 0x71e51288b28357) (w 0x22ca0e4c1e91165 0x2ab445941d18d0e 0x7ae72088b283d3 0x22ca0fac6851a9d)) (q (w 0x355445941ff8562 0x81e5ec88b28403 0x22ca107c7311165 0x1a143074213959e) (w 0x86e28888b2842b 0x22ca111ce191165 0x210c45942258ffe 0x4ae09588b28453))))))) (q (q (q (q (q (q (w 0x22ca116c68510ad 0x2b144594231947a 0x45608a88b28483 0x22ca01ec03d1165) (w 0x11c45940898112 0x84610888b2808f 0x22ca015c6850055 0x38445940c18182)) (q (w 0x90e61b88b281c3 0x22ca096c12d1165 0x4bc4594045808a 0x12e02588b2825f) (w 0x2b4a124c9a111c5 0x95e27983b30792 0x1f22131cc4b16b5 0xcc4cf42658066))) (q (q (w 0x344c0ab818284d3 0x60e0198c6082af 0xc942ab84590115 0x2e545d4897915d6) (w 0x9be4268cac8117 0x31a0d7c027035d 0xc2138c03f03fa 0x1fc11842758502)) (q (w 0xa0e245873c84ef 0x24c20b9c07f02e5 0x24408b81e10b92 0xa662ad8724852b) (w 0xb2214dc4550b5d 0x33420e7c2cb039e 0x21f4018429f981a 0x1bfc026848b0926)))) (q (q (q (w 0x22a42aa8c410cb2 0x10417d88a70b02 0x31140c48cd117ba 0x69c22042a18b1e) (w 0x69c5de42a3878e 0xb6c04282a5801e 0x10040e082a314ba 0x1b2c2c080090cb2)) (q (w 0x10417d80f10b1a 0x259c5ee8e7b0b1e 0x33445ee81891cf6 0x33c2042c2a1188a) (w 0x1b2c04281c104f2 0x2162c68cd117ba 0x214615835317dd 0x27045d240858312))) (q (q (w 0x21413cc80d1156 0x9e41a98988810b 0xe8c39c42a18312 0xa43ba8121059a) (w 0x3b8c66840298e96 0x31e408f4121988a 0x175445686ff114a 0x48465f86830ade)) (q (w 0x307429083d3114e 0x1604454803309ea 0x1b2c2c7838b188a 0x48613c8cd10b1a) (w 0x23c6ed87eb0141 0x324063817700ea 0x19d401483d8811f 0x2dc44f80fd1882))))) (q (q (q (q (w 0x9cc5f0889d05b6 0x1b2c0208121011e 0xcc0c48cd1188a 0x16342c7838b010a) (w 0x2704150402984f2 0x2eac22640298052 0xa41a9818906fa 0x23e5068bf2810b)) (q (w 0x1e04090c4ff1b11 0x22b40198001114e 0x23a0bbc8b11a6e 0x62444e87db053e) (w 0x154445a408f86a6 0x3c5d3879f10ea 0x1f6411785550b4a 0x21d213cc03312de))) (q (q (w 0x229c24986bd001e 0x1f0c11788a904f2 0x5dc0478033133e 0x368c44f8029010a) (w 0xf1c69d40858b02 0x162c04288aa811f 0xa74042c58b188a 0x228409d8cc482ef)) (q (w 0x223c2ce88a7003a 0x15542bb88751152 0x5dc6d1889f010a 0x4ee5d288aa803b) (w 0x9d200ec085003a 0x124c1cd40858d52 0x3120bbc1fb0eb2 0x9cc128c7c704a2)))) (q (q (q (w 0x82469182c884eb 0xa2c42489d7117a 0x2494574892284f3 0xc2a150c10504de) (w 0xa8e14584b7086a 0x178c4778e5510c9 0x184c73c820c854f 0x24b20b5cb3d02d6)) (q (w 0x3b0c017420d8ed2 0x185c06b42a99792 0x20ac47c40d7870e 0x159433842ad9472) (w 0xad627f86688563 0x267a15bc0331729 0x1b444a342b98f2e 0xab451c88d4857b))) (q (q (w 0x22c473c88a2855b 0xe241f884ac8583 0xb3e72288ac858b 0x1cf2168c1050599) (w 0x299453442d38d52 0x93c3c28d4c85b3 0x2e41618180849f 0x17ec1cf42c3828e)) (q (w 0x29bc0e1838d0bbe 0x1dd443a82d10336 0xcc4cf87c30e96 0x66e36c88a71d0a) (w 0x2ec2168c00d1bf9 0xb7e09b80330916 0xb7c0c38b8d0459 0xcc2cf88a502c2)))))) (q (q (q (q (q (w 0x340a16fc539026e 0xb8630a8d1d1c6e 0xbae2bf81470301 0xdbc12583231615) (w 0x7940e042ef86e6 0x1fc0b982170316 0x62e136824682e7 0xd6a08fc149023d)) (q (w 0x7fc0a841e593ba 0xbce7398d2883ff 0x20ea17ec0330e95 0x7540c542ff8692) (w 0x81e60582068317 0x169a180c6cb0cfd 0x4cc5d443038002 0x7f410180bf187a))) (q (q (w 0x277412081c105c6 0xc8c0b4816f0692 0x95a039c03300e6 0x2c8c43a40bf802e) (w 0x745408a7e82d3 0x25644b78aeb104a 0x762aa88b510ea 0x282099c1331145)) (q (w 0x31c064802500ea 0x33ac56a862307b2 0x2b842e380bd0b12 0x1f820b7c59f004e) (w 0xdc050806301c6 0x2aec03b80c9018a 0x7f40b785b90a4a 0x9c2cf812f0266)))) (q (q (q (w 0xbc462282f10312 0xb9408c82ce806f 0x22941158ad702f2 0x31142cf80330266) (w 0xbc400088a709ea 0x8cc04d4063806e 0xed40bd81c7141e 0x2b5431183d90192)) (q (w 0x4cc2c48ceb0456 0x167c09785c703fa 0x6fc0c48001004e 0x18c6228ae1017a) (w 0xde17a82f1006e 0xc8c497823313c1 0x38c40f280c080c7 0x96c15c40a1837e))) (q (q (w 0xb2c1408d290916 0x17541728119113e 0xcc2cf884913ae 0x417a88a70002) (w 0x2d342e486e4818b 0x22a40628b270ff2 0xc6ea8dcb0066 0x31c06e40c583fa)) (q (w 0xf641da8025048e 0x33ac31181f70406 0x167c0138cb90b8e 0x13d458c40dd8066) (w 0x21244f8859f01ba 0xb9408c40dd8066 0x7f409782f501ba 0x401b80c51a6e))))) (q (q (q (q (w 0x228c0e98b94818b 0x3140d48cb901bb 0xdc0978033004e 0x3161788001114e) (w 0x1e8c65c84370b4d 0x17dc04785330992 0x7dc10280471c02 0x23e00082f5018a)) (q (w 0x38e00081490445 0x11c071808f0ba9 0x2ea40b588c2811f 0x360c453889d1172) (w 0x2a24178803705ca 0x417a80c51c02 0x38c0478ad10c7a 0xa0426481970646))) (q (q (w 0x52602384c10166 0xb2c24582810165 0x4643dd846109be 0x1e1444f8001114e) (w 0x26dc45888a3133a 0x1f641b780f68167 0x5d4064896f0f0a 0x1c1c191835702f6)) (q (w 0x36f431e83630e12 0xb94059889d1b06 0x52429983cd07aa 0x38c0478a8903fa) (w 0x11c72d84f51c02 0xbd401b81bf0002 0x47a023c2f1018a 0x13d4596408f8002)))) (q (q (q (w 0x22ac45480370066 0x2ce02388b7018a 0x23e2071c047116d 0x1074635408b8116) (w 0x335c04540f79972 0x22e49788e7128a 0x23bc46e832b1751 0x40458b2d023f)) (q (w 0x1404758887a8293 0x52408f88a711b2 0x2372045c0010116 0xa643c788ef18b6) (w 0x335c4bc411f8e96 0x32e4221811f125e 0x2b8435480010116 0x229c2808b2c8117))) (q (q (w 0x12427b411f8002 0x22245758df50ff6 0x1aa40f6811f10f6 0x156c00088a715c2) (w 0x13543268b34823f 0x47c65c844318d6 0x229c57086a90ab6 0x11c05980330002)) (q (w 0x38c01b82f505e2 0xa9c44e411f9152 0x31ac36586631b7a 0x37207bccb901ee) (w 0x2e54031824b1bae 0x22746de89290ffa 0x23bc07b892b1cf2 0xcc04580e3023e))))))))) (q (q (q (q (q (q (q (q (w 0x2cc57086a9017a 0xbd406282f1008e 0x23e201bc8a9006e 0x11e49782bd0cd2) (w 0x22ea045c84b1015 0xcc04588ef09fe 0x2512045c8b5114e 0x229c27f87e7008e)) (q (w 0x11e019899f1396 0x18c1258d3f11fd 0x28a435a84470386 0x6dc1078ba9172a) (w 0x249c4a689290236 0x24bc46488ef1256 0x21244ad81ed008e 0xdc000808b0066))) (q (q (w 0xefc22a8c9a80c7 0x250c14c8b2d0c9e 0x251c496820d127a 0xcc5938a0700c6) (w 0x18e00080370116 0x11e01b8001008d 0x165c075884f0579 0x22e2d4819d08ba)) (q (w 0x193c0a084ff0535 0x21a4438886f1c92 0x1e3c4cf89cb0116 0x362045c0330e96) (w 0x23b447c885d08ba 0x4453808b11ee 0x10f44af408b8066 0x8946d981c111ae)))) (q (q (q (w 0x66438f40b38002 0x212205ec3610326 0x16c0f540dd8066 0x2ac1b9404b8096) (w 0xf8c0ae84330152 0x1d2c3c7870f0f62 0x102453d40ab8066 0xe8429e8543009e)) (q (w 0x124c28184f915e6 0x24c451404f8066 0x38e60582008127 0x2c05c82f30e79) (w 0x3ae03f811707f6 0x38fc2cd83d71355 0xcc2d088a7116a 0x14e40808e3f091e))) (q (q (w 0x14044bc40f79766 0x2294455887508a2 0xf5c2d088a70b46 0x2154019859b01ee) (w 0x1e7c24488b68237 0x2a3c0af411f8b46 0x1aa437d41419b62 0x1e8416384e28293)) (q (w 0x51474d415d8066 0x8ea0afc009000e 0xcc11c416b8066 0x5d6019823682df) (w 0xdca0bdc0330479 0xcc16541938066 0x66601982cc832f 0xb220cec03306dd))))) (q (q (q (q (w 0xcc57541b78066 0x7960198ae8838f 0x25d20f5c0331679 0xcc5ed42018066) (w 0x88e019870e841f 0x31e211bc033172d 0xcc67342398066 0x8f601989788477)) (q (w 0xe8212bc0330f41 0xcc2b5429b8066 0xaf60198d88854f 0x29ba163c0331305) (w 0xcc59542c98066 0xb360198c108597 0x30fa167c0330cd1 0xcc07442f38066))) (q (q (w 0xc2601986da81d3 0x3912187c03310f1 0xcc3fe43118066 0xc66019880a862b) (w 0x387a18ec03309f9 0xcc076431f8066 0xee019803a81db 0x362190c033165d)) (q (w 0xcc0aa40d98066 0x39e01980e682ab 0x6520dec0330379 0xcc74041958066) (w 0x12601980488653 0xe2094c0330251 0xcc02840398066 0x6e601981b880a3)))) (q (q (q (w 0xb02085c0330215 0xcc15a42c18066 0x4860198120856b 0x9ba15cc0330571) (w 0xcc13c426f8066 0xa66019829884f3 0xa820e7c033039d 0xcc12742a18066)) (q (w 0xbbe01982ee849f 0x389a00ec0330039 0x1cc10940338066 0x80404281ea80e7) (w 0x60008224810b 0x376204dc1bf0135 0x12fc7034213902a 0xa3e14785d4844b))) (q (q (w 0x88a196c30f1169 0x3ba198cd351302 0x8040f582690d16 0x1a2c0cb40ef820a) (w 0x264c47241978dc2 0x71440388250656 0x8445a1433396ee 0x9a43d988a70196)) (q (w 0x17f41998d848197 0x95445a88ad02de 0x1d041fe86471146 0x227410e84cf00ee) (w 0x22c4065822b0352 0x1a046e5822313da 0x81417180c50bee 0x4bc0e0835903fa)))))) (q (q (q (q (q (w 0x8416b81530566 0x368c03e8023004a 0x167c0138007000a 0x16742cd8e750006) (w 0x9544fa889c804b 0x32e6d181630496 0x21ec47b85070579 0x368c45880cb11e2)) (q (w 0x942ce88a71ade 0xe469b40cb8006 0x167c1f78a850b92 0x22720a9c59d114e) (w 0x2ddc0a9878500be 0x22d445488b10656 0x78c61e88b71142 0xc2cd80050196))) (q (q (w 0x26ec4d74025804a 0x35bc02fce850592 0x9c45a8b770f0a 0x22dc012859d114e) (w 0x964508003187a 0x2ddc3c2805f1169 0x96057802480bf 0xa040018a810065)) (q (w 0x78c173811105ae 0x22dc28781da8067 0x21d45bb88250006 0x22a42ce88a70066) (w 0x58431c40338b36 0x1e1453088af114a 0x139c2e381890326 0xaec15f80310452)))) (q (q (q (w 0x9c6e28a670496 0x90411a8c3d0b3e 0x17240f180db1a6e 0x8242ce859b01c2) (w 0xcc097802500e6 0x34dc039821f1b46 0x146d18033025e 0xac4534033804a)) (q (w 0x44613487c30197 0x4420a9c5d501c2 0x3744018411181fa 0x7044b882bf070e) (w 0x9c6d187c103fa 0x355c35182fc82c7 0x2bc0b1867f14d6 0x4bc03982090c7a))) (q (q (w 0x54c088823501c2 0x368c07e801b0042 0x1674013859b000e 0x167c019822f004a) (w 0x92c5848a6c8037 0x18f417e82a713f6 0x1cc0e185d50412 0x368c06d80e1025e)) (q (w 0x942ce80270b36 0x9fa039c01b0066 0x368c06881d70046 0x3240d488988223) (w 0x1f04639820305c6 0x25c4148811105ae 0x368c5b983850832 0x8bc01280270006))))) (q (q (q (q (w 0x82417e89fb0036 0xcc03980d51a1a 0x3262cf80050b36 0xa443a081a9099d) (w 0x7f417186811132 0xa4c6398b7f062e 0x146d182d70272 0x940138003000e)) (q (w 0xbf44fd801b045e 0x355a088c2090b3e 0x5ec0a8824b14d6 0x3440118a7902ea) (w 0x82406481110386 0x9c00380051a1a 0x27ec06a822f004a 0xcc2cd807305fa))) (q (q (w 0x4940fa40238b3e 0x7f44c2828105b2 0x14011821f0162 0x6c11780250006) (w 0x37440c8b77104a 0x6e05780730066 0x3f416b828115e1 0x2442011c1dd134a)) (q (w 0x4c011891703b2 0x6c44e8dcb1162 0x260413487c3115a 0x37440c82231542) (w 0xcc2ce85d501c2 0x9405780030b36 0xb5c07e80ca8027 0x1f0c123826d18e6)))) (q (q (q (w 0x377a011c1dd04d2 0x8416b82d90526 0x38405780130046 0x167c2cd80030baa) (w 0x77401980250b3a 0x902009c01b113a 0x4c6d8899901aa 0xcc00d889d03ba)) (q (w 0x142cd859f004a 0x30bc3548282800b 0x154186401392da 0x399c45a401b8616) (w 0x6aa010c7191cfe 0x8438987a90502 0x228445b855b1d1a 0x8645b88a11dce))) (q (q (w 0xe1c0a3857f0aa5 0x3a340c482508047 0x16a46688ddb1ac6 0xce13682e0804b) (w 0x20dc22286b70cad 0x364100832b038a 0x228445488a30ab6 0x79405380a10046)) (q (w 0x18bc3338d93116e 0xbd445a84ff03da 0x244746826d1ac6 0x2544528ddb011a) (w 0x81445385a919a2 0x1f0c0f282608047 0x13fc06c82690f66 0x1ce1028d9280ab))))))) (q (q (q (q (q (q (w 0x110c23880551149 0xbd445a84b3018e 0x334401f8073116e 0x9b40c48e8d0b52) (w 0xbac539835880ab 0x2461c3826d037e 0x7dc04883fd0045 0x1cc04a808d1bb6)) (q (w 0x358c01f847701ea 0x6247468cd104da 0x22b2011c2050b52 0x229c011818b00aa) (w 0x376c08983268047 0x8c28c82fb026a 0x3a3401f847701ea 0x16a4668826d1ac6))) (q (q (w 0xfc23b806b0312 0x9b46688e8d1ac6 0xa6a011c5a90312 0x1c344e24055872a) (w 0x368c443406b8aaa 0x1e7c0f340738496 0x1cc1e5889e8123 0x9ec00788a310ea)) (q (w 0x11443cf885504e6 0x16944528b890b66 0x1ce125859d1156 0x1c2a050c35514ed) (w 0x27142aa80a11756 0x22ac454855d111e 0x1ce2d0859d00e6 0x22d44ac801d05e5)))) (q (q (q (w 0x169418182e305ca 0x2862ce88ab0b42 0x223c33789c91555 0x2ddc2aa855d100e) (w 0x1bb4458879f03ce 0x8f44e08958814f 0x14443a40b19156 0x7045608351035a)) (q (w 0x18cc2e588ad02ce 0x215432688af02c2 0x110c2288a4f181e 0x22941118aa10162) (w 0x122428f83031156 0xadc45180a70163 0x22ac2d088a90b4a 0x2562053c0730b3a))) (q (q (w 0x27241be81a3174e 0xb340f3855d111e 0x228c05888b10f3e 0x1bb445588a51152) (w 0x73c2ee868e8163 0x84a063c285036e 0x14ec18f40c982be 0x22841928287061a)) (q (w 0xaac063889f0192 0x7ec3cd875104b2 0x1934354866b0782 0x1dd439388190e16) (w 0x155c2ac806b100e 0xbf406e888f0aaa 0xb340ca81e716ee 0x227412f88ab1152))))) (q (q (q (q (w 0x1e7c0e9801f04aa 0x22ac45283031162 0x1cc05380b106d2 0x1ae2d285a10b3a) (w 0x1d9410085090f21 0x209c3b18267055e 0x35744e582270846 0x1a2431940c784d2)) (q (w 0x2e0c45781610c9a 0x7bc17786df1946 0x2094550832303e6 0x3574063878f0eea) (w 0x22a417e8b770446 0xc0c33388ab114a 0x31e28f80b1113e 0x914063807d1ca1))) (q (q (w 0x9940078209045e 0x22bc0b0864d10ea 0xc8c1778ca300a2 0xbf46ae87b30f1e) (w 0x22ac45288a904d2 0x22b2028c51f0162 0x18cc10485cb13ce 0x31e1118aa104ca)) (q (w 0x31a064c2bb1945 0x193432c88af02c2 0x21d2063c8a90192 0x2274007824d017a) (w 0x2840e082ab018e 0x2c445588a51152 0x29c03580510606 0x16942d0859d00e6)))) (q (q (q (w 0x1a6159806880a3 0x1ae4f381df0432 0x26f441b8db11141 0x114452788550c9a) (w 0xc0c03580d50532 0x15342d288a51152 0x22dc2ce88ab0b42 0x1cc6d188a300a2)) (q (w 0xcc4695803a80d7 0x77c03280688077 0x21142fd803b115a 0x22a4181806b115e) (w 0x153403985a5114a 0x167445585a100a2 0x2a044ac8d7480cb 0xc0c17282e3116a))) (q (q (w 0x1684028854d0b4a 0x702034c59d1156 0x2f2032c06900ca 0x93443a8d5d066a) (w 0x22a4032889d001e 0x22ac2d085a5114a 0x228c02888b70b3a 0x15342d280911b46)) (q (w 0x1442ce88ab0b42 0x1a66d988a080cb 0xec03684b7115e 0x22b406a837703de) (w 0x1acc1138aff0ec6 0xc3c19086fd116a 0x1dd4340864d0bf6 0x11443cf8a4f106a)))))) (q (q (q (q (q (w 0x2ddc17e8443089e 0x227444f88a50532 0x18603082628077 0x1694454803b0605) (w 0x22ac2d0854d00e6 0x19402888b70b3a 0x142c1278b9e8077 0x21d41ae8449088a)) (q (w 0x3c14c81c716ee 0x2294454803b045e 0x22ac2d0854d0b4a 0xee02888b70b3a) (w 0xee01d82b7173d 0x196187808703cd 0x22dc032803b1169 0x22ac03980510a9a))) (q (q (w 0x16942ce85a10606 0x110c57f879e8077 0x1962aa82f280a3 0xc6a035c815048d) (w 0x1c17482971d3a 0x24fc03b82fa80db 0x2034668803f01e2 0x624036844b0382)) (q (w 0x1b62ce8dd30076 0x3344005822b0381 0x6242258073801e 0x1dc11f89ee810f) (w 0x8542748963005a 0x44c01a82db016e 0xba46ed880d0016 0x16941818087053e)))) (q (q (q (w 0x3c01d81890b42 0x2032016c06d0b3a 0xec0168c211382 0x2da016c59d001e) (w 0x6ca01ac113006a 0x201c337864d1882 0x92c0168b770f0a 0x9cc458844f102a)) (q (w 0x3c4e088a519a2 0x374c01d859d0b4a 0xafc5b8838a80db 0x21e0728963118e) (w 0x2fc03087191169 0x2c25084cd021e 0x22dc01a85910656 0xc0c0148017101e))) (q (q (w 0xb44508cd10312 0xec4e088a300da 0x16942d085550b3a 0xa8c1b581b2802f) (w 0x2c08788c717ba 0x1e143ba8727006a 0x83c5bb82fd09ea 0x6242aa80171162)) (q (w 0xb44508cd1114a 0x228c40680f300da 0xec44f8dd31382 0x1694181800f05b6) (w 0x21a00bc59d0b42 0x2d40c08077021e 0x1684079801702ae 0x3344406802d0312))))) (q (q (q (q (w 0x5e01d859d1382 0x62403b832f0381 0x5c0398cd1101a 0xa62ce803b1382) (w 0x3a6409b80211151 0x43c22d804117ba 0x55c66880f100da 0x16840c4802d0052)) (q (w 0x2704406801700e6 0x5e2ce803b1ba6 0x106c02080f50715 0x944f7817d01a6) (w 0x2403a808d092e 0x2034668806d002e 0x374c01d81891382 0x70200bc59d001e))) (q (q (w 0x27bc0bf803f01e6 0x1d40468189092e 0x2052010c80d19a2 0x2704668800f0576) (w 0x9601d859d002e 0x70415182e3113d 0xc8c007834d1142 0x169418189c1101a)) (q (w 0x942ce803b0b42 0x1c9c3ba80170576 0x22dc2ad8c92804b 0xbf45bb8835004a) (w 0xc0c00b88a90646 0x16942d0859d1ba6 0x9462b88b4804b 0x1c2a00bc0170576)))) (q (q (q (w 0x743548a811392 0x22d44ac820103ca 0x311409d8ba716d2 0xc0c01d8dd3002e) (w 0x5e2d285a10b3a 0xc200ec2bd1161 0x1f82012c2bf0566 0x171a014c07701be)) (q (w 0x31d4164402d802a 0x10c3854035847a 0x25ac3f286a90f1e 0x5c453403b8b6a) (w 0x22ac00b8c98807f 0x10e2e48b6e8083 0x2ff45a382dd17f9 0x227c14581ea80c3))) (q (q (w 0x5c03081191142 0xe5c1468bb680db 0x124c0a782b903d6 0x167c454889f114a) (w 0x229c2cd82690f9e 0x5e444e4075802e 0xc8c178807a80ef 0x7ac140831b0382)) (q (w 0x1d409b8a71113e 0x4645fe84fb00da 0x10400b8061114e 0x35c00a406d90ea) (w 0x167c00181270056 0x13d401381890b8e 0x1b445382690f86 0x2ff4020859b002e)))))))) (q (q (q (q (q (w 0x15843c9406d90ea 0x22c437283070b9e 0x176c0968d3705aa 0x228a03ac8b71152) (w 0x22dc4508ed51b3a 0x166c5fe80c50006 0x2b203dc04100da 0x702043c59b018a)) (q (w 0x34dc37285c90002 0x166c45480c5025a 0x2362cf88a50006 0xae424581870381) (w 0x1ea43fc808d04b6 0xfc03d80870232 0x13d400b8bfd018a 0x1b4020859f0b36))) (q (q (w 0xc4182814880f7 0xae4579848b0a82 0x664456825b039a 0x20d43fc877500ea) (w 0xbf414082890f9e 0x7ac1348b770f52 0x22944508061113e 0x167c00188a9116e)) (q (w 0x9c0c485c70aaa 0x13ec282812709ea 0x31400b807b114e 0x1b4020859b17fa) (w 0x22b412d804280c3 0x3674046812b05ee 0xa043fc87ef1816 0x7ac3d480dd1b72)))) (q (q (q (w 0x184043889f002a 0x166c0938bfd018a 0x229c036859f0006 0x1ec0c485c7002e) (w 0x21d427a8041004e 0x6f42aa81688083 0x22d437086ab116e 0x9a44e58041187a)) (q (w 0x5c4538b77104a 0x19603281c680c3 0x1b645a80ef113d 0x5c0208061114e) (w 0x31146d1806c80c3 0x5c0208061114e 0x1b62cc87e680c3 0x71c10086f31ab9))) (q (q (w 0x19603288b680eb 0x22d4451804100ea 0x14a03ac8ab1b46 0x28d42f7889d0b92) (w 0x368c622807480a7 0x122c042889e80eb 0x229c020811909be 0x18413487c3002e)) (q (w 0x212030c8b500ea 0x22d403ac269014a 0x2160f288b680f7 0x1040308003116a) (w 0x23a418888f0810f 0x231418888ca811b 0x32146e540918b3e 0x1e1445b84e118b6))))) (q (q (q (w 0x1041348b770f86 0x7c10d40a18006 0x23409780050142 0x1042cf8d371b46) (w 0x23669b80410122 0x2ddc45181b90039 0x23408c88ad1b46 0x5c0438d37116a)) (q (w 0x104030803f004e 0xc2cd82a0803b 0x104030803f003a 0xfc00e810500f6) (w 0xc44456401d8082 0x38c450407b914a 0x22c4340805f03fa 0x228c16482bd0bf6))) (q (q (w 0x1402288b7115a 0x34dc45a80271b46 0x5c00e88a7010e 0x7602080610006) (w 0x229c2cf804100f5 0x74046c0170232 0x7603080871a6e 0x228203ac075113d)) (q (w 0xe342458053134e 0x17ec35484e109be 0xb2410087c30ff2 0xfc45782690f52) (w 0x22a4452807b00ea 0x22d4043859b0b3e 0x104030801d007e 0xa7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,124257364779122),(1,2072801),(2,15100993671),(6,102816082436129),(7,15033811097),(8,1824007880823758854),(9,62480652945560966867165760774480781391),(10,15101305032),(11,215),(12,4787230566592869173743951543910560),(13,1414163272303001611),(14,136355213672473),(15,12684107808),(16,554663635604271621815837745185),(17,72846451466283398330064929),(18,14094344306),(19,1843409),(20,557139516162480238034152538257),(21,103371644061222677013782550),(22,1013428677374443680),(23,9298280541962477576307),(24,134154512908402),(25,1085496718316134569),(26,8892123343589384847392),(27,136903828775026),(28,4612231017210795745367),(29,626464155263030187089012989984),(30,1139531664151781490),(31,86),(32,1245273),(33,1612416774937829446),(34,105563586183201),(35,343044507239979069757046205264418872975392),(36,563013732679770189),(37,9150643533480057020530),(38,1053962173397303378),(39,471006293541859169428238257925715126272006),(40,9187518993482788905041),(41,136349642596374),(42,463918595677175822),(43,1085463728873414798),(44,13577312604387052888081),(45,139104664068210),(46,108208011521560239305146455),(47,614091104940710548289591189563),(48,136354475474969),(49,23021327190482545009671103527367329293533671284768),(50,4575337519167100690464),(51,69521499588938100039286937),(52,1058470170803429434),(53,810744151335379086),(54,37782510941183410327478304),(55,563012083009683516),(56,963884132261617799),(57,67706930258875593616605217),(59,1121523314097201198),(63,129208120270962),(64,842271545871089778),(66,138546586214488),(67,136349643333657),(68,981887535251947634),(69,343045836670798950708513444581519040839720),(70,126458938179736),(71,1099002568523849842),(73,1441290432110084128),(75,8486434621845811880075),(77,8634098645877877235881),(78,15705333875),(79,120410819158130),(85,3948013102775342211089),(86,16711606440),(87,2039991),(89,8670987648018593210482),(92,120410684416114),(93,37783175096033157212422223),(96,71031291772857637833588850),(97,102816350888050),(102,131954281414688),(103,7018337717187497962871710070562898),(106,15436898419),(107,9298280536464919437427),(109,842273746773524594),(110,420),(112,8338910223695779127410),(113,6899906534668695027826),(115,436897547668365329),(116,11806758476523107786784),(117,614090803705735660666128498802),(118,74962256289195864613060640),(123,120406993477776),(124,1139540462795399282),(125,76171514199764863985320051),(128,737358),(133,66528037503049),(138,9334894770645156020338),(139,9150666051479267565703),(140,117659959230487),(141,14698119312),(142,34759827421229969580310534),(143,1121516712060788817),(144,544997684231807063),(148,792315780396442806751290949684),(149,68312463232980814893826162),(151,123707944304754),(152,4462667441652123926058495919726737),(153,105563317993505),(160,581900130816645216228114554995),(161,34155733468823776118824992),(165,72845861093901949281116299),(167,12765664862997775466522),(170,20771520163811004558456401839370944518),(173,114852565094406978030247963),(174,6936868843000473018281953585455155),(176,128657490829387),(178,2535600817310994151401200980156456),(181,1360113478899384334),(182,4612167953621134778447),(184,846779544618819698),(185,8855495628299160641650),(187,56826829549478661405584010258208637000),(193,63779392733266),(197,1085494515534733454),(198,129205167104175),(199,1008911882198048801),(200,138551351525553),(201,175926222913568),(203,931024605758256128664122351638),(205,117657945710647),(206,175926223011872),(211,8265123247398658908303),(215,1013430876128878737),(216,8043627195683057139855),(217,1441290432110084144),(218,8338910223695174844530),(219,170427993702438),(221,127006882013353),(227,53332488683552),(228,9003029023752843591794),(231,93702598165046504173453352),(232,124257498996850),(242,68727597850712),(244,9335133493863080435826),(245,3691397142),(252,1085497266461343889),(255,8338910191807794069618),(256,8121122904),(259,842265499832369266),(261,123151208546336),(262,9298276029017134923869),(273,424),(274,1053944579198673031),(276,73752629421246646180028530),(277,96218610016391),(278,104580717454789895864901658),(280,134155587002482),(281,6936818041062914310258),(282,102816619585650),(283,72846488431799447537066016),(284,4243215057748501389391),(285,1441220604597805088),(286,53332220182560),(289,71032915262005098922950770),(292,8855301948774091194429),(299,517972787932479526),(301,126457662332999),(302,136905573990553),(306,486447589735653418),(308,428),(311,517963990832963606),(312,7674606730971398152334),(314,4888575750432803563758522981294222),(315,1099007517198622834),(316,6457000000171308146714),(327,72846267156486791007436975),(330,7342846367325462602934717669802091),(334,105563586494497),(338,72846045755028807307436177),(340,623997044324473768516387455091),(342,1135012671697158205),(344,104576695600647841765367834),(346,4464621025927757307936),(347,4362469408),(352,131954280620064),(353,544759812652633238847762882674),(354,7896156836882275721362),(355,37783396483986388673036367),(356,8121024600),(357,563003285641101341),(359,4464621025927824416800),(360,1008909132612771873),(361,124258907758706),(362,15503081578),(367,616564870026443938522305618007),(382,432),(383,842272646657949843),(384,1085497266796888209),(385,123159933730930),(388,37783396483988587696324687),(389,1414163272303001642),(392,463919145969901590),(394,563013732679901244),(396,11806974655902626881568),(398,3948067152569081397327),(404,4612194984015663063088),(406,1116961434783023196),(411,12323366372182095224911),(431,35737819283488),(434,1058448729051619497),(485,436884901674221593),(503,614090803558139187331616596134),(509,1058470171944280203),(516,1504253408134668358),(550,1139544862251368636),(562,116562259992721),(580,16980582641),(589,1396218146784206886),(603,1396179110363324454),(622,12618608887587232473170),(635,1837521980254511180),(664,136903761952921),(702,139103053766856),(703,121510733349021),(799,71637525718743957326094478),(869,132505379938449),(882,109417084915129649931706447),(906,216055242899462),(910,224851335921670),(923,1396214295138066470),(926,134155586912370),(929,3318049),(930,3350817),(931,102816485367922),(934,3187043),(947,9150670541882943471783),(954,3547447),(956,3416379),(958,111829918476942290041921591),(966,127558851780647),(967,3547457),(973,224306009833544),(974,1824024375511933004),(975,131955220553809),(980,416),(981,3088719),(984,3481935),(985,3514703),(986,123709622419609),(987,186372858675272),(993,3514711),(999,3514715),(1002,1085496717980950733),(1015,3449191),(1016,932341891634372743),(1020,3416427),(1030,123158188490785),(1034,98967926202513),(1035,3416435),(1037,1693419987324903511),(1051,563009333223759931),(1052,72846304045474638944657577),(1058,1135039612953886896),(1064,8486524694388450672815),(1097,111829881506892948957519927),(1131,1058448728514699406),(1188,100949475365906288218857546),(1197,3449209),(1208,9150670557827942711496),(1218,100617260703894),(1223,1117024664621293736),(1227,1053962173196869770),(1246,1058442681200550027),(1248,1581209),(1250,138553499271261),(1259,3449143),(1262,102814874558598),(1263,3383643),(1265,1080987069696835665),(1272,3449175),(1277,3547439),(1280,136345952133207),(1281,136354474958935),(1282,3579060206902842753046),(1295,1062978718233223343),(1301,3416411),(1305,1085494517078286505),(1313,128650578813027),(1316,13577312602188029632529),(1318,9150670557827942449320),(1325,1135030266030686301),(1331,98967791911054),(1332,76171477306278366437310632),(1336,12550840474),(1344,138555109056627),(1347,131957099831405),(1349,108202661326189092844003375),(1362,96218677321870),(1367,1085494517279613073),(1373,136904298930380),(1394,1135043461982658740),(1406,113643491678320666228826199),(1407,1121528813870252208),(1428,139104597278888),(1435,29319661219450040407744537),(1443,16711606452),(1450,8560329705974331457736),(1461,1121528812326518960),(1467,413),(1470,9298244509318174605513),(1472,1121528814205984976),(1474,1139543209359564969),(1489,139102986330280),(1491,2040001),(1497,2039961),(1502,1085463728604979342),(1520,132503232192657),(1538,846853145309220565352855535686),(1541,103916399558813),(1552,846779546028187787),(1555,11806479219254303875113),(1564,13577366650333038239821),(1570,123158188458017),(1574,8560329705974532849870),(1583,1139547609687875765),(1623,12618090910408166268998),(1626,1040445325188653191),(1627,1139547609687883957),(1638,1117024664621359281),(1640,123158188392481),(1645,1058448728716075162),(1652,1747432393037717551),(1655,102816485294234),(1662,136353803935833),(1691,15772475506),(1698,936862535503691847),(1710,4362567712),(1718,12282298521),(1719,1499289),(1723,109420848037343917704527946),(1726,8523413693231168536710),(1745,1581239),(1753,1058470170803527855),(1765,1843278),(1767,1040455770549117063),(1771,792729753027223687),(1775,132503232192687),(1783,9298244509318174744777),(1791,1103511113872875695),(1795,1053944579198673062),(1798,824254950418817166),(1806,1695834),(1809,932341339932188806),(1810,12618554794363924963398),(1813,13355924648408021327914),(1815,9298276030114096889970),(1823,1794144),(1827,16711483545),(1848,37782510950181813489213480),(1874,563003285842886688),(1898,68723839295520),(1899,105561505357856),(1904,797205857883873312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088121 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20dc08585610251 0xcac02f8a871162 0x2294457816d004e 0x1adc5bb87851152) (w 0x167c45b88a30402 0x74020803f116a 0x76030859b0006 0x228411a898501c5)) (q (w 0x3f408c8005003a 0x21c00b812f00a6 0x66c44f401d80c2 0x22d400e8da3002e) (w 0x27c40cb84de803b 0x21d2029c95b13ae 0x151c538401d803a 0x7202fc01d18be))) (q (q (w 0x2b400e406185ba 0x10f446b81c080eb 0xb7408c407b9b66 0x7402088a904de) (w 0x47a043c017114e 0x110c3cf8aff1dc2 0x7402088a1047a 0x272048c59b1156)) (q (w 0xaa45c08cef0c7a 0x223c221879f029a 0x17c45b82cb047a 0x21c2cd88ab0122) (w 0x17e00b801d0082 0x22a41378b470231 0x5c453801d0082 0x71c7388d5c810f)))) (q (q (q (w 0x50c1c680768123 0x12243cf88b1166e 0x4645028091116e 0x7040f682e5113e) (w 0x104043859b1156 0x229400b88a7003a 0xee40bb405f80be 0x71c11e87c3195e)) (q (w 0x1de70e88ab04d2 0x228c02f84290b3e 0x10400b85db114e 0x229411c88a880bf) (w 0x17c048c8a7115a 0x462050c0170082 0x229c456831100c2 0x10405085390202))) (q (q (w 0x2daa02fc01700be 0x2154221879f17c2 0x7402080e7047a 0x166c45585390202) (w 0x46202fc05f0142 0x74020826f015e 0x17c70e8017114e 0xa0416f831a80bf)) (q (w 0x3b540f583231142 0xb7444f81191aba 0x22a400b88a7003a 0x169c0e08003116e) (w 0xdc00b8d371146 0x1d2030c01d00be 0x14203ac01d05ca 0x227c1e5823d0496))))) (q (q (q (q (w 0x166c45588a300ea 0x14600e804100c2 0x159c22487b71809 0x8f44f887b10812) (w 0x18606e8223038e 0x22b445281190621 0x28600b88a70082 0x71c2aa801f196d)) (q (w 0x282052c01d0082 0x22da028c07500a2 0x22ac0208ea5014a 0xdc2cf8e1d0382) (w 0x228c00e805f0b46 0xa4043405180a2 0x4dc2aa85c71576 0xe3c0aa814f0a7a))) (q (q (w 0x27c445b88a5195e 0x9c001859f1456 0x1ea406e80ff0206 0x9bc622829d0266) (w 0x62400e80410926 0x22a42ed8017114e 0x122c012402980a2 0x46406e89f109be)) (q (w 0x229c02081c1015e 0xa400e8037002e 0xa62cd8c44804b 0x9202fcc4500a1) (w 0x2b2012c0510052 0x167c0468091006e 0x5c00e804100be 0x9601280510052)))) (q (q (q (w 0x18200ecba70039 0x92014c10104b6 0x27c018401d803a 0x7600e8874804b) (w 0xd2020ca03007d 0x11443cf885504e6 0x22d445588a50416 0x146020801d001e)) (q (w 0xfc028842900ed 0x72020c0410bb6 0xf8429e40519766 0x18618c88a080bf) (w 0x72020c0510081 0xc8c00d40759ade 0x16043a9870b0e2a 0x4243548a81039e))) (q (q (w 0x12dc10081f1020e 0x227c40d80530516 0xb4427f88a100ea 0x8bc45a88a31156) (w 0x20342ed801d001e 0x1de45bb882501ba 0x229c17e87750f52 0x6e00b85a70082)) (q (w 0x6a029c1c30935 0x38346b6401b80a2 0x21e04a8077803a 0x224c25b85fb0f19) (w 0x22d4043889f1036 0x22a46688017114e 0xb4445088ab0b46 0x21e00e800f1146)))))) (q (q (q (q (q (w 0x17e2d5805f09ed 0x32bc1c680530bf1 0x1c743f485cd00be 0x17240f581090022) (w 0x224c145813d027e 0x21c057889f04f2 0x228c45582d11142 0x168c04a88a90926)) (q (w 0x1f3c40b87750036 0x1ea417e88250f86 0x740078b7704d2 0x1044538cd10bb6) (w 0xad448f4011802e 0x1060a282fe8037 0x7e402b87670c7d 0x5c1398471054a))) (q (q (w 0x7400780950b46 0xd7c125803480a7 0x228c45588b509fe 0x5c4538075113e) (w 0xb3c458403580a2 0xfc50088a3116a 0xd64558051006a 0x88201fc2db0039)) (q (w 0x15c23882750012 0x19640424009803a 0x14445a8a4d09fe 0x7400782730046) (w 0x4400b88a719a2 0xdac4514057806a 0x19bc034828b0616 0x190c325864d0412)))) (q (q (q (w 0x22c44a4844f07b6 0x7400788a500ae 0x1d444f88a701aa 0x9a43d98b77100e) (w 0x22b400b87a90ef2 0x14a02bc0350022 0x48445a405f80a2 0x21612e801c80d3)) (q (w 0x389423283f31a89 0x21e27a85290a62 0x2163be86a90109 0x214450818d00f5) (w 0x17c4588069010e 0x15c2d180951152 0x7400788ad19a2 0x1d444f88a701aa))) (q (q (w 0x205c13487c3006a 0x15e00b80110f52 0x9cc5de83370d01 0x4740ae869280bf) (w 0x25242ff83df07ce 0x7342fd805f1162 0xe5412b85e10386 0x227c453801d001e)) (q (w 0x9a43e187b300ea 0x3743f787a9102e 0x22b42e58cd1002e 0xd402b88af0022) (w 0x224c00688a080bf 0x17c45285a31152 0x3c4568cd10b96 0x1d444f88a7003a))))) (q (q (q (q (w 0x205c01a8057115e 0x22ac00b80110f52 0x1d3467482b6801b 0x2a0424981830b9a) (w 0x2ea008c8a31152 0x22a445b88af0926 0x18202bc8a71486 0x22dc5bb87851daa)) (q (w 0x2bfc008405f8006 0x6740c983350496 0x228c45b805f113a 0x1e1400180270c5e) (w 0x229c006859b16ee 0x1b7a008c5db002e 0x2d5445a85fb1502 0x4404e8def0552))) (q (q (w 0x2ddc412859f0006 0x672008c00d002e 0x171c0d2888f0676 0x13c45a802f002a) (w 0x22dc083810909ea 0x22a40158091114a 0x44451889f04b6 0x167c0018027003a)) (q (w 0x1f0c3d98b770f0a 0x342cd82690f9e 0x4600b8075114e 0x2272015c3191145) (w 0x3b54450802b0582 0x22dc4518b770f0a 0xae008800d0006 0x4c42978ccd1899)))) (q (q (q (w 0x21540d281af0b8e 0x4dc4568059111e 0x15c54385550aca 0xac04e804d045a) (w 0x22a445b88b10926 0x1f3c0088dcb1146 0x229c5bb8269100e 0xc013801d002e)) (q (w 0x46006859b0b3e 0xae29780fb0b8d 0x5aa027c15b0561 0x77c44e808304a6) (w 0x5c0028d7d0386 0x7b413e40598b3e 0x17ec30681410d02 0x79436f88a10a06))) (q (q (w 0x28c02c889f0efa 0x1d0c3f9804f033e 0x17242e687e90e9a 0xac45a8a810072) (w 0x16a400e81230bb6 0x20d44128189004e 0x205c13487cf16ee 0x229c17e89fb0f52)) (q (w 0x22a445180170022 0x22dc2cf88a50b36 0x199c317800d0006 0x1934017832c8057) (w 0x171c00c8555002a 0xac06a809109ea 0x167c013859b002e 0xc45b80110312))))))) (q (q (q (q (q (q (w 0x35c016402b801a 0xc013801d0a5e 0x1fa43ce81e4805b 0x2a0401c80490b9a) (w 0x6242ed802d116a 0x22a400b8011114e 0x18bc00188b70b36 0xbe006802b1162)) (q (w 0x13d42e38555019d 0xac01780d50122 0x6242cf8003004e 0x22a424982690f9e) (w 0x44453800d0b36 0x17ec36e402b802e 0x13d462688b51502 0x155445685c7005a))) (q (q (w 0xac04e804d00ae 0x209445488a50926 0x440c488a716ee 0x167c0018027002e) (w 0x72006c00d0b36 0x270400640119382 0xbb400e400d803a 0x16c13b81e88057)) (q (w 0xb6006803d06aa 0xbe0c5843f1465 0x33440d38077001d 0x2201cc01d002e) (w 0x2600e800f00a6 0x192024c32b00dd 0x228445488a300da 0x5c45388b509fe)))) (q (q (q (w 0x2714024404d9156 0x702024c8a3116e 0xb440a81c90136 0x1aa416a8d370092) (w 0x22c40908201115a 0x334401c81a70012 0x13fc0268189008a 0x229c00e800f116a)) (q (w 0x22ac0068303002e 0x70401580099142 0x440068009006e 0x9b404d88388013) (w 0x8c4385402b802e 0xe600681d100b6 0x388a024c2730601 0x1c406d8a67021a))) (q (q (w 0x7400b81df007e 0x8a4594403f801a 0x3400b834b00b6 0x229c50081c6809b) (w 0x340448008809f 0x74007802f0382 0x13a029c00d0606 0x5c0df804d14b6)) (q (w 0xfc17c404f8012 0x3c00680090606 0x69c035403f803a 0x15e00e800f002e) (w 0x3402280530199 0x7400781d500ae 0xfc0068045009e 0xfe0068045009e))))) (q (q (q (q (w 0x256c2a086dd1245 0x16c43ec87dd13be 0x13fc11b404f99fa 0xc4354804f041a) (w 0x11041ed8401058a 0x19d433c85fb19a2 0x32d40f085f704e6 0x8cc09b83ab0132)) (q (w 0x228c03f82071842 0x1d1c020804d0692 0x5c00488a70002 0x34181802f007e) (w 0xbc0e0801d001e 0x74007800d0606 0x18b44cb8440805f 0x2640f085f7131e))) (q (q (w 0xd2461082330756 0x1060068173037e 0x6ec3f8404d8382 0x6c476404f8756) (w 0x13c08a88b5008e 0x1340ea805719a2 0x229c01f802f0082 0x3c00680170606)) (q (w 0xbb400dc009003a 0x6c01b81c1003a 0x35bc04b401b801a 0x336c01880e502a2) (w 0x43a385d51bfe 0x704017c00d003a 0x3841b285d4807f 0xc2020c00d002e)))) (q (q (q (w 0x287c1ad80e50e02 0x6c400580c10102 0x85c46b8099087a 0x25c017800d0baa) (w 0x1fc2017c03f0082 0x34181800b03fa 0x5c2018c01d001e 0xbc0ff8031003e)) (q (w 0x228c01f8041012e 0x3c0068303008a 0x7e00d8009003a 0x43a3834910a1) (w 0x7c0e0802f801a 0x2400e800f0036 0x2644ee80c08063 0x3b201fc5d511ae))) (q (q (w 0x11e125844d0d52 0x11c031808b123d 0x92c1368aa50626 0x2c3f880990456) (w 0xbc00b81b500e6 0xfc059803703da 0xc0c0188041012e 0x34004801b003e)) (q (w 0x38ba023c01d001e 0x11c00380c3022a 0xdc0208097007e 0xbc00683030062) (w 0x3c004801b003e 0x1e00888ab003a 0x2c08b82731b9d 0x1fc02583fb0172)))))) (q (q (q (q (q (w 0x1c00e800f001a 0x1b2c5d180248013 0x2114340857d00b6 0x1146ae401b801a) (w 0xab400fc00d1146 0x6c2f58039004b 0x3c55782731c0e 0x1c00e80f70012)) (q (w 0xc6191801e8037 0x6c01881e90049 0x1c07b800d0012 0x6e00e82ed003a) (w 0x22d2012c0f90091 0x11400f8249056a 0x5c453800d1146 0x6e00d81c0803f))) (q (q (w 0x9ac11582431c0d 0x3c006801703aa 0xc600385a3003a 0x1c00e80f70036) (w 0x6143ea80788037 0xfec2a7854501d6 0x1fc025800903a2 0x3cc003800f001a)) (q (w 0x160401e4009803a 0x228201fc00d0073 0xfc45b8cd11dae 0x2a01fc0070036) (w 0x15fc11280418586 0x6840a58aaf04e6 0x6c0798007007e 0xfe006801d001e)))) (q (q (q (w 0x24a022ccd10199 0x102023c2fd0f1e 0x92c2aa82950042 0x22c419483090c9e) (w 0x11c45a88a5115e 0x1ea43fc80450342 0x2401f802d116e 0x3c00385a3001a)) (q (w 0xbb400d801d01e6 0x260e088ab003a 0xfba00dc5810e0d 0x3400b807f0066) (w 0x3c0ea80070b46 0xc40224021803a 0x8400385a30056 0xbd4004801d001e))) (q (q (w 0xa2004c01d0012 0x14e400688b509fe 0x229c00380218b46 0x22dc6688009002e) (w 0x745c2800e8053 0x46c2c0803d0382 0xea015c007001a 0x229c45188b509fe)) (q (w 0x46c2c08cd1002e 0x1c2d1802b13c6 0x1964012402b9156 0x1c00e800f001a) (w 0x22ac015801f004b 0x340e08039003f 0x18ec0e4402d800e 0x2522018c00d0e02))))) (q (q (q (q (w 0x22944568afd0f56 0x5c45385a3116a 0xf6c01280091162 0x154c018801b0d52) (w 0x3c40d081810172 0x9ac4de800b028e 0x3c015822b001a 0xb40df8581003a)) (q (w 0x22ac003801f00ea 0x229a00dc0290017 0x22dc00480170042 0x1cf200fc0070016) (w 0x1aa40338a4d0c7a 0x1b8413980230916 0x1f0c41288b109ba 0x13fc1348b77058e))) (q (q (w 0x7c45a88a5115a 0x74007800d0036 0x2400b88a70b46 0x1c00588b700ea) (w 0x802005c0511156 0x3426e848b05a6 0x6e13487c30b46 0x22d400d84ff1c7d)) (q (w 0x2c2ea8017114e 0x1e0288009000e 0x3c003818f0069 0x11a003c011003a) (w 0x744e080070006 0x1417180e28013 0x160068007003a 0x1c0138ddf051d)))) (q (q (q (w 0x17246e7400b805e 0x92c10482331c56 0x35741af80e90646 0x1444f88a3114a) (w 0x1e3c3d487f9025e 0x166c454800905fa 0x1c00682d50b3e 0x1d346bb867e801f)) (q (w 0x22741258ce90582 0x584007835f0476 0x9c2ed8d3705aa 0x1444f88a3114a) (w 0x1e3c3d487f9025e 0xc00488b705fa 0x1c2cf800d0b36 0x2ac6eb8854801f))) (q (q (w 0x92c45782330382 0x35741af83190646 0x1444f88a3114a 0x166c45482fd0f1e) (w 0x167c00b88a704b6 0x34003812f005e 0x38ba00dc00f0012 0x1c001800d0e6e)) (q (w 0x4ac14081b6803f 0x14bc01b85c71816 0x2a2c2e48001003e 0x22b400d889d0396) (w 0x227c3ba87ef001e 0x69400282fd01ba 0x9c00e812f1146 0x5c453800d0012)))))))) (q (q (q (q (w 0x1c2cf88a50b36 0x196c4b840098022 0x1c29687b5004e 0x1b5c118400f803a) (w 0x1c001800d0b0a 0x171c572808e8037 0x166c00680010036 0x6240038003004e)) (q (w 0xc0c840018012 0x17ec164401b800e 0x13d445a801b0d02 0xc5be80150b8e) (w 0x1c013800d1a6e 0x99200dc0090312 0x2a1c613831502ca 0xb5400d88b10dca))) (q (q (w 0x229445485db1a6e 0x1e3c3d487f9116a 0x166c2cf800d05fa 0xc45b88a10656) (w 0x19ea00dc0071146 0x20dc32680190086 0x9c00785c70aaa 0x1fbc45188b70312)) (q (w 0x22842cd800301ba 0x229c00d825b115a 0x1c2cf80170012 0x92c1388a68801f) (w 0x1f405481b310aa 0x22bc0b0831d00aa 0x624013801d001e 0x22944548009114e)))) (q (q (q (w 0x167c00b82fd0f1e 0x6c456859b0006 0x1d143cd400f800e 0x4c0cf84f90a06) (w 0x17f42e48c391492 0x22b400788b100ba 0x16a400e81230036 0x4bc0ac8009114e)) (q (w 0x22d445188b7114a 0x209440382690f86 0x5c06e87ef16ee 0x1c001859f001a) (w 0x17ec27a82c8801f 0x193400a867b0b8e 0x584372863316fa 0x6240138d3705aa))) (q (q (w 0xc454800d0012 0x1c2cf88a50b36 0x2a2c005889c8007 0x172400188ad00ba) (w 0x3c0028001113e 0x1ea406e87f90fde 0x4bc00b88a7116a 0x1c2cf88a5001a)) (q (w 0x166c01b8e468003 0x1c00e8001001a 0x22 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h64 h79 h86 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088121 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1009 82),(R Z1903 u97 97),Z2654⟩,⟨⟨Z307,Z3930,Z307,Z307⟩,Z1235,Z2058,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z520,Z4108,Z520,Z520⟩,(R u92 Z1446 92),Z2230,Z3221⟩,⟨Z720,(R u34 Z1723 34),Z2365,Z3601⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1074 u81 81) u86 86),(R u98 Z1948 98),Z2692⟩,⟨⟨(R Z352 u79 79),(R (R Z3965 u15 15) u79 79),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1277,Z2094,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z564 u79 79),Z4130,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1499 u95 95) u125 125),Z2258,Z3333⟩,⟨Z814,Z1779,(R u127 (R u111 Z2420 111) 127),Z3652⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,Z1167,(R Z2007 u119 119),Z2745⟩,⟨⟨Z401,Z4034,Z401,Z401⟩,(R u82 Z1331 82),(R u98 Z2145 98),Z2994⟩,⟨⟨(R Z639 u15 15),Z4162,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1521,(R (R Z2300 u47 47) u61 61),Z3458⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R u34 Z1813 34),(R u111 Z2468 111),Z3721⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3907,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1201,Z2039,(R (R Z2802 u86 86) u114 114)⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1427 92),(R (R Z2195 u47 47) u59 59),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨Z690,(R u63 Z1562 63),Z2337,Z3543⟩,⟨Z962,Z1860,(R (R Z2615 u55 55) u59 59),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R u34 Z1910 34),Z2665⟩,⟨⟨(R Z322 u15 15),Z3936,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1247,Z2062,Z2921⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,Z1464,Z2235,(R (R Z3225 u125 125) u128 128)⟩,⟨Z777,(R u98 Z1739 98),Z2370,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z1958,(R Z2696 u114 114)⟩,⟨⟨Z362,(R (R Z3971 u15 15) u79 79),Z362,Z362⟩,(R Z1286 u81 81),Z2106,Z2965⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,Z1503,Z2265,Z3341⟩,⟨Z818,Z1789,Z2435,Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3883,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2016,(R Z2751 u125 125)⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R (R Z1363 u28 28) u59 59),(R u98 Z2154 98),Z3001⟩,⟨Z652,Z1532,Z2309,Z3489⟩,⟨Z934,(R u98 Z1828 98),Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3913,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1213,Z2043,Z2878⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,(R u92 Z1432 92),(R u111 Z2201 111),(R u92 Z3113 92)⟩,⟨Z700,Z1606,Z2343,Z3560⟩,⟨(R Z966 u81 81),Z1872,Z2623,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R u34 Z1922 34),Z2678⟩,⟨⟨Z332,Z3946,Z332,Z332⟩,(R Z1260 u17 17),Z2070,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,(R Z1473 u61 61),Z2241,Z3317⟩,⟨Z791,Z1752,Z2376,Z3620⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,Z1130,(R (R Z1983 u47 47) u55 55),Z2710⟩,⟨⟨Z369,(R (R Z3977 u15 15) u79 79),Z369,Z369⟩,(R u18 Z1308 18),(R Z2116 u97 97),Z2971⟩,⟨⟨Z606,Z4153,Z606,Z606⟩,Z1510,Z2269,Z3397⟩,⟨Z822,(R Z1794 u97 97),(R (R Z2458 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3895,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,Z2020,Z2761⟩,⟨⟨(R u1 Z423 1),Z4048,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u92 Z1369 92),(R u98 Z2163 98),(R Z3013 u114 114)⟩,⟨(R Z666 u79 79),Z1539,(R u111 Z2317 111),Z3498⟩,⟨Z948,(R u98 Z1838 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3741⟩⟩,⟨⟨⟨Z261,Z3917,Z261,Z261⟩,Z1217,Z2047,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R u92 Z1438 92),(R u111 Z2214 111),Z3195⟩,⟨Z706,(R Z1630 u64 64),Z2355,Z3577⟩,⟨(R u18 Z974 18),Z1880,(R (R Z2642 u119 119) u123 123),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,(R u98 Z1938 98),Z2682⟩,⟨⟨Z345,Z3957,Z345,Z345⟩,Z1268,Z2083,Z2948⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R (R Z1495 u95 95) u125 125),Z2253,Z3323⟩,⟨Z795,Z1765,Z2380,Z3639⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,(R Z1153 u55 55),(R u111 Z1993 111),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z383,Z4017,Z383,Z383⟩,(R u82 Z1323 82),(R u34 Z2128 34),(R Z2989 u50 50)⟩,⟨⟨Z625,Z4158,Z625,Z625⟩,Z1515,Z2276,Z3445⟩,⟨(R Z827 u79 79),(R u34 Z1800 34),(R u111 Z2462 111),Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3901,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,Z2028,Z2781⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1421 92),Z2179,Z3071⟩,⟨Z671,(R Z1548 u86 86),Z2331,Z3534⟩,⟨Z952,Z1850,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z3924,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1227,Z2054,Z2904⟩,⟨⟨(R Z509 u66 66),Z4078,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1442 92),Z2226,(R (R Z3199 u61 61) u64 64)⟩,⟨Z716,Z1646,Z2361,Z3591⟩,⟨(R u82 Z999 82),Z1894,(R (R Z2646 u119 119) u123 123),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3816,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u92 (R u82 Z1010 82) 92),(R Z1904 u97 97),Z2655⟩,⟨⟨Z310,Z3931,Z310,Z310⟩,Z1236,Z2059,(R Z2911 u128 128)⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,Z1447,Z2231,Z3222⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2367,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z2693⟩,⟨⟨Z353,(R (R Z3966 u15 15) u79 79),Z353,Z353⟩,Z1280,Z2096,(R Z2962 u123 123)⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,Z1500,Z2259,Z3335⟩,⟨Z815,Z1780,(R u127 (R u111 Z2422 111) 127),Z3661⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,(R (R Z1177 u95 95) u119 119),Z2011,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,(R u82 Z1332 82),(R u98 Z2148 98),Z2995⟩,⟨⟨(R Z644 u15 15),Z4163,(R Z644 u15 15),(R Z644 u15 15)⟩,Z1527,(R (R Z2302 u47 47) u61 61),Z3473⟩,⟨Z917,Z1824,(R u111 Z2470 111),Z3722⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3908,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1202,Z2040,(R (R Z2804 u86 86) u114 114)⟩,⟨⟨(R u65 Z449 65),Z4061,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1428 92),(R (R Z2196 u47 47) u59 59),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨Z694,(R u63 Z1566 63),Z2338,Z3546⟩,⟨Z963,Z1866,(R (R Z2616 u55 55) u59 59),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3828,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1032,(R u34 Z1916 34),Z2666⟩,⟨⟨(R Z326 u15 15),Z3938,(R Z326 u15 15),(R Z326 u15 15)⟩,Z1248,Z2064,Z2922⟩,⟨⟨(R Z534 u15 15),Z4113,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1469 u61 61),Z2236,(R (R Z3226 u125 125) u128 128)⟩,⟨Z788,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2371,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z1959,(R Z2697 u114 114)⟩,⟨⟨Z363,(R (R Z3972 u15 15) u79 79),Z363,Z363⟩,Z1288,Z2109,Z2966⟩,⟨⟨(R Z586 u28 28),Z4137,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1504,Z2266,Z3384⟩,⟨Z819,Z1791,Z2448,Z3680⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,Z1182,Z2017,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,(R (R Z1364 u28 28) u59 59),(R u98 Z2157 98),Z3003⟩,⟨Z653,Z1533,Z2311,Z3491⟩,⟨Z935,(R u98 Z1829 98),Z2499,Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3914,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1214,Z2044,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,(R u92 Z1433 92),(R u111 Z2203 111),(R (R Z3118 u123 123) u128 128)⟩,⟨Z701,Z1620,Z2345,Z3572⟩,⟨(R Z967 u81 81),(R Z1874 u33 33),Z2624,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1044 u17 17),(R u98 Z1932 98),Z2679⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,Z1262,Z2076,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,Z1478,Z2242,Z3318⟩,⟨Z792,Z1754,Z2377,Z3632⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,Z1135,(R (R Z1984 u47 47) u55 55),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z372,(R (R Z3978 u15 15) u79 79),Z372,Z372⟩,(R u92 (R u82 Z1316 82) 92),Z2117,Z2972⟩,⟨⟨(R u92 Z607 92),Z4154,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1512,Z2271,Z3422⟩,⟨Z823,(R Z1795 u97 97),(R (R Z2459 u47 47) u64 64),Z3686⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3896,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1190,Z2021,Z2767⟩,⟨⟨(R u1 Z424 1),Z4049,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u92 Z1370 92),Z2166,(R Z3015 u114 114)⟩,⟨(R Z667 u79 79),Z1542,(R Z2327 u125 125),Z3500⟩,⟨Z949,(R u98 Z1839 98),Z2525,Z3742⟩⟩,⟨⟨⟨Z262,Z3918,Z262,Z262⟩,Z1218,Z2051,Z2897⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,(R u92 Z1439 92),(R Z2220 u123 123),Z3196⟩,⟨Z707,(R (R Z1631 u28 28) u64 64),Z2356,Z3578⟩,⟨(R u18 Z983 18),Z1881,(R Z2643 u119 119),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1069,(R u98 Z1942 98),Z2683⟩,⟨⟨(R Z348 u79 79),Z3960,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1271,(R Z2088 u33 33),Z2958⟩,⟨⟨(R Z559 u79 79),Z4127,(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2254,Z3325⟩,⟨Z796,(R Z1769 u33 33),(R u127 (R u111 Z2411 111) 127),Z3641⟩⟩,⟨⟨⟨Z176,Z3876,Z176,Z176⟩,(R Z1154 u55 55),Z1997,Z2732⟩,⟨⟨Z388,Z4019,Z388,Z388⟩,(R u92 (R u82 Z1325 82) 92),(R u34 Z2131 34),(R Z2990 u50 50)⟩,⟨⟨Z628,Z4159,Z628,Z628⟩,Z1516,Z2283,Z3446⟩,⟨(R Z828 u79 79),(R u34 Z1801 34),(R u111 Z2463 111),Z3716⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3902,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1198,Z2030,Z2782⟩,⟨⟨(R u65 Z441 65),Z4055,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1423 92),Z2185,Z3085⟩,⟨Z674,(R Z1552 u86 86),Z2332,Z3536⟩,⟨Z953,Z1852,Z2594,Z3759⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z3925,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1228,Z2055,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4103,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u92 Z1443 92),Z2227,(R (R Z3200 u61 61) u64 64)⟩,⟨Z717,(R u92 Z1649 92),Z2362,Z3593⟩,⟨(R u82 Z1000 82),Z1898,Z2647,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 (R u82 Z1011 82) 92),Z1905,Z2656⟩,⟨⟨Z316,Z3934,Z316,Z316⟩,Z1239,Z2060,Z2912⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1453,Z2232,Z3223⟩,⟨Z722,(R u98 Z1735 98),Z2368,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R Z2694 u114 114)⟩,⟨⟨Z360,(R (R Z3969 u15 15) u79 79),Z360,Z360⟩,(R Z1282 u81 81),Z2100,(R Z2963 u125 125)⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,Z1501,Z2261,Z3337⟩,⟨Z816,Z1781,(R u127 (R u111 Z2425 111) 127),Z3665⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,(R (R Z1179 u95 95) u119 119),Z2013,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,Z1341,(R u98 Z2151 98),Z2997⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1529,(R u111 Z2303 111),Z3475⟩,⟨Z922,(R u98 Z1826 98),Z2476,Z3724⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3909,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1203,Z2041,(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1429 92),(R u111 Z2197 111),Z3111⟩,⟨Z695,(R u63 Z1568 63),Z2339,Z3547⟩,⟨(R Z964 u81 81),Z1867,(R (R Z2619 u55 55) u59 59),Z3764⟩⟩⟩,⟨⟨⟨⟨Z88,Z3829,Z88,Z88⟩,Z1038,(R u34 Z1917 34),(R Z2670 u50 50)⟩,⟨⟨Z329,Z3939,Z329,Z329⟩,Z1251,Z2065,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z541,Z4114,Z541,Z541⟩,(R Z1470 u61 61),Z2239,(R (R Z3227 u125 125) u128 128)⟩,⟨Z789,Z1746,Z2374,Z3618⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,Z1100,(R (R Z1979 u47 47) u55 55),(R Z2699 u114 114)⟩,⟨⟨Z365,(R (R Z3975 u15 15) u79 79),Z365,Z365⟩,(R u18 Z1297 18),(R Z2112 u97 97),Z2968⟩,⟨⟨(R Z588 u28 28),Z4139,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1507,Z2267,Z3385⟩,⟨Z820,Z1792,Z2453,Z3682⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1184,Z2018,Z2753⟩,⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u28 28) u59 59),(R u98 Z2160 98),Z3004⟩,⟨Z654,Z1536,(R u111 Z2313 111),Z3495⟩,⟨Z937,(R u98 Z1836 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,Z2045,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z471,Z4069,Z471,Z471⟩,(R u92 Z1436 92),(R u111 Z2207 111),Z3177⟩,⟨Z704,(R (R Z1628 u28 28) u64 64),Z2351,Z3574⟩,⟨Z970,(R Z1875 u33 33),Z2630,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R u98 Z1936 98),Z2680⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,Z1265,Z2077,Z2946⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,Z1481,Z2243,Z3319⟩,⟨Z793,Z1763,Z2378,Z3635⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,Z1141,Z1985,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z374,(R (R Z3979 u15 15) u79 79),Z374,Z374⟩,(R u82 Z1319 82),(R u34 Z2119 34),Z2977⟩,⟨⟨Z613,Z4155,Z613,Z613⟩,Z1513,Z2273,Z3437⟩,⟨(R Z825 u79 79),(R Z1798 u97 97),(R (R Z2460 u47 47) u64 64),Z3691⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3897 u15 15) u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1191,Z2025,Z2768⟩,⟨⟨(R u1 Z426 1),Z4050,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 Z1375 92),Z2170,(R Z3016 u114 114)⟩,⟨(R Z668 u79 79),Z1545,Z2329,Z3524⟩,⟨Z950,(R u98 Z1840 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩⟩,⟨⟨⟨Z275,(R (R Z3919 u15 15) u79 79),Z275,Z275⟩,Z1225,Z2052,Z2898⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,(R u92 Z1440 92),Z2223,Z3197⟩,⟨Z713,(R (R Z1632 u28 28) u64 64),Z2357,Z3579⟩,⟨(R u82 Z997 82),Z1886,(R Z2644 u123 123),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1070 u81 81) u86 86),(R u98 Z1943 98),Z2690⟩,⟨⟨(R Z350 u79 79),(R (R Z3963 u15 15) u79 79),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1273,(R Z2089 u33 33),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z561 u79 79),Z4128,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2255,Z3327⟩,⟨Z797,(R Z1770 u33 33),(R u127 (R u111 Z2414 111) 127),Z3642⟩⟩,⟨⟨⟨Z177,Z3877,Z177,Z177⟩,(R Z1155 u55 55),(R u111 Z1999 111),Z2733⟩,⟨⟨Z392,Z4024,Z392,Z392⟩,(R u92 (R u82 Z1328 82) 92),(R u34 Z2134 34),(R Z2991 u50 50)⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,Z1519,(R (R Z2297 u47 47) u61 61),Z3452⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R u111 Z2465 111),Z3718⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3903,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1199,Z2031,Z2787⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1424 92),(R (R Z2191 u47 47) u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨Z675,(R u63 Z1557 63),Z2333,Z3540⟩,⟨Z960,Z1854,Z2598,Z3760⟩⟩,⟨⟨⟨Z300,Z3928,Z300,Z300⟩,(R Z1229 u86 86),Z2056,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R u92 Z1444 92),Z2228,(R (R Z3201 u61 61) u64 64)⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),Z2363,Z3594⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z1900 u97 97),Z2652,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u34 Z1906 34),Z2664⟩,⟨⟨Z319,Z3935,Z319,Z319⟩,Z1242,Z2061,Z2920⟩,⟨⟨Z528,Z4111,Z528,Z528⟩,Z1455,Z2233,(R (R Z3224 u125 125) u128 128)⟩,⟨Z723,(R u98 Z1736 98),Z2369,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z1955,(R Z2695 u114 114)⟩,⟨⟨Z361,(R (R Z3970 u15 15) u79 79),Z361,Z361⟩,(R Z1285 u81 81),Z2102,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z572,Z4135,Z572,Z572⟩,Z1502,Z2262,Z3339⟩,⟨Z817,Z1782,(R u111 (R Z2430 u79 79) 111),Z3668⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3882,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2014,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,Z1355,(R u98 Z2152 98),Z2998⟩,⟨⟨Z651,Z4167,Z651,Z651⟩,Z1530,(R u111 Z2306 111),Z3488⟩,⟨Z926,(R u98 Z1827 98),(R Z2487 u128 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3912,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1205,Z2042,Z2859⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 Z1430 92),Z2200,(R u92 Z3112 92)⟩,⟨Z697,(R u63 Z1571 63),Z2341,Z3553⟩,⟨(R Z965 u81 81),Z1868,(R (R Z2620 u55 55) u59 59),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R u34 Z1918 34),(R Z2671 u50 50)⟩,⟨⟨Z330,(R (R Z3940 u15 15) u79 79),Z330,Z330⟩,(R Z1259 u17 17),Z2067,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z542,Z4115,Z542,Z542⟩,(R Z1471 u61 61),Z2240,(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z790,Z1751,Z2375,Z3619⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z1129,(R (R Z1982 u47 47) u55 55),Z2700⟩,⟨⟨Z366,(R (R Z3976 u15 15) u79 79),Z366,Z366⟩,(R u18 Z1306 18),(R Z2115 u97 97),Z2969⟩,⟨⟨(R Z590 u28 28),Z4140,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1509,Z2268,Z3395⟩,⟨Z821,(R Z1793 u97 97),(R (R Z2456 u47 47) u64 64),Z3683⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3886,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,Z2019,Z2755⟩,⟨⟨(R u1 Z421 1),Z4046,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1367 u59 59),(R u98 Z2161 98),Z3010⟩,⟨Z663,Z1538,(R u111 Z2315 111),Z3496⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩⟩,⟨⟨⟨Z249,Z3916,Z249,Z249⟩,Z1216,Z2046,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z472,Z4070,Z472,Z472⟩,(R u92 Z1437 92),(R u111 Z2209 111),Z3194⟩,⟨Z705,(R (R Z1629 u28 28) u64 64),Z2354,Z3575⟩,⟨(R u18 Z971 18),(R Z1877 u33 33),(R (R Z2641 u119 119) u123 123),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,(R u98 Z1937 98),Z2681⟩,⟨⟨Z342,Z3952,Z342,Z342⟩,Z1267,Z2080,Z2947⟩,⟨⟨Z554,Z4123,Z554,Z554⟩,Z1490,Z2252,Z3321⟩,⟨Z794,Z1764,Z2379,Z3637⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,(R Z1151 u55 55),(R u111 Z1989 111),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z378,(R (R Z3980 u15 15) u79 79),Z378,Z378⟩,(R u82 Z1322 82),(R u34 Z2126 34),Z2978⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1514,Z2275,Z3439⟩,⟨(R Z826 u79 79),Z1799,(R Z2461 u64 64),Z3697⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3900,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,Z2026,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z437 65),Z4053,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1393 u95 95) u123 123),Z2174,(R Z3017 u114 114)⟩,⟨(R Z670 u79 79),(R Z1547 u86 86),Z2330,Z3525⟩,⟨Z951,(R u98 Z1841 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩⟩,⟨⟨⟨Z288,Z3923,Z288,Z288⟩,Z1226,Z2053,Z2901⟩,⟨⟨(R Z506 u66 66),Z4077,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u92 Z1441 92),Z2224,(R (R Z3198 u61 61) u64 64)⟩,⟨Z715,(R u92 Z1644 92),Z2358,Z3589⟩,⟨(R u92 (R u82 Z998 82) 92),Z1892,(R (R Z2645 u119 119) u123 123),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1072 u81 81) u86 86),(R u98 Z1944 98),Z2691⟩,⟨⟨(R Z351 u79 79),(R (R Z3964 u15 15) u79 79),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1274,Z2093,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z563 u79 79),Z4129,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1498 u125 125),Z2257,Z3328⟩,⟨(R Z799 u15 15),Z1778,(R u127 (R u111 Z2416 111) 127),Z3651⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,Z1156,(R u111 Z2002 111),Z2736⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,(R u92 (R u82 Z1329 82) 92),(R u34 Z2137 34),Z2992⟩,⟨⟨Z638,Z4161,Z638,Z638⟩,Z1520,(R (R Z2299 u47 47) u61 61),Z3456⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R u111 Z2466 111),Z3719⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3906,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,Z2033,Z2793⟩,⟨⟨(R u65 Z446 65),Z4059,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1425 92),(R (R Z2193 u47 47) u59 59),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨Z676,(R u63 Z1560 63),Z2335,Z3542⟩,⟨Z961,Z1855,Z2604,Z3761⟩⟩,⟨⟨⟨Z304,Z3929,Z304,Z304⟩,(R Z1230 u86 86),Z2057,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z516,Z4105,Z516,Z516⟩,(R u92 Z1445 92),Z2229,Z3220⟩,⟨Z719,(R u34 Z1719 34),Z2364,Z3596⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),Z2653,Z3808⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
