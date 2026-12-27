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
private def s2088325 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126456722931776) (lf 141838208024582) (lf 141838208024582)) (lf 34637904994347) (lf 133605361361107) (lf 139104933028083)) (node (lf 9961593089371192508422) (lf 12282388631) (lf 136904298930377) (lf 3359023)) (node (lf 819738705199775878) (lf 106115489988768) (lf 53332555735073) (lf 3342697)) (node (lf 106113677893785) (lf 7315529805) (lf 130307900137643) (lf 102264782405656))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 96218677297294) (lf 16443416787) (lf 16712114393)) (node (lf 82209907429036952849072140) (lf 11584834534455804051498) (lf 121510733439131) (lf 3375425)) (node (lf 32437539397651) (lf 127008023060679) (lf 194621209362531) (lf 3473779)) (node (lf 30239724216359) (lf 1504246261309030414) (lf 139104396091597) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 132504104607919) (lf 14564384979) (lf 139104060407996)) (node (lf 5570256915) (lf 33539064504349) (lf 53332555702301) (lf 3440975)) (node (lf 981886983751221386) (lf 15638012103) (lf 127008828350631) (lf 3416479)) (node (lf 2751782921) (lf 62128917192781) (lf 132506990739664) (lf 1966192))) (node (node (lf 13624500363) (lf 102816619585683) (lf 66526426882073) (lf 3244303)) (node (lf 85772108734610) (lf 4362592315) (lf 139103053717661) (lf 3318163)) (node (lf 8117414155484147122316) (lf 12175328519691929477130) (lf 132506789404873) (lf 100065222246416)) (node (lf 129205167055019) (lf 132506252353681) (lf 134706483585203) (lf 136351656640566)))) (node (node (node (node (lf 9799024774) (lf 136352327729216) (lf 9799024774) (lf 9799024774)) (lf 25841409253391) (lf 133605361344659) (lf 138555110105330)) (node (lf 113809185431687) (lf 12953510041) (lf 9150593986187843240088) (lf 3211569)) (node (lf 10330573015638421454868) (lf 1745097) (lf 1585320401054597152) (lf 3506539)) (node (lf 123708011454621) (lf 15906480331) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 16443482325) (lf 68727329366109)) (node (lf 114909770817679) (lf 103916399648939) (lf 14698504347) (lf 3506497)) (node (lf 50031738707979) (lf 127007486173319) (lf 16242229475) (lf 3252619)) (node (lf 56628540137479) (lf 14027448463) (lf 1135039063399416012) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 16174686353) (lf 14430134423) (lf 3195139)) (node (lf 10403111059) (lf 68723839311901) (lf 123709890977997) (lf 3342675)) (node (lf 51129237069837) (lf 14027399305) (lf 127008761233574) (lf 3539325)) (node (lf 1400875) (lf 62128917192721) (lf 1085497268139327664) (lf 102266258800686))) (node (node (lf 9731940491) (lf 102266796662930) (lf 53332287234073) (lf 3178785)) (node (lf 47830433718291) (lf 4228341807) (lf 9298167940976811344028) (lf 3473761)) (node (lf 35736342732825) (lf 129206509461643) (lf 131957033582792) (lf 117657408552976)) (node (lf 1450155) (lf 8855446076609906966672) (lf 134156727763122) (lf 117660227125306)))) (node (node (node (node (lf 1543626759) (lf 123159127523406) (lf 1543626759) (lf 1543626759)) (lf 11142112669538808283150) (lf 1089990970954113170) (lf 2039929)) (node (lf 927820697673220230) (lf 12886392984) (lf 51133398278171) (lf 3424567)) (node (lf 10805780629) (lf 47834058006599) (lf 15101272273) (lf 3441009)) (node (lf 123708011454609) (lf 14027432077) (lf 68727060930637) (lf 136349643374616))) (node (node (node (lf 22541129293831) (lf 128657491050586) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446953) (lf 1761367) (lf 1711436585663037500)) (node (lf 7674566190327676371080) (lf 103366643826858) (lf 53332555817037) (lf 3195205)) (node (lf 102814874558603) (lf 1035945575865442438) (lf 57731273252903) (lf 3449251)) (node (lf 127005875364007) (lf 1712209) (lf 62129454063665) (lf 1523770))) (node (node (node (lf 10403029131) (lf 138554169589866) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 53332287348821) (lf 3350935)) (node (lf 14161240211) (lf 139101174472891) (lf 139103053766861) (lf 3490135)) (node (lf 121506572230805) (lf 1663051) (lf 62129454243881) (lf 3441023)) (node (lf 1342104577880973322) (lf 132506252353743) (lf 64329148424243) (lf 102266795671606))) (node (node (lf 13758603405) (lf 7852236853) (lf 123709622509769) (lf 3195173)) (node (lf 47832446984199) (lf 1441187619047702576) (lf 1843415) (lf 3162467)) (node (lf 53330676293661) (lf 1053955576194228362) (lf 59930565173323) (lf 128652524994576)) (node (lf 1548465) (lf 63227757764691) (lf 2007157) (lf 128655343566906)))) (node (node (node (node (lf 4765048839) (lf 133054732320846) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 7852466261) (lf 206716307144792)) (node (lf 1187857) (lf 1531963) (lf 1558295504352788506) (lf 3440955)) (node (lf 14563942553) (lf 47834057990151) (lf 1013430876934635680) (lf 3539313)) (node (lf 1008911880453062800) (lf 1695823) (lf 16175177963) (lf 105563585773596))) (node (node (node (lf 83572548509830) (lf 138553095848026) (lf 83572548509830) (lf 83572548509830)) (lf 12953460911) (lf 1540279456911474758) (lf 139104664395965)) (node (lf 7674638256168252833928) (lf 1548349) (lf 68725718605901) (lf 3162443)) (node (lf 120409073868939) (lf 5973352521) (lf 1612345298024710182) (lf 3187075)) (node (lf 126456052433063) (lf 62127843434569) (lf 1657386792259289136) (lf 1785946))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 63225878470707) (lf 66526963769431) (lf 3547567)) (node (lf 86321931657363) (lf 12953559197) (lf 123709890928797) (lf 3440987)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 13282160193960348811304) (lf 83572547584016)) (node (lf 12550758539) (lf 132505178579089) (lf 1666395641519685682) (lf 123157516910646))) (node (node (lf 43431850270727) (lf 1396149973036711958) (lf 136903762043033) (lf 3211559)) (node (lf 118207768879239) (lf 1441187618913386528) (lf 1761487) (lf 3424615)) (node (lf 53330676293649) (lf 5436448843) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 1941693) (lf 63228026183699) (lf 68727597867093) (lf 113262583201856))))) (node (node (node (node (node (lf 1138823) (lf 128655746220096) (lf 1138823) (lf 1138823)) (lf 34637904994343) (lf 133604958691475) (lf 136905641320661)) (node (lf 96216999387275) (lf 12282290327) (lf 123709622395033) (lf 3457327)) (node (lf 963870385950048390) (lf 630857) (lf 1585320401323098192) (lf 3359083)) (node (lf 123705863938201) (lf 7315628109) (lf 129758144512202) (lf 105563317338136))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 14295916693) (lf 16712016089)) (node (lf 88520417992845) (lf 11584834534455804051482) (lf 121510733373595) (lf 3408193)) (node (lf 32437539397643) (lf 118210990497927) (lf 194621209395299) (lf 3506547)) (node (lf 56628540153895) (lf 1504245711217672206) (lf 16980517101) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 14564384967) (lf 3129406)) (node (lf 10403094675) (lf 68723570860085) (lf 68725987057693) (lf 3457359)) (node (lf 1286173) (lf 13490512009) (lf 127558852821190) (lf 3441021)) (node (lf 7046766631) (lf 53331750395921) (lf 132506990739632) (lf 1982578))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 66526963769429) (lf 3522833)) (node (lf 116558434312338) (lf 4362592311) (lf 139103053652125) (lf 3375457)) (node (lf 8117414157133615890572) (lf 129206509478091) (lf 136904835915977) (lf 102264245534736)) (node (lf 129204361715851) (lf 8855446076609906966728) (lf 133605898215603) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 11142112670088899674150) (lf 981902380739747986) (lf 136355885498580)) (node (lf 113811198713999) (lf 16711688375) (lf 9150593986187843141784) (lf 3162419)) (node (lf 10330573015638421454856) (lf 1745101) (lf 15101305049) (lf 3309933)) (node (lf 106113677861009) (lf 13758980237) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 14832803989) (lf 68727329366077)) (node (lf 114910844559501) (lf 103916399648923) (lf 990912328639266970) (lf 3522881)) (node (lf 10404224881745549475850) (lf 127008023044231) (lf 16242262243) (lf 3375481)) (node (lf 10846928735012546469894) (lf 13893197967) (lf 1974385) (lf 138548935098396))) (node (node (node (lf 5033517067) (lf 138553901154406) (lf 5033517067) (lf 5033517067)) (lf 132504104607889) (lf 14430036119) (lf 3227907)) (node (lf 12013723795) (lf 68723570810909) (lf 139103322218715) (lf 3359063)) (node (lf 51131384569869) (lf 15638143177) (lf 1908841) (lf 3359103)) (node (lf 32438747488267) (lf 132505178595533) (lf 1990771) (lf 105564793733166))) (node (node (lf 10537246859) (lf 133053122240658) (lf 66526963769369) (lf 3293473)) (node (lf 47830433718279) (lf 4228309039) (lf 9298167940976811278492) (lf 3490145)) (node (lf 53328528777241) (lf 129207314768011) (lf 136355080093896) (lf 119856431841296)) (node (lf 1548459) (lf 8855446076609906933904) (lf 1099011914909499570) (lf 119859250413626)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 1744981) (lf 66528306077785)) (node (lf 927837190414786698) (lf 16644571318) (lf 1558296054712647754) (lf 3522871)) (node (lf 10268876937) (lf 56630151028807) (lf 15101206689) (lf 3457393)) (node (lf 864779649611399312) (lf 15906611405) (lf 1639371844329750604) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 131956025983066) (lf 84122371432583) (lf 84122371432583)) (lf 62125695639569) (lf 48934106587159) (lf 1711436585662906428)) (node (lf 7674638247921714299016) (lf 103366643826842) (lf 68725987057755) (lf 3293509)) (node (lf 120407060603019) (lf 1646665) (lf 1612345848116297798) (lf 3473785)) (node (lf 127005338427527) (lf 53331750412365) (lf 1657386792527921232) (lf 1572928))) (node (node (node (lf 11476770955) (lf 133057014022256) (lf 11476770955) (lf 11476770955)) (lf 63225610018867) (lf 66526426882133) (lf 3449251)) (node (lf 14161436819) (lf 12685107357) (lf 121510733389981) (lf 3539287)) (node (lf 121506572230797) (lf 50033081294923) (lf 66527500755017) (lf 3473791)) (node (lf 12550791339) (lf 132505178595473) (lf 63228563054643) (lf 105565330604086))) (node (node (lf 918820095555379338) (lf 1499191) (lf 136904298930391) (lf 3309861)) (node (lf 100615582834835) (lf 1441187619047702560) (lf 1843407) (lf 3309923)) (node (lf 35736342700049) (lf 1053962173263995018) (lf 59930564976683) (lf 131951059927056)) (node (lf 1450125) (lf 63228026200147) (lf 68727597867123) (lf 131953878499386)))) (node (node (node (node (lf 9597689991) (lf 136353267253326) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 7852499029) (lf 206716307046488)) (node (lf 26940249612303) (lf 33539064487963) (lf 14832853203) (lf 3506491)) (node (lf 14563877001) (lf 56630151012359) (lf 1859683) (lf 3359091)) (node (lf 1008911880453030032) (lf 44535523139655) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 109960827576454) (lf 126458870415456) (lf 109960827576454) (lf 109960827576454)) (lf 11879702673) (lf 1540279456911474710) (lf 139104597410012)) (node (lf 1204243) (lf 35738222026805) (lf 68725718605853) (lf 3293515)) (node (lf 981870491076804746) (lf 7047159881) (lf 128108608643271) (lf 3219847)) (node (lf 126455515504774) (lf 62128917192783) (lf 132507057856721) (lf 1835104))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 63225610002451) (lf 53332287348761) (lf 3383707)) (node (lf 117108257235091) (lf 16980123837) (lf 139103322218701) (lf 3473755)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 13282196222757367775272) (lf 85771570872336)) (node (lf 15772115115) (lf 132506252353737) (lf 1666395090623021106) (lf 126456051843126))) (node (node (lf 43433863553039) (lf 1396149973036613654) (lf 136904298930389) (lf 3162411)) (node (lf 118209782161559) (lf 12953559217) (lf 123159933796558) (lf 3457383)) (node (lf 10625756950164750401552) (lf 6241755211) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 1941645) (lf 12470512451469814947858) (lf 68727597867061) (lf 117660629778496))))) (node (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 133605361377491) (lf 139104664576213)) (node (lf 113809185431691) (lf 100617327796375) (lf 136904298930329) (lf 3506479)) (node (lf 1253401) (lf 178126521466952) (lf 1585320401323098144) (lf 3391851)) (node (lf 106113677893777) (lf 14027432139) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 11208351879) (lf 128657222615126) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 14832836821) (lf 136905574121688)) (node (lf 114908697059469) (lf 11584834534455803985946) (lf 14698569931) (lf 3440961)) (node (lf 50031738724379) (lf 127007083520135) (lf 133606435250403) (lf 3309941)) (node (lf 30239724199943) (lf 114912858300559) (lf 16175177933) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 128658296356966) (lf 2885804043) (lf 2885804043)) (lf 12953460881) (lf 14564384919) (lf 3162371)) (node (lf 12013707411) (lf 68723570860061) (lf 105181121531399715324264476) (lf 3490127)) (node (lf 33537319477275) (lf 14564335817) (lf 127558852821158) (lf 3473789)) (node (lf 7046832169) (lf 62127843418129) (lf 132506990543024) (lf 2031736))) (node (node (lf 1207006483456327693) (lf 133602945163411) (lf 53332287332377) (lf 3522841)) (node (lf 116558702747794) (lf 4362592303) (lf 9298167940976811344076) (lf 3408225)) (node (lf 1318945) (lf 129207314784459) (lf 136905372803273) (lf 105562780467216)) (node (lf 129205167022219) (lf 8265082710607389065360) (lf 134156727894226) (lf 105565599039546)))) (node (node (node (node (lf 1543577607) (lf 117661569302606) (lf 1543577607) (lf 1543577607)) (lf 11142112670088899674126) (lf 1089988771796639890) (lf 138554908754132)) (node (lf 113811198697611) (lf 16711606425) (lf 9150593986187708924056) (lf 3359031)) (node (lf 84122774184073) (lf 14228750536) (lf 15101305041) (lf 3375473)) (node (lf 123705863905425) (lf 14832771277) (lf 68727060930667) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 123159932829786) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 16443416725) (lf 68727329235005)) (node (lf 114910844559497) (lf 102816351084699) (lf 1810525) (lf 3547567)) (node (lf 102814874558611) (lf 963883583378350214) (lf 1892455) (lf 3408249)) (node (lf 10847144907794660253702) (lf 13893165199) (lf 62129722695729) (lf 1425454))) (node (node (node (lf 80396297311661228071944203) (lf 131957099724906) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1080969475564880016) (lf 972895731106496662) (lf 3293443)) (node (lf 14161207443) (lf 12953559227) (lf 139103053766869) (lf 3408215)) (node (lf 121506840682651) (lf 15638012041) (lf 66528037642343) (lf 3383707)) (node (lf 58827831894059) (lf 132505178595529) (lf 64329148555347) (lf 119858445107246))) (node (node (lf 13758472331) (lf 133053390676114) (lf 136903762043093) (lf 3326241)) (node (lf 47832447000599) (lf 1581121) (lf 9298154428528259072156) (lf 3514795)) (node (lf 35736342732817) (lf 1053962173398221003) (lf 136355549880520) (lf 123154966773776)) (node (lf 1400973) (lf 1728595) (lf 1099011914909499570) (lf 123157785346106)))) (node (node (node (node (lf 2617434119) (lf 128656685744206) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 5973385299) (lf 1693419988130267224)) (node (lf 927837190414786694) (lf 16644489368) (lf 1558296054712647706) (lf 3359035)) (node (lf 14563877013) (lf 56630687899719) (lf 123709890961569) (lf 3482023)) (node (lf 1008894837687255184) (lf 14832738445) (lf 139104396091627) (lf 1277980))) (node (node (node (lf 110511187370119) (lf 133055537627226) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446929) (lf 48934106488855) (lf 1711436585126035516)) (node (lf 7674638256168252850316) (lf 103366643761306) (lf 53332555816989) (lf 3342661)) (node (lf 120409073885339) (lf 5436416071) (lf 1612345848116297766) (lf 3506553)) (node (lf 127005875298439) (lf 62127843434573) (lf 1657386792527921200) (lf 1687630))) (node (node (node (lf 13624254603) (lf 136355548954736) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 48934106603545) (lf 3482023)) (node (lf 7748434236364146507923) (lf 16980091067) (lf 139103053766813) (lf 3359067)) (node (lf 121508719730843) (lf 58829174317131) (lf 66528037642313) (lf 3506559)) (node (lf 11745452171) (lf 132506252353741) (lf 1666395641519816786) (lf 113261912113206))) (node (node (lf 1171471) (lf 30239992635415) (lf 136903762043081) (lf 3326245)) (node (lf 118207768879251) (lf 11806208975238779502624) (lf 1794263) (lf 3342691)) (node (lf 53328528744465) (lf 1053962173398212746) (lf 58830516477995) (lf 133050571571216)) (node (lf 1941681) (lf 63228026216531) (lf 68727329415253) (lf 136351925076026)))) (node (node (node (node (lf 10134560903) (lf 138552290541646) (lf 10134560903) (lf 10134560903)) (lf 96768768688270) (lf 14564368595) (lf 136905641238745)) (node (lf 44532435656719) (lf 33539064422427) (lf 14832853195) (lf 3522875)) (node (lf 7969714099905612644488) (lf 12027736546106405347334) (lf 63229100089443) (lf 3391859)) (node (lf 19596214312) (lf 1504246261309063238) (lf 16980484331) (lf 117658213859356))) (node (node (node (lf 109961364447366) (lf 128657893703776) (lf 109961364447366) (lf 109961364447366)) (lf 16174686383) (lf 1540279456911376406) (lf 139104597409980)) (node (lf 5570224147) (lf 35738222026781) (lf 68725987057749) (lf 3359055)) (node (lf 981886983818403986) (lf 14027399367) (lf 128108608643239) (lf 3375485)) (node (lf 126456052375686) (lf 53331750412305) (lf 132507057660081) (lf 1884262))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 66526426882121) (lf 3490059)) (node (lf 117108525670547) (lf 139101174472861) (lf 123709890863261) (lf 3490139)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 13282196226605859799080) (lf 1179664)) (node (lf 15771984011) (lf 123709085524113) (lf 134706483716307) (lf 128655075131446))) (node (node (lf 43433863536651) (lf 11437260579116744491030) (lf 123709622493337) (lf 3309867)) (node (lf 118209782145171) (lf 12953559201) (lf 1843297) (lf 3211625)) (node (lf 10625756967207516209176) (lf 7315497035) (lf 1630361895557480490) (lf 1245208)) (node (lf 1062952877965000844) (lf 12470512453668838203410) (lf 13724918087124272185396) (lf 119859653066816))))) (node (node (node (node (node (lf 1204363) (lf 133053792796736) (lf 1204363) (lf 1204363)) (lf 34637904994319) (lf 133605092909203) (lf 139104933028053)) (node (lf 96216999387271) (lf 100617260679318) (lf 136903761928345) (lf 3522863)) (node (lf 48930482233367) (lf 1679561) (lf 1585320401323032608) (lf 3457387)) (node (lf 123705863938193) (lf 14832738507) (lf 129758144315562) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 16443449557) (lf 2072701)) (node (lf 114908697059465) (lf 11584834533905444192282) (lf 14698569883) (lf 3473729)) (node (lf 50031738707987) (lf 127008023109831) (lf 15705358563) (lf 3342709)) (node (lf 56628540203047) (lf 114912858267791) (lf 16980484301) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 131956831289446) (lf 5033287691) (lf 5033287691)) (lf 16174817457) (lf 14430134471) (lf 3187075)) (node (lf 14161191059) (lf 68723839311925) (lf 123709890978005) (lf 3162451)) (node (lf 51129505521691) (lf 15638077641) (lf 127558852591782) (lf 3506557)) (node (lf 7046766601) (lf 62128917192777) (lf 132506722107568) (lf 2064508))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 66526963769417) (lf 3244315)) (node (lf 1237015) (lf 4228341815) (lf 8265136760400524181660) (lf 3440993)) (node (lf 18143888220177) (lf 129206375243915) (lf 136355549880550) (lf 113259361976336)) (node (lf 1053944579064422538) (lf 8855378520966094717072) (lf 134156727894194) (lf 113262180548666)))) (node (node (node (node (lf 2617319431) (lf 119860592590926) (lf 2617319431) (lf 2617319431)) (lf 11142112670088899641358) (lf 1089990970819895442) (lf 138555110105300)) (node (lf 113811198697607) (lf 16711688345) (lf 1794139) (lf 3408183)) (node (lf 10805780631) (lf 1630279) (lf 15101304993) (lf 3408241)) (node (lf 123708011454617) (lf 15906513101) (lf 68726792478797) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 126458467762266) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 9003002018649834406036) (lf 1711436585663037532)) (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 53332555817045) (lf 3178821)) (node (lf 120407060603027) (lf 1035941177416278150) (lf 57731273482279) (lf 3424633)) (node (lf 100617059360903) (lf 936862535504150670) (lf 62129722499121) (lf 1490998))) (node (node (node (lf 9597722763) (lf 136355146301546) (lf 9597722763) (lf 9597722763)) (lf 1466419) (lf 1777753) (lf 3326211)) (node (lf 12013756563) (lf 106115557187741) (lf 121510733455517) (lf 3424599)) (node (lf 103914386186389) (lf 8560262142083443769480) (lf 62129454243913) (lf 3408255)) (node (lf 58827026554891) (lf 114912858284177) (lf 64329148555315) (lf 131953073193006))) (node (node (lf 10537279629) (lf 7852171315) (lf 119311441764505) (lf 3178789)) (node (lf 47832446984211) (lf 35738221944865) (lf 1843419) (lf 3539297)) (node (lf 53328528777233) (lf 981897982156300426) (lf 1925227) (lf 126453501706256)) (node (lf 1941675) (lf 50033618231379) (lf 133605831098546) (lf 126456320278586)))) (node (node (node (node (lf 4764917767) (lf 131955220676686) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 6241820755) (lf 206716307144808)) (node (lf 927837190347636870) (lf 16644571288) (lf 1558296054712582170) (lf 3391803)) (node (lf 10805780617) (lf 56630687948871) (lf 123709890896033) (lf 3506545)) (node (lf 1008911880453062808) (lf 8707854109071898132620) (lf 132507057873101) (lf 102265050841116))) (node (node (node (lf 110511187435657) (lf 136354072559706) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914795094032) (lf 47834326425623) (lf 139104664527069)) (node (lf 7674638256168252850312) (lf 102816283967642) (lf 68725718605909) (lf 3162439)) (node (lf 120409073868947) (lf 4899528713) (lf 1612345848116068390) (lf 3539321)) (node (lf 100067236438150) (lf 53331750412361) (lf 1657386792527724592) (lf 1753174))) (node (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 53332287348809) (lf 3514795)) (node (lf 29139004497941) (lf 139100906021021) (lf 139103322218709) (lf 3391835)) (node (lf 121508719763613) (lf 58829979623499) (lf 66528037642281) (lf 3539327)) (node (lf 15772016811) (lf 123709085556881) (lf 1666395641519816754) (lf 119858981978166))) (node (node (lf 43431850270731) (lf 1396149973036711974) (lf 119311441666201) (lf 3162407)) (node (lf 100615582834823) (lf 1441187619047604256) (lf 1794255) (lf 3359079)) (node (lf 53330676293657) (lf 1679437) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 1548429) (lf 63227757748243) (lf 68727329415221) (lf 138550948364346)))) (node (node (node (node (lf 11208302727) (lf 119861129461846) (lf 11208302727) (lf 11208302727)) (lf 96768768655502) (lf 14832804051) (lf 16712114409)) (node (lf 82209907356971112272592904) (lf 32439015923739) (lf 14832853147) (lf 3350935)) (node (lf 1269787) (lf 127007486189767) (lf 194620672491619) (lf 3424627)) (node (lf 1368103) (lf 1504246261309063182) (lf 15906726093) (lf 119857237147676))) (node (node (node (lf 109961364504713) (lf 131956428636256) (lf 109961364504713) (lf 109961364504713)) (lf 106114751783057) (lf 1540278906820018198) (lf 139104597278908)) (node (lf 3422773267) (lf 68723839311931) (lf 68725987057741) (lf 3408207)) (node (lf 981886983818403978) (lf 14564270279) (lf 128108608413863) (lf 3391869)) (node (lf 3288670247) (lf 62127843434513) (lf 132506789224625) (lf 1917034))) (node (node (lf 13624369291) (lf 11289920813158069854226) (lf 48934106505241) (lf 3326221)) (node (lf 117108525703317) (lf 16980091037) (lf 139103322218653) (lf 3178845)) (node (lf 8117414157133615939724) (lf 58829979607051) (lf 136905372803303) (lf 95667175669776)) (node (lf 102816082649227) (lf 132505178546321) (lf 134706483716275) (lf 131953610063926))) (node (node (lf 43433863536647) (lf 12282388647) (lf 136903762026649) (lf 3326251)) (node (lf 118209782145159) (lf 12953460897) (lf 53332555800609) (lf 3309929)) (node (lf 88521223381137) (lf 6241787981) (lf 130307900334251) (lf 100065759117336)) (node (lf 1433647) (lf 133605092925651) (lf 13724936103172250435636) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217e11682350f95 0x217c3af822b0ec9 0x217e1dd839c8ebf 0x1bda430c3450619) (w 0x153442048638e9a 0x1d3435048659076 0x20fc235878e90cf 0x1964355486990aa)) (q (w 0x1df2435c2f70d57 0x1cc4397486d88d6 0x1c42438c6a510df 0x16e4388c72f0e62) (w 0x14942a148738c2e 0x21de203800890eb 0x1a0243cc4770619 0x1cc4373487b8e9a))) (q (q (w 0x21f6284872f8e5e 0x153430a487f8c32 0x196c3a586429103 0x220e3a686e28cb7) (w 0x1b8c442c74d0e95 0x222628488878c86 0x1a52445c8630e55 0xf243ae46958e9a)) (q (w 0x1b84339488d8f82 0x223e182819d0d66 0x14e437dc6550df5 0x224e13280089123) (w 0x190c442c8850e55 0x1cac30b48959102 0x1a064338680912f 0x1c3244cc3470ad9)))) (q (q (q (w 0x22763a5889b8e9a 0x186244fc3970619 0x78411048a18e5e 0x22960d3820a9147) (w 0xbda453c87b0e19 0x12d43d248a98456 0x1d5432148ab9066 0x22be15e87a4915b)) (q (w 0x22c63d681e10f61 0x22ce1e481750a11 0x8323e5c2e90f95 0x1eb43d888b5839a) (w 0xb9417087c8916f 0x22e622c88888f93 0x1a2a45dc2670011 0x67412f866f0e72))) (q (q (w 0x1a2e15f82f084bf 0x22f62fd82c30c61 0x89e11385570b69 0x1bda45fc01f0079) (w 0x8f42e146f79136 0x87402d85869183 0x75c11e85991187 0x7ac0f7863c918b)) (q (w 0x23262ca85c0918f 0x1b92465c6010bd1 0xbd2466c73f0e82 0xb743e348cf85c2) (w 0x1bb437548d18f66 0x141c46ac6a911a7 0x1b0e38a86c291af 0x190c1d088d98ea6))))) (q (q (q (q (w 0x1b1637686c491b7 0x194c34848dd8d0a 0x1cfc3a086a28ca7 0x237e17387b08d23) (w 0x238609681310011 0x1b8c36ac74d0da9 0x1a6e32b869a91c7 0x1b7234bc7410d2d)) (q (w 0x1b5439e469b8d36 0x1d463a8864291cb 0x239e26d84d70619 0x1904474c1f50601) (w 0x11bc43c48eb85b6 0x23b60d8821890f3 0xdac477c4090011 0x23ce32a868291e3))) (q (q (w 0x4f609f80070279 0x186209fc74d0d19 0x1cc4367468d90e2 0x1b2e3a686ca8d9f) (w 0xb843d948718e56 0x23de064810291eb 0x190c34187150ea5 0x1a1a47cc20f0d07)) (q (w 0x8e418046878cb2 0xa1a47ec2db11f7 0x134418648ff8362 0x1eec22c87c489a3) (w 0x240e3a0873e9203 0x195e32b86eb0a0d 0xc12482c2cd0fa1 0xb6c18049078d5e)))) (q (q (q (w 0x242e17587ae9213 0x194433a490d8f5a 0x15c1104651833a 0x33c13f80090ceb) (w 0x243e0e982b50562 0xaca488c2e30f5d 0x174158491385a2 0x21ec37149158566)) (q (w 0x246646a82f4922f 0x161a48dc1df0011 0x1a5c347491d83c2 0x247e30085e68d1f) (w 0x1612490c05d0011 0x1d3435e49238a4a 0x249e1d086e3124b 0x1d0436b49298a0e))) (q (q (w 0x1892366c6cd0daf 0x16842e2492b8c02 0x24be1fa87b8925b 0xb6c498c2470601) (w 0x1eb417487b09267 0x24de0d88546926b 0x1eaa49cc1b10441 0x1d2a49dc2bf057a)) (q (w 0x219e32182f510ce 0xb943d6493d8592 0x7bc10c493f8f66 0x8f44a1c5c51283) (w 0x14da4a3c3d1128b 0x19d415a49498a9a 0x544072467583be 0x1efa0a8c0c30856)))))) (q (q (q (q (q (w 0x25363e1894b8a3a 0x5824a7c1df0439 0x15aa4a8c4e305be 0x254e2e285c3068e) (w 0x171a3aac6ed0ea9 0x1c4a4aac3450696 0x161c29549578caa 0x12ec416495980be)) (q (w 0x161a4adc7a11086 0x1c0a4aec1eb03f2 0x73415247038e9a 0x8a417b495f858a) (w 0xad4067826a92c3 0x16d24b2c2b112c7 0x1cc438f48a7914e 0x14c02c80ae8e3f))) (q (q (w 0x1c6e3a6871a92cf 0x171a3a6c1ef0b85 0x1a4417949698ad6 0x224042800892d7) (w 0x25be2e287c092db 0x1caa4b8c72b0c35 0x240c39649738d2a 0x25de35082f292eb)) (q (w 0x25e615981eb056d 0x19bc4bdc7390c89 0x185a4bec19d0002 0x17cc3e2497f8a96) (w 0x1c763a0871c9303 0x260e2eb871b0e55 0xbd24c0c9810f8d 0x2340c20d0d02)))) (q (q (q (w 0x1c3a322c6470c8a 0x17cc2ec46479206 0x26160f4821e8e1f 0x16343e049878442) (w 0x262e1e6830c9313 0x14e232cc6590d39 0x1a5439e469d834e 0x17402f8588931b)) (q (w 0x16402d8588931f 0x1af644d86bc9323 0x195638986550d4d 0xae431f471385ee) (w 0x1a3c13b489b8be2 0x134626684d08d1f 0x12b44c9c5f10c7d 0x265e38a8706932b))) (q (q (w 0x26660f581f10439 0x15ea4cdc2590545 0x1d04382499d839a 0x267e2f8863c8e0b) (w 0xa824d0c58b0c81 0x15842e049a38cb2 0x269e0d38276934b 0x1b1a4d4c4290c81)) (q (w 0x1ae2363c6af0e72 0x17cc40e46b98e72 0x26b6168863e9357 0x1f3e3e782290ee5) (w 0x1f3a4d7c1ff0456 0x163431a47cf8ebe 0x26ce2c685b69363 0x83a37cc7310df1))))) (q (q (q (q (w 0x13241864731914e 0x229e16287988993 0x17024dac4250619 0x120418649b78ad6) (w 0x26ee2c388029373 0x18924dec41f0619 0x131c26449bf8c1a 0x13262308618898f)) (q (w 0x152c4e0c5f10c49 0x27162b486249387 0x23a24e3c9970af5 0x6ec14348e983f2) (w 0x44bd86ae9393 0x95c4be497b860a 0x18e430749cb84a2 0x27361ed830c8c73))) (q (q (w 0xa1a4e7c51b0bcd 0x98c15b49d184c6 0x275616682b493a7 0x14124ebc4270c75) (w 0xc2c27549199232 0xf2428444e989d2 0x1c5e376871689d7 0x183a4ecc4290bc9)) (q (w 0x98c2f749db884e 0x190c442861893bb 0x14124efc5f3110b 0x1b5c3a749e1910e) (w 0x2796321849313c7 0xd6c4bd49e78966 0xcf42a3435386a6 0xb2417949e9868e)))) (q (q (q (w 0x1a3634682f293d7 0xa7e2be829f0bb5 0x171a4f6c58d0aed 0x11f418649ef8abe) (w 0x152c2e349f18906 0xbdc30d89f38446 0x26e623d89b893eb 0x17024e6c3d51399)) (q (w 0x1b6a4fbc5c703ea 0x15f424987070e2a 0x6cc0ea80088e0f 0x170c2d2830c8e2b) (w 0x21f430d49f992aa 0x27ee2a6846b10fb 0x2e405a801b0079 0x27fe259849693fb))) (q (q (w 0x280624a88e30a09 0x16d2375c7170dd5 0x98c2f347178462 0x281617786349407) (w 0x183a38bc5570e2d 0x93c2f44a078b3a 0xeec2d94a098be2 0x283623585049417)) (q (w 0x1d5632187550da1 0x1d3c3214a0f887a 0x284e197844c9423 0x1d3a50ac4b313c1) (w 0x190c39fc73f0e82 0xc123a7c62f0e83 0x1cf431846b58d6a 0x14cc445861a942f))))))) (q (q (q (q (q (q (w 0x1a4431a4a198a9a 0x1a4615f817705e6 0x18ba50dc5bb0c49 0x7bc2c448cd919a) (w 0x1d2c4418502943b 0x16cc37b85328e97 0x1b4237bc54d0776 0x1cfc31a46d18dda)) (q (w 0x79445d473f8c86 0x287e1d8839c9107 0xa9c510c6590ead 0x1aac4f54a238c86) (w 0x1ab43494a258dde 0x190c13c87570d27 0x28a60bb89e0944f 0xa8a515c6031435))) (q (q (w 0xeec2db4a2d858a 0x28c623989c4945f 0x190a519c8e30a0d 0x1ce4357489d913a) (w 0x148c357c3050de2 0x24fc1688934946b 0x28e62a68532946f 0xa1a51dc3510b11)) (q (w 0x18ba51ec5490056 0xcb251fc5b30c8e 0x29062a18545005a 0x1892521c56d0a85) (w 0x180431d4a458abe 0x7241a88586948f 0x292e187844c9493 0x1792359c6b30609)))) (q (q (q (w 0x183c2f24a4d8a36 0x29463978614949f 0x1572529c3d90b89 0x157629985390386) (w 0xc123a5c74b0c85 0x249c28446c78d8e 0x1b7637686dc924f 0x14ca510ca210c85)) (q (w 0x37c2174a558a96 0x2966266863a94af 0xdba512ca250a09 0x296e2c2858300c2) (w 0x1132510ca210545 0x125252ec30f01ce 0x278c24a4a5f823e 0xc5c1ce49e38c86))) (q (q (w 0x298e18b885e94c3 0x1702532c0cb0011 0x23643214a678abe 0x29a602f836e91b3) (w 0x392535c587056e 0xbb43e74a6d818a 0x18e621486388f9f 0x2542482c2891209)) (q (w 0xb84345495180e2 0x29be17182768d17 0x1a4245bc935116d 0x1934000469185c2) (w 0x193e32780008c9b 0x2324c6490001 0x197402640018c96 0x192e337819c809b))))) (q (q (q (q (w 0x67232ec6710339 0x1ac4182419d8ce6 0x19be3ab8642860b 0x132321c7530c85) (w 0x1ab4331404d8dda 0x199635686648cc7 0x1ada338c7390de1 0x1ce433b46738e72)) (q (w 0x19ee39c867a8cef 0x1972324c73b0c91 0x1cec182465d8e76 0x63948000860b) (w 0x1aea335c6e10cd5 0x1b8432646ad8dc2 0x1ac637086b28c9b 0x19b232fc69f0cbd))) (q (q (w 0x1a7c33f466d8d3e 0x193e34f864e8cff 0x256234fc2e912bd 0x114c35846b380ba) (w 0x6d413446b788ba 0x24195840a8d77 0xd6453046e181a6 0x1afe36b86be8ddb)) (q (w 0x1bc64db81f512d1 0x9a2394c1251459 0x7c0dd47398502 0x1d4e013832e8e77) (w 0x17123abc2bd05e5 0x3344e449598726 0x17409d495f800a 0x25e2516c2b312d3)))) (q (q (q (w 0x196c3504a6181a2 0x29ce44e85b694e3 0x21c630c88710875 0x276253ac5a1136d) (w 0x10842f749d9883e 0x7e431f4a778bce 0x29ee029815a94f3 0x18d4472c8e5092d)) (q (w 0x29f616284bb024a 0x25ea53fc6031489 0xc02540c3190622 0x15544474a8385b2) (w 0x2a1e36b8a10950b 0x102a526c3ed1499 0x183c2f44a8981a6 0x16dc32386309517))) (q (q (w 0x2a3653882f68c8f 0x93c547c3ed0bd1 0x273e12789ce9523 0x22549c55f13ed) (w 0xb443204a95836a 0x29ce2c68a72952f 0x1b0254cc47b14fd 0xd4a54dc5d50e3e)) (q (w 0x3b44384a9d87f2 0x2a7e53882f290e3 0x1d24550c6ab05f1 0x1ca42e884948e93) (w 0x940044aa38c66 0x2a9e1888352954b 0x1c2a554c6b10dfd 0x15622c9c5930d62)))))) (q (q (q (q (q (w 0x4722acc65d0dfa 0x164444746fd81ee 0x223e11185b88e17 0x91c555c2cd0601) (w 0x2abe44e85b2955b 0x18ea558c58d0b65 0x181c31d4a7994f2 0x2ad62af8a409567)) (q (w 0x2a8e25d81251545 0x2ade17b86550b71 0xaca4afc0d312bd 0x30c0714ab9849e) (w 0x160a55dc16302be 0xfea55eca5b070e 0xd642494abf8d8e 0x27961ac89e49583))) (q (q (w 0x1d2a561c8d30a05 0x138c1864ac58776 0x2b263208ac789c2 0x275a565c1f10c81) (w 0x155c30b49d7884a 0x2b3e2238a42959b 0x150a568c58d0c5d 0xc02569c3210ac2)) (q (w 0xc842a14ad58496 0xd0419e85c095af 0x17141a385c295b3 0x2b7612585c695b7) (w 0x179256fc5250b05 0xe72570c60507fe 0x193a571c37f06f6 0xe841ce80470022)))) (q (q (q (w 0x10f405e83fc8023 0x443644ae58872 0x10e421e80bd07fa 0x2b9e1c4837087fb) (w 0xe841ce804706c1 0x1c06328870086c3 0x2b42574c9d9149d 0xd441cf4ad18be6)) (q (w 0x15241a0854495d7 0x2bbe16882b495db 0x149456f838714b5 0xd141a588c895e3) (w 0x2bce2ee863c9193 0x79457ac1310569 0x3e407a800895ef 0x2bee06c80d495f3))) (q (q (w 0x1a2a579caf314b5 0x29c44674afd8462 0x1c2054aff857e 0xc5c21c4b0186de) (w 0x29860698a609607 0x17e4385823105e1 0x2c1631a86330bf6 0xad2583c1db0b11)) (q (w 0x2c2e1668b0983b6 0xed4586c5910b65 0x2c462b089f6961f 0xbca589c5f11109) (w 0xc3244dc8851136 0x160a58ac4d3099e 0x1aac1794b17943a 0x1ae44834b198dde))))) (q (q (q (q (w 0x195c45646b986c2 0x2aa6554855a9637 0x15142a1802d036d 0x2c7e1368286963b) (w 0xc32590c5650619 0x150a591c47508da 0x158c56b4b258ac6 0x12f4228850295af)) (q (w 0x150c19f8a40964f 0x121c23f830c867f 0x2cae21489be9653 0x2182596c55f148a) (w 0x26fa430c425071a 0x1702597c3090aca 0x25743204b318b2e 0xafc1794b338b3a))) (q (q (w 0x2cde15f88ce966b 0x2ce62ce82d50c81 0x2cee1848347137d 0x19ee325867b03a1) (w 0x2cf63a8871f0ba9 0xa1a59fc54b0a85 0x270c2d94b4184c2 0x240c37489570c5e)) (q (w 0xb7c32046e58dca 0x146c52d49c38b3a 0x2a761f98a9c9687 0x2c0a5a2c3b10b8d) (w 0x27345984b4787ea 0x2d1e3aa8b469663 0x18ca5a4c71f0ea1 0x234c384496b92d6)))) (q (q (q (w 0x2d3613182b29697 0x14ca558c3bb1561 0x93c13b4b4f8df6 0x2d4e03780ae96a3) (w 0x291c31e82d709cd 0x168c31e4b558c02 0x179454485e696af 0x2d662928ad69513)) (q (w 0x1a22551c2c51545 0x271211bc2370cba 0x6ea32ec3090c0e 0x9bc2ff46898abe) (w 0x18f2137c5d50bb6 0x9242e24b5b8b3a 0xa3458e4b5d8b32 0x1344559830c96bf))) (q (q (w 0x2d8637585b69567 0x10ec21c80170639 0xc762f98632802f 0x139a397c72f0a09) (w 0x8c43284b638612 0x2d9e201830c96cb 0x2da635887250bf9 0x140a4dac3871369)) (q (w 0x1b7424b4b6b8762 0x10645b44b6d915a 0x180c2f2427184e2 0x18ba5b7c3ff16d3) (w 0x262a138c63504e2 0x275c186498b8796 0xea464c5951192 0x7e418049d7803e)))))))) (q (q (q (q (q (q (q (w 0x17a25b8c2470b8a 0x99c15b4b738be2 0x2dde1318a8a96eb 0x2d7a4dec3871379) (w 0x1bac2844b5f8abe 0x11642844b798b66 0x6d4194854696f7 0x150c1a58a4296fb)) (q (w 0x2946528850896ff 0xbda5c0c31f1649 0x1a84284861b0b62 0x1d4432d88d310de) (w 0x1bac2dc45b1915a 0x2e161fa843a9707 0xaca5c3c3f50871 0x1a6c1524b899176))) (q (q (w 0x2e3632c82a49717 0x2e3e18683930b81 0x18f25c8c0290201 0x2d842754b9383ea) (w 0xd2c2b64b618792 0x17ec2fc870a972b 0x2e662ab861a972f 0x290a5cdc1250929)) (q (w 0xaf458c4a438a4a 0x2e760e4820c9633 0x2462512c4c31449 0x24a248cc2c90986) (w 0x78415b4b9f861e 0x2e8e2358a149743 0x235e25988d7166d 0x1a2a5d2c5250b11)))) (q (q (q (w 0xb1431a4ba794e2 0x2eae23587e09753 0x97a5d6c6551365 0xb1c17940bf817e) (w 0x2ebe112864a84bf 0x2ec626e84d90619 0x672496c3d91259 0x4d415a4bb3844a)) (q (w 0x2cfe28d8b3e976b 0x109e213841d0bc9 0x8725dbc087043d 0x2ee60f0891d0b7a) (w 0x2eee29e85bf043d 0x102a5dec23d0439 0x6f41104bbf883a 0x2f0e25685049783))) (q (q (w 0x16242c2838906dd 0x2f1e1a8891c978b 0x122624483090915 0xaca245c2451505) (w 0x222c29b4bc984ce 0x30c0b1488b8c36 0xd344fe4bcb82be 0x7d43204bcd8172)) (q (w 0x149450e4bcf83e2 0x184c3174a1d95be 0x2f4e52689ec97a3 0x2f5615a80cf0561) (w 0x5725ebc1f10b89 0x1a7a5ecc15b03ee 0x67c1104bdb824a 0x2f7e0b7879497bb))))) (q (q (q (q (w 0x1e525f0c4291389 0x26344d84be3858a 0x1f0a34fc2c50d3e 0x2cac3124be58bde) (w 0x2f9e10f87ac9657 0x225f4c569137d 0x16da5f5c08d011e 0x8f44a94bed8b16)) (q (w 0x2fc61c283e497df 0x2cda5f9c2690bdd 0x152259bc235175a 0x5b44674bad836e) (w 0x1a3c15148cf857a 0xd2e1a585468d1f 0x18fc31e839309cd 0x2fde12c85d897eb))) (q (q (w 0x82a5fcc58b0b0d 0x96413b4bfb8d0e 0x2ffe17987b297fb 0x300601280270a91) (w 0x18c25fcc1c917f1 0xb0c150497592ea 0xd2a128c2e704a2 0x169c320434b863e)) (q (w 0x30163008a029807 0x18f2603c5650b81 0x34c134859d05aa 0x302630085e70bca) (w 0xe262c283890b11 0x1d72605c4411511 0x303e3da8c0d80f6 0xe82608c22b0f65)))) (q (q (q (w 0xefc2dc4c13862e 0x2de61dd8b78982b 0x2c1a60bc1630275 0x17940698269094a) (w 0x12cc3e34c198bce 0x302a60ec7b91837 0x302e21385e51832 0x1ee260cc5990b09)) (q (w 0x242c3dd87c713ce 0x3004279821d0f5a 0xad402f800906de 0x16241a883ed1812) (w 0x27142c281f503f2 0xe2418684011832 0x179c069826903b6 0x2eb2485c5e51816))) (q (q (w 0x302e1b78003065a 0x307e2f284a51511 0x101415a84f914d1 0x7e44858309183e) (w 0x76c1c485890b0a 0x179c2f280d304d2 0x242e1dd839e880b 0x16d41dd822b0ff1)) (q (w 0x5c43ca4a698b66 0x19ba610c7b3183f 0x308e15f89a39346 0x19f2519ca33092d) (w 0x86233ec1d10c9a 0x237c3d74c2583d6 0x125c35f839e91bf 0x15c5ea8008984f)))))) (q (q (q (q (q (w 0xad410e8219004a 0x2a92615c1d31853 0x2a9610e821900ae 0x2432616c2cd1855) (w 0xa2446f8c2d0512 0x30b6144890d0472 0xe7a488c9110f65 0x24945e3c7bf178e)) (q (w 0xbe432386a10b1a 0x191e1df82c902da 0x255c36189b3178d 0x1ee41fa85d90e42) (w 0x17cc3238795026a 0x107c2074647877e 0x74c15a440f8942 0x15341df88728e43))) (q (q (w 0x300404787bd0f6a 0x26cc35e839e90e7 0x1ec25e3c3bf06b2 0x1d244d84c2f8e42) (w 0x1d26164816d0976 0x1c8c0bc84b30cad 0x13d42eb87bb0f72 0x21cc3db851b09e2)) (q (w 0xefc03a85f30c8e 0x182a323c08f0f6a 0x190432bc63d0852 0x1f0c32387c710e7) (w 0x6bc12782630442 0x1f043e2890f0562 0x8ec11e8c2f0eba 0x88c0f481f103ea)))) (q (q (q (w 0x163451a46478f62 0xcd44c085f9078a 0x14d430b85b90b6a 0x218c43789570a6e) (w 0xbe435086a50d4e 0xae4169879502da 0x15340cf86271856 0x74c10c81b10f7a)) (q (w 0x243a17cc2350f8a 0x23944d843c585aa 0xc2c5bb4a3586b2 0x1efc2c28a6b0a52) (w 0x3443dc84bb146a 0x1e5415b811f026e 0x30ac15c82d303f2 0x22c04187b50012))) (q (q (w 0x6bc10e82f90eba 0x1f1c0e982190362 0x254c0fc8c2a85f3 0x6bc1e282f90f82) (w 0x191c10c81b104fe 0x185a17cc7b103a6 0x25344c083c59306 0x1f1412782630f86)) (q (w 0x25d64ba86168c8f 0x17c44c085e70f85 0xac415c89751307 0x1efc3e3858d0c8e) (w 0x1d72323c7c50a9a 0xbe43d94a6b877e 0x2444146893f11ea 0x8f455242f9985a))))) (q (q (q (q (w 0x6bc07b828696ef 0x179c53b860e985b 0x17c44728632985f 0xec08e48e58976) (w 0x30ce39786189863 0x15da61ac1eb0565 0xa4a61bc58b0a42 0x1f2c3f24c3984fe)) (q (w 0x30ee194802e8f97 0x1fea61ecaed0659 0x2ce261fc801062e 0x195e16a859d0cae) (w 0x2592620c30f0a91 0x26a43054c4385aa 0x31162d18bee9353 0x75c623c59d0b09))) (q (q (w 0x26a64d486089893 0x312e1de83c9102d 0x313625984b50f55 0x1dea627c59912a5) (w 0x1e223bdc7a908d6 0x1f2a628c83708d6 0xf244fd47c98f92 0xfac44f47cb82ea)) (q (w 0x194437a852098a7 0x315e1ac839c98ab 0xa1a62cc359073d 0x9ac1594c5b835e) (w 0x1f3417587d698bb 0x1e7c261883898bf 0x26ac40c479f989a 0x20d62f988349357)))) (q (q (q (w 0x18f2630c71f0bb1 0x7845e24c638c02 0x319e0f0858898cb 0x13b2547c5f1151d) (w 0x256a634c3070612 0xc04488495b8f3e 0x31ac166891098d7 0x31b627887b698d7)) (q (w 0x2444486823918d5 0x31be27987b498d7 0x13c42054c718f76 0x13c43dd4c7389de) (w 0x1e5263bc7b718eb 0x8e44864c798986 0x6cc10f4c7b9222 0x20c0044c7d9802))) (q (q (w 0x874640c08718ff 0x13bc3dc4c8383a6 0x85e0438216990b 0x7241ac85870f7d) (w 0x24fc03d820d073e 0xf741864c878f5a 0x16ec1f14c8987ae 0x87a645c38f068e)) (q (w 0x139a646c0230052 0x2b1c1c688e709a2 0x19044638c8f8852 0x30aa648c1eb03de) (w 0x1ee2649c1f903ea 0x1f1c09b85e911ca 0x47c55280d10f2a 0xae40f882d305aa))))))) (q (q (q (q (q (q (w 0x239613182b1056e 0xfaa64ac1d71831 0x21fa1f4c3e9060e 0x325e3db83eb88b2) (w 0x18c264cc30b07c9 0x7d410c4c9b857e 0xeec2834c9d83de 0x32862a685b4993f)) (q (w 0xdc08e4ca38456 0x2ed616b8bb4994b 0x329e18489cd1621 0x1902654c38d09cd) (w 0x170a647c63d191e 0x2bac6434cab8abe 0x1bbc3718687124a 0x1ecc60781790a0e))) (q (q (w 0x88c11e82470f5a 0x1ed41ed87bb0762 0x2b6c1ef875d079a 0xf362d18641095a) (w 0x1d743ca816f1635 0xf343dc84d50f76 0xec42d18641095a 0x2b6a0b7c3df07b6)) (q (w 0x5be2d1816f03e2 0xf3611e8247127d 0x5be2d1816f15b6 0xe7a575c53d0431) (w 0xd64643c8ad0d8a 0x32be15c8a9e995b 0x5b416a87b111ea 0x1ecc16f87950eba)))) (q (q (q (w 0x168c0b78c8f05b6 0x12d458c85069963 0x13d43db4b1982e2 0x170c2a58a5108b2) (w 0x133431d85f10f8a 0x5c458c87b91566 0xf841ec87bb061a 0x1e543d988f51962)) (q (w 0xb7c0f882db0f62 0xec40b78c8f05aa 0xb8c514416f8b46 0x2ace1d88b1a94a3) (w 0x1f0a58cc2290eb9 0xd643dc4cb18bca 0x17b62f687c29967 0x125a65ac94d0f79))) (q (q (w 0xf7c1864cb786b2 0x32ee3a086329973 0x2aba65ec9cd17d1 0x4d43d84aaf8b1a) (w 0x32fe16482bf0f2a 0x2e525dfcb23177d 0x7342bc4cc18c46 0x242648487b29987)) (q (w 0x2b7c004836316cd 0xc7c19481ef03ba 0xc34201800896cf 0x2d9c2c4838906d2) (w 0x2d9e18f83290a4a 0xc341b1859f15bd 0x14945b385e50c06 0x13dc2054b67863e))))) (q (q (q (q (w 0x10243078a88998b 0x2b7c2cd8a4f198a 0xd8e292830b06c6 0xa843ca82b902c1) (w 0x28445118697024a 0x17402987b1126a 0x16240e4888303c6 0x100c3dc800906d2)) (q (w 0x93c4ec84010846 0x1852662c52514ee 0x1e542a5872912e6 0x7ac0f68161163a) (w 0x325446f87b1049e 0x13cc3dd84591832 0x7e40b0879492e7 0x1f1c2c58a7d03f6))) (q (q (w 0x75c2b68b1c998f 0x1ec44b98cc71246 0x2445d8265019e 0x1f1c50e835106d2) (w 0x17c421686050f72 0x29dc66285e509ee 0x1f141b1830d13b2 0xca418f87b716ce)) (q (w 0x1ee2193c525064e 0xc2c527432989ea 0x13d4578836f0c82 0x75c58e8341065a) (w 0x14069826503d6 0x1842c083270a4a 0x15b45eb864086c7 0xc2c1c286e1149e)))) (q (q (q (w 0x29042c08af106de 0xd8c00483250656 0x1b86292832700c2 0xa844b9c16117c5) (w 0x28445118697023e 0x7b40f581d7126a 0x179421686050f8e 0xd9418689d90802)) (q (w 0xd8c00483250dc2 0x1840e485250f62 0x102a1b1c1db049e 0x21da370c32d000a) (w 0xd9437048778656 0x23bc52d46e1861a 0x21dc3708307064a 0x1841b185ef14ee))) (q (q (w 0xd8e19385250b02 0x83a477c8f11601 0x167452748f191ba 0xc24190832511de) (w 0xd8c1c48585064e 0x13d41964b018a4a 0x30642b64b67800a 0x2d9c004832b1482)) (q (w 0xd8c580832706d6 0x98c58e4b678a4a 0x15b466387b11926 0x29dc4ec85851832) (w 0x10b42928389061a 0xcb41ff8ae10bca 0x1ee41b7800300be 0xe24580830d16ce)))))) (q (q (q (q (q (w 0xc9c292835106c6 0x2c060f78ade86c7 0x14941b18b678b12 0x21c6230887086c7) (w 0xc1c19288ef16cd 0xd8c30183270a4a 0x1b84580838896cf 0x149443b8b67061a)) (q (w 0x2c061b18603064e 0x151458e802d1125 0xe240eb861f1127 0x17bc1b18603061a) (w 0x12b44b94b678a4a 0x7e439e862f0c62 0x161432d858b03f6 0x237c292889303ae))) (q (q (w 0x99406780c50f62 0x158c19280091176 0x17c458085ef16ce 0x224e3e383630a4a) (w 0x1b84252830b06dd 0xc9429285e5162e 0x179c43b80d30012 0xc9c29288930bca)) (q (w 0x16744638922864b 0x158c19646e18c02 0x17945df8625088e 0xdac1c480070006) (w 0x1b8419281dd0b12 0x21de193852506c6 0xc34449c27f15d9 0xe2443b860312e7)))) (q (q (q (w 0xd8c370832503ba 0x324c58e48778a4a 0x16141c4830d0ac6 0x149430182691106) (w 0x1b8419280070006 0x21dc202887706c6 0x23ba43bc3630a4a 0x16241c4830d0642)) (q (w 0x1b841928003064e 0x21dc53b85ef06c6 0x1b8419281dd0a4a 0x187c307432586c6) (w 0xc9443a8421064f 0x1aee35d800886c7 0xd8c2f346e181a6 0x189c0ed81dd0dc2))) (q (q (w 0xd8e19285250a92 0x1aec00282651759 0x12b432046bb8a92 0x22b436e84930dc3) (w 0x7ac0f78adf06a2 0xd8c3e383ed126a 0x1aec2f784090f72 0x14940ed81dd03ae)) (q (w 0x5bc2e24877864a 0x23be27987ba9107 0x16e460a83c918e1 0x8b4105887b0e1a) (w 0x2460080b30eba 0x15b443b8347069a 0x1f1c30088830f82 0x1aec2f385ef06c6))))) (q (q (q (q (w 0x75c0ed87ad126a 0x7740f781e903da 0x15240cf854b0392 0xd8e19288750a4a) (w 0x9a243bc525188e 0x1cc243dc1b11926 0x2cc3ae8c0f045a 0x1aec49a899106d2)) (q (w 0x15240cf88750a96 0x16142c58589064a 0xda63d6852506c6 0x1c64398c69304ed) (w 0x2cc3ae822d0b6a 0x1ebc4868bad1802 0x21ec3d6836904c6 0xd3430785e7049e))) (q (q (w 0x152c2b68309068e 0xc9443a8549033e 0x7ec0fa87c10b16 0x14941b1858510ee) (w 0xc34301840486d3 0xe2419288750ac6 0x331a580c52506c6 0x98c3d886bb00be)) (q (w 0x100421187b91602 0x276453b85e510f6 0xda42b1830d0c06 0x1614192854910ea) (w 0xd8c2c483510712 0xd8c60c88770a4a 0xd8c60c43698a4a 0x180c52146bb8a4a)))) (q (q (q (w 0x158c18648778612 0x17942ce8877149e 0x1614192887501a6 0xda429283630712) (w 0x158c50343698d76 0xda42f38a77061a 0x21d41b185850712 0x2a32192c525064a)) (q (w 0x2244321436382ee 0x4945b643698a3a 0xa6446f46bb85d2 0x118414587c490ef) (w 0x21dc278877d0f6e 0x1164230878a90f7 0x1e4422d88408f17 0x11ac3c3478b8f16))) (q (q (w 0x21b43dd47879042 0x21dc43d828b0f8a 0x34c136479191ea 0x16fc10e426d8bc2) (w 0xf9a43dc3470ad2 0x1bb2448c3090616 0x281e28e83f51536 0x20a2521c3ed0bdd)) (q (w 0x21423c3c78b0f0e 0x1c342d9478b86b2 0x11842358c769537 0x2d9e3be87c51603) (w 0x8625b6c1f90b89 0x11643db4bbf80b2 0x1e42623c7c517c7 0x78c461479185f2))))))))) (q (q (q (q (q (q (q (q (w 0x2efe5df821e9187 0x8341cf8a490f7d 0x1ed460783bd116e 0x31c649a87ad0eba) (w 0x31de1e883e1181d 0x2aa2662c3250f85 0x5e43dd4aa98622 0x3442074cc78eba)) (q (w 0x332666387b2881f 0x2ef252cc60514b1 0x3fc62d4ccb83ae 0x24660b8891898b7) (w 0x1a02554c3171551 0xb8457f468185ca 0x308e1708c2295ff 0x2521b1c2e306c5))) (q (q (w 0x1d22049c0930006 0xaf44334095846a 0x25ae164896a8e93 0x1de2666c51d0a69) (w 0x1e6a667c81d077a 0x2532668c75b077a 0x1cac43185350bce 0x1f14184861b0c1e)) (q (w 0x149c145827f0ad6 0x25040cf81b10f7a 0xa6449a88770f22 0x171c2cc8cd38a96) (w 0x17142d183b10b8a 0xc5c29b4cd58762 0x335666a88f499af 0x254a66cc38506dd)))) (q (q (q (w 0x6c410e81ef0516 0xfb42f54cdb843e 0x186421c894d0be2 0x21bc36786f90a72) (w 0x1b04293819f04fe 0x254c1d085991282 0x33543c8852d062e 0x24d466d80750f8a)) (q (w 0x1b0643b88f50532 0x24418080a90b89 0x8645df81eb03de 0x1b043de8cdd8362) (w 0xa6449a8cdb0f6a 0x1522360c87711ea 0x9942e2852b074e 0x86414381d703de))) (q (q (w 0x100c2f543a78362 0x325c2f889810f86 0x1f141e8898b0f76 0x337c66985c699bf) (w 0x2504180827f02ca 0x31142cc81f90a4e 0x23400483a712a6 0x336c66a87b70d82)) (q (w 0x21dc47a8299126a 0x1eec4c1887e874f 0xc0413f816509e2 0x16640fc85271282) (w 0x33543c88953188a 0x23d449a83a70f8a 0x13e466e829910ee 0xa6449a8cdb074e))))) (q (q (q (q (w 0x1eea1d3c87711ea 0x234c28986c18a12 0x5942a5861b0e6a 0x7bc18085c30b8a) (w 0xe9c0d7821903d6 0x24d43e28cd50f22 0xe9e14c887711ea 0x1cd44a388d30d81)) (q (w 0x152c054861b0122 0xc042e185c502ca 0x8645df81eb03de 0x336c1d380230506) (w 0x23d466a88770f22 0xe9e3e28299126a 0xe9a360c1b112a5 0xe9e43b88f50516))) (q (q (w 0x251e43b828b11e9 0x24d24c1c9031361 0x1745524cd38532 0x1514576856c99ab) (w 0x337664287ba99b7 0x234c1cf88b306b2 0x186c3958735124a 0x1efc3da854b077e)) (q (w 0x1d743e087c50efa 0x9c043808f126e 0x75c29582650012 0x1e4414382f919b6) (w 0x86443b8947074e 0x337e10f8075177e 0x143c0b28c330f75 0x1f1c3208301095a)))) (q (q (q (w 0x1cac38185790b1a 0x1e442f485f10c32 0x1f141d387c111ea 0x146c29587bf128e) (w 0x336c0eb81eb03de 0x8c5328009019a 0x8645df81c919be 0x29964a383a7043e)) (q (w 0x337e10c81d70a4d 0xd64194c3290f6d 0x24941d0839f062e 0x15341df861b0e56) (w 0x1f143de87bf0f6a 0x21c047875d0f82 0x1d44a383a70f22 0x17ba670c1d70012))) (q (q (w 0x33841328287019a 0x337c5df8219043e 0xc1266fc87714ca 0x1edc33c843b07e2) (w 0x70419b80fd0356 0x39c011810b0012 0x21dc173879105d2 0x267c2eb40198032)) (q (w 0x59400c8287049e 0xdf42c687c70602 0x1c6c29a857d0af2 0x199436588630e06) (w 0x286430d87370e56 0x1f0c4a687bf0a9a 0x1f043e2877d0f7a 0x251c1d388770f22)))))) (q (q (q (q (q (w 0x7ac0f782f911ea 0x87c5df8a6503ae 0x6666f82190392 0x6ae3dd81910eb9) (w 0x31d20e0c3bb077e 0x75c0fe42e78776 0x163416c806f0f7e 0x24240b587c70f2a)) (q (w 0x1eec45985090eba 0xb9c2d9858b09e2 0xb843c883170f6e 0x1cd4469873312ae) (w 0x67c39588630a6e 0x1f044a387c50a9a 0x1df40d887bd074e 0x21dc00c88f505f2))) (q (q (w 0xba60eb87be85cf 0x22c3e3821d0b1a 0x1e44459875d1212 0x23bc1d387c105c2) (w 0x234c39989570b66 0x1ed417c877d0e6a 0x1f042a6861b05ce 0x640d887bd074e)) (q (w 0x251c3e2879110ee 0xc160f680b485c3 0x22cc3ae808b043a 0xb841d884f30f76) (w 0xbe43be82e70f6a 0x1e4430d873511a6 0x1f044a387c50a9a 0x640d887bd074e)))) (q (q (q (w 0x153442e42e190ee 0x1e4443e42e79096 0x251c3e2854d02ca 0x21dc00c81b10f7a) (w 0xe9c3e082e10382 0xcde3da8c7511ea 0xcdc3db83171115 0x15340cf87910f6a)) (q (w 0x6c43de89470f8a 0xe9c3e088770032 0x1ee21bec4f3066f 0x1e5425a884b89ee) (w 0x13ac282875d030a 0x1e4430d873511a6 0xdf43dd854d02ca 0x251c3e282e111ea))) (q (q (w 0x21dc00c81b10f7a 0x24d419b83a70f82 0x7a449140198532 0xcde380855a85c3) (w 0x221bec42d01c5 0xefc40843a7835e 0x234004455b8eda 0x1db6162831c8e03)) (q (w 0x23d400c823919a5 0x21242a688588033 0x212661e85488f23 0x21de1a883591375) (w 0x1bc243ec3590af9 0xbf461546f18762 0x222e00c87b10482 0x1f0a459c5130b89))))) (q (q (q (q (w 0x78461448ef985e 0x24260e98bd491eb 0x220a397c72f0c35 0x32409d48838b46) (w 0x1ec44458aac928f 0x75c10c488b8032 0x28661a6803c9377 0xf461e983d10329)) (q (w 0x2432532c0c90565 0x30ca61ec88b0516 0x1eec4c0846b0966 0x1f1c3be87c50f72) (w 0x21ca669cc3d0f86 0x337e61e8cd30b2a 0xac2670c595152d 0x337c671c26303b6))) (q (q (w 0x24d448682cf0302 0xac2672c1651116 0x243413181db05fa 0xbe4669888b126a) (w 0x18146544ce782ca 0x338417c8cdf0b8a 0x339c51b85950c7a 0x222c49a824719ca)) (q (w 0x1acc09d4a3782ca 0x2c2c60c8bd51246 0xbf40ed8c4f0b32 0x91c4458935187a) (w 0x24d45568a370312 0x2ab449a4a379116 0x98c6174c4f9116 0x1ed41e885c69953)))) (q (q (q (w 0x125c30b83590a96 0x1cf43a186d510de 0x98c3e189810c5e 0x12ec4ea82b1023e) (w 0x162c0f785a30f8e 0x24d40c487951166 0xbf417c8247121a 0x28dc3df888b189e)) (q (w 0xf463dc8c3d0f8a 0xacc1f6811f1401 0x2d5c66982630bd2 0x243449a8c330be2) (w 0x1d0e62781651116 0x1f1c500c5a30c81 0x1ee43a184ad0966 0x30f43e287bb08d6))) (q (q (w 0xbe417e83d10efa 0xfd463643d1989e 0x28de27787ba8e87 0x129c1d88b73192d) (w 0x7bc13185c509ea 0x1f1413182b30562 0x1d740c2879496e7 0x21fc61983bd0986)) (q (w 0x1f1423587c71302 0x2dcc3e182f90efa 0x313c0b283d105fa 0x24d44868c3d048e) (w 0x26a45ab4c979116 0x13dc3da4cd38b46 0x2dcc6698c9719bf 0x24d41e88165048e))))))) (q (q (q (q (q (q (w 0x222c4868c4f05fa 0x7bc158488b987a 0x1eec27783d0926b 0x12ec66e43d19116) (w 0x26043e1488b8986 0xad402f813a96e7 0x8e46154c3d97aa 0x325e2a68616989f)) (q (w 0x31aa66ec2391851 0x237c4868c2905fa 0x17ba17ecc7b1222 0x74c17e4c6b81a2) (w 0x17a43e142fd921a 0x338616982b498f7 0xac2672c2430439 0x33a63e18ce784c6))) (q (q (w 0xc02675c0c9056d 0x24742954ced83d2 0xe7c18783510a92 0x8840fa80750742) (w 0x862677c1d30432 0xefc3ae823b03a6 0x8f42e34cf18362 0x24fc67887c10abe)) (q (w 0x643d883b10516 0x151c013890e99e3 0x243e0d881d31272 0x33c460a86bd19dd) (w 0x339c11d875d0446 0x74c0d8821903e2 0xaba677c0190f62 0x2fac1308b410192)))) (q (q (q (w 0x152c67787b519e3 0x8f40f887c1121e 0x74c0d889390432 0x33c2487c0190f62) (w 0x74c10c822103e2 0x1c6465f8aa099df 0xefc5e389b30f72 0x1ee450387b69543)) (q (w 0x17c4310849f089a 0x1f1c320863d081e 0xa5c3be81731542 0x1efc011802705f2) (w 0x1ecc02b85850122 0x1d741df8ce70f86 0x88415a80750f6a 0x1ee2207c1d319de))) (q (q (w 0x74c3d84a0799be 0x1eec235872e9543 0x17c431f84ad0a1e 0x7d41808165078a) (w 0x1534323894d10e6 0x1df42958cdb0f7a 0x1f141e887c105f2 0x93c67387c30516)) (q (w 0x1ec416682b104fe 0xfe432243c58032 0x19409a804d0f72 0x197c32882cb0f2a) (w 0x14dc19a89070d6a 0x80c100820706fe 0x16d42d98417045a 0x255c2ec862f044e))))) (q (q (q (q (w 0x1cd4431871b1206 0x2c395872d0e66 0x260400489750c2e 0x16741a8805f0f8e) (w 0x14a42c285890b16 0x643d8852d0a9a 0x2e08f87c30f8a 0x1eb2026cb010ef9)) (q (w 0x16143de8c930016 0x1c6c2eb851b19b6 0x260402686190e56 0x93c13f83c50cae) (w 0xbe415882b517aa 0xa2c3e283d10f82 0x1ec41668ce70f86 0xd5c383400b8032))) (q (q (w 0xfb425387b90972 0x17a435a82b30a36 0x1f0c32882631406 0x1f1c4c085f90bf6) (w 0x1efc0e487c5118e 0x17c400c87b103b6 0x186430d8b990aaa 0xb3402683d10f82)) (q (w 0xa2c3e280190f62 0x12ec3ca406585f2 0x2409b812d0f72 0x336c13f81b50566) (w 0x1f0c4a68ad10f7a 0x16342bc851b1952 0x1f141e887c10f8e 0x76c3df81d90392)))) (q (q (q (w 0xa2c00c87b1059a 0x1cb4481872b0e06 0x1eea100c00b00ca 0x12b428782038a0a) (w 0xc040b28201152e 0x134032873511a6 0xbe400581e903de 0x1ec4166828b0f8a)) (q (w 0x12ec51a400b8032 0x2409b87b8809b 0x1ec408f8057009a 0x1e5415c82b70032) (w 0x13600c87b105a6 0x2543dc8137056d 0x1ed45f5808b0eba 0x24fc0e987b3009a))) (q (q (w 0x643d882d30f2a 0xd444728528809b 0x6c40fc895d0b0a 0x1ec40e981f10432) (w 0x113427d40658032 0xcbc09b80d107c2 0x15c1d480090122 0x188c00c87b1056e)) (q (w 0x1f042e18adb16da 0xa0c03287bf009a 0x86401281b104fe 0x74c0f881f91332) (w 0xbe400c87b1052e 0x1f02026c00b127e 0x7d411d827f081e 0x30ac1588223079a)))))) (q (q (q (q (q (w 0x339c48787bd0a52 0x643d881d3052e 0x2e005893f05f2 0x11845c2404d809a) (w 0x1f1c16a800a80cb 0x2e00c87b1009a 0x151a026c4a10815 0xbf204ac5270656)) (q (w 0x2e00c87b10016 0x175a100c4a31879 0x11cc3dd4207996a 0xadc02b89988507) (w 0xbf60d7822085f3 0x2efa17cc2f90561 0xfd424c437f83e2 0xf3607d877c878b))) (q (q (w 0x1612207c1f510e5 0x8b43ae441783ea 0x2413082b28947 0x191e3a0831c894f) (w 0x197e24a8a8f0c65 0x22b432d86dd0e7a 0x1c6e09b8aa48e0f 0xff2396c3170f69)) (q (w 0x11644f043fd862e 0x17142c5873e8e5f 0x218e19287be8e67 0x96413c48e58f86) (w 0x13d427b832c921f 0x22b436283a292eb 0x298653085e8946b 0x2a3e27a84f9101d)))) (q (q (q (w 0x2b4640981a70fa9 0x1f42580c55f1639 0xc323e8c01905d6 0xb441584b9987b2) (w 0x2fae168863c978f 0x1722654cbbf0011 0xb6c31e861f02de 0x2ff265ac5a3048e)) (q (w 0x4943ca4bfd8032 0x83446e839e997f 0x2fee5fd866e91bb 0x190a677c3d30b8d) (w 0x645104cf18032 0x8ac3898ca29443 0x14d42f889ce8e27 0x194c37c861714de))) (q (q (w 0x93c53749cf90de 0x33ce0f882189947 0x2fda17ac22b05e9 0x29c01d4bf787ea) (w 0x13c0fe4cf58692 0xd644224cf780b2 0x33e61d0839f062e 0x1d7e4d7875f1009)) (q (w 0xc024d7c58d1985 0x9fc10c4cfb847e 0x98c2f44cfd8562 0x3406122830099ff) (w 0x32725c5cb8b092d 0x7d405a4d038362 0x12f43584d0583f6 0x342616386509a0f))))) (q (q (q (q (w 0x102a586c3c11619 0x12f435a495f92be 0xdac2c44d0b897e 0x341e25f8d0686d7) (w 0x31562f985fb18a9 0x140a0d6c0150359 0x77c17c4bd197a2 0x3436096800885f3)) (q (w 0x16d2687c0c1157d 0xc32688c6170c56 0x69c29a44018802 0x34560f1821c9a27) (w 0x15e24a7c083129d 0x12cc2834d17932e 0x346e60088489a33 0x87a68ec4c30f39))) (q (q (w 0x7bc6554d1f835e 0x163468b8cf09a43 0x348e1f085c49a2f 0x30525c6cb8d0cdd) (w 0x29dc2054d25846a 0xef458d4d278bde 0x1e763ce84c31a53 0x34ae31a8573092d)) (q (w 0x197a696ca991399 0x67232fc9030dae 0xf2468c4d2f9a0e 0x34c62618b1a9a33) (w 0xf7c5948a7f0619 0x2b1a699c9ef07b2 0x34d62d1864115b6 0x34de10f83ad0a91)))) (q (q (q (w 0x16dc283858b0dc1 0x1a9c354895711a6 0xd341a485c68d4f 0x34e601281bc8dc3) (w 0x266a69dc4b51735 0x180431f499b8032 0x34fe25a8b1a9a7b 0xc326a0c54b19dd)) (q (w 0x25562e289550726 0x72c0d281a11395 0x350e23385028397 0x288412784b30e0d) (w 0x12cc3194d458032 0x640e689a29a8f 0x1a3e00c868e9347 0x9a2604c5251811))) (q (q (w 0x16542e24d4981a6 0x255621289549a97 0x161a6a6c2430b89 0x7d42c34d4f83ae) (w 0x16945904d5183d2 0x32e2590c5c50b8e 0x354e5908cb987b2 0x2d26aac1cd0541)) (q (w 0x14742ed4d5780de 0x356e07980089ab3 0x35762b083df0b8d 0x357e00086610101) (w 0x358650887050af9 0x26726b1c22b15fd 0x16c1b7499d86b2 0x1e9c2f987aa9acb)))))))) (q (q (q (q (q (q (q (w 0x217425988368f4f 0x359e50a87b88f57 0x206a57ac1df15e9 0x14142838459077a) (w 0x246e48d82b69ad3 0x7e46b5c1ef0569 0x35be1d880b29adb 0x2f9a6b8ca7113d5)) (q (w 0x88c03a819f040a 0x35ce11782f697cf 0x1ad4684cd0905e5 0x115c22883c31ae6) (w 0x196c50a8b1b0d42 0x342468543c38966 0xef44448b1b08ae 0x1ee46b984f70f6a))) (q (q (w 0x2c32d83c30d42 0x1f1c0bf875d02ca 0x35ce1fa89e29a13 0x167c2c34d758f86) (w 0x1a7618b869c9aef 0xb246bcc00b153d 0x35f63e387951af7 0x32aa684cd0902ca)) (q (w 0x2c6a6bfc1f903e2 0x9246a94d8192b6 0x36160ed8d769b07 0x882684cd090f65) (w 0x34243dd4d87811e 0x141422c87769a13 0x33445bd4d699ad2 0x333c5bd4cd18f52)))) (q (q (q (w 0x35a466884c310ba 0x1f1463c872e96f7 0x6040b2828f0f8e 0x1d9c1dd87728e5f) (w 0x148c6894c4b9896 0x2c3978d0899a3 0x5341594d098f76 0xef44074d1382ae)) (q (w 0x35a628285090966 0x8726c4c4b31975 0x36360e98d8b8476 0x30626c7c0ed0ef9) (w 0x10cc6304d9183b6 0x8ac4334c618ea2 0x53469e826a9b27 0x1f026cac2d7025a))) (q (q (w 0x141c37786ab1152 0x2d5c0fa80b30762 0x21402884ad022e 0x4ec3008d3d18c6) (w 0x33c6ca826b0332 0x342427b81650556 0x365e0f786409b2b 0x1ebc5138c610f85)) (q (w 0xad446385f10c02 0x36543d94c61849e 0x24fc3d682d518c2 0x18045444c619a12) (w 0x1bbc35589609b33 0x1eb46cb84ad0a0a 0x5fc3ae82d7056a 0x12d44f04d9b82ca))))) (q (q (q (q (w 0x1f026cec7b90f2a 0x366c6ce4d9f8456 0x1eb427b81651b2a 0x1ecc6308d09127e) (w 0x365c1584c618f76 0x366e16b8d131b2b 0x47c46386011ae9 0xb543dc82b30562)) (q (w 0x13dc3dc8795096a 0x31846cd87bb127e 0x22742dc4c619a12 0x35d65a485d8913b) (w 0xb5448a4d9b87ea 0x31861468c609b3b 0x1eda6d0c1a711f1 0x1412630c4f918c2))) (q (q (w 0x21bc4698619132a 0x25846d1c6a50d52 0x1ecc3e2875d08b2 0x34240b2817f05ae) (w 0x369649f87ad18c2 0x186c1118d410f81 0x1aac43782f71152 0x12d428286ef0dce)) (q (w 0x1ecc3e2879508b2 0x5943dc8da50332 0x318449f87ad09ee 0x12b44c985d898c3) (w 0x24d616a89349327 0x30ca6a0c4591109 0x18f432085f1095a 0x356e07b8d5a9b4b)))) (q (q (q (w 0x13e43db8c610f75 0x135416b8d9698c3 0x365e0cc8bb5976a 0x7bc53c849f0569) (w 0x258a6d4c2d51b4f 0xc5c1b4496383de 0xb546314dab834e 0x190424f82b29b5b)) (q (w 0x36c616a8b089b5f 0x258a6d4c6011b51 0x35ba6d4cda905aa 0x7a40f68b1b006e) (w 0x190415a84ad09a2 0x1c09b809705aa 0x36a46d6826b000a 0xb546d74d6f82ca))) (q (q (w 0x365c3dd8d6f126a 0x34242188c6109f6 0x35ae16a8d6a9adf 0x1a06114807b0d01) (w 0x365e2188c6109f5 0x13426d4c2d51401 0x1a9c4544487890e 0x1f04353c22b0776)) (q (w 0x26544f04caf995e 0x152c5a24dad910a 0xec412485c6968b 0x234c30d85090a96) (w 0xbcc35286a910de 0x32ba6d9c2b908b2 0x36d63d687b50b46 0x3692657ccaf0f69)))))) (q (q (q (q (q (w 0x32bc3e284591b66 0x1ecc3d681651b6a 0x365c5da81990f76 0x32be6848c611ade) (w 0x1606030858115cd 0x32ba517c22b145d 0x35ac4394ae7851a 0xb546b5c2b304c6)) (q (w 0x283e18b8a0e9adf 0x206c40b87131025 0x11646d64da58ff2 0x20226dac8551b67) (w 0x36d41dd86a707d6 0x20fc389883a87d7 0x36941f587ff1082 0x339c13f852b19b6))) (q (q (w 0x17c42c581ef126a 0x18fc3208da91672 0x365c16a8d6b093e 0x5943d68caf15ce) (w 0xfae49f8d0918c2 0x1bae51786eb193d 0x1c4e1dd8b83193d 0x30f413585df0b11)) (q (w 0x20ca573c2b117aa 0x1daa5c1c8570966 0x29b23bcc7790966 0xe341f24caf885a) (w 0x215a6b5cadb0b8a 0x4ea6cbc7a50592 0x36d60598da580ae 0x22a26dbcd7d0f65)))) (q (q (q (w 0x1d7246acc9f11aa 0x25826dcc7b51a52 0x36ee3ae8a7194e2 0x35c63e38d710f29) (w 0x16740ed8ae70c79 0x17141ec84e695cf 0x2d5c2d18da90852 0xfac3db4dbd8492)) (q (w 0x5946dd87ac87d7 0x36fe3d9893f1b77 0xb543538dbd0f81 0x35c43da87bb09ea) (w 0x24fc3d68c6102ca 0x1ecc6df817f07d6 0xfac3e48dba87d7 0x35c630087c298c3))) (q (q (w 0x1ec46ddc2bd153d 0x594630817f0f2a 0x304a1f5c3eb0f92 0x1f023e4c1a711e2) (w 0x23c6111822b1106 0x1f143e384591acd 0xfac3d94c6189ee 0x36fe1278a2087d7)) (q (w 0x28026e0c1cd1445 0x4943cd4a0185be 0x9244414dc3901e 0x352c56d8bf09b8b) (w 0x1eba6e3c5950b0e 0x258c49a4dc9851a 0x37360ed89649b97 0x372c3204dcf9812))))) (q (q (q (q (w 0x9246ab4dd19a7a 0x2401980ae9ba7 0xad45e481d903d2 0x125a5e4c2d300de) (w 0x284458d86d706f2 0x76415a4dd58962 0x2240da8c3a9baf 0x338a61dc03301ee)) (q (w 0x2461d852705a6 0x4c427b82631a4e 0x1bc0584c3b825a 0x98c16982b29bb3) (w 0x3776037815e9bb7 0x377e00180050275 0x365e17988a91b2d 0x5626f0c1db0b09))) (q (q (w 0x378e16982b503da 0x2e26f2c2d31bad 0xcc012852713d2 0x22ec5e48a4f061a) (w 0x76c0f4849b09a6 0x57c06f80d904d6 0x378c6f282b3056a 0x134e09a82d300de)) (q (w 0x379e1598af71175 0x37a656d8bf10b89 0x37ae00180050281 0x7f26f6c3d31ba5) (w 0x2ca46524def8572 0x3645e584e3158e 0x37726f8c06f05be 0x37c0ad4ddd85be)))) (q (q (q (w 0x300a267c4cf1be7 0xbda6fac2df09c6 0xc1974da39b46 0x17126fbc36f089a) (w 0x34d46de4df99ada 0x167416f8c629b7b 0x37f61158a8c9bf7 0xae41778b9d0569)) (q (w 0x17644ca8494973b 0x2fb4647499587ea 0x161a5f6c3b1079e 0x76c2ce8dff86de) (w 0x380627a84f91bea 0x29ca701c2591441 0x5c449e4e058776 0x15d450f85c6927b))) (q (q (w 0x2fec29c854b0492 0x1ef40d383170a6e 0x190c37d88ad0d8a 0x92469945758f7e) (w 0x38143e08575143f 0x12a42c445758f7e 0x14e40e4851b056a 0x1ef40d3831717f6)) (q (w 0x190c37d8575064a 0x1f045af87bc8aeb 0x1efc2958e051b56 0x2d7e3e187b7140e) (w 0x1e52584c1351611 0x15d45af8b09127a 0x1edc3d78a0705ca 0x13ec3d887c7181e))))))) (q (q (q (q (q (q (w 0x212c27d45759096 0x17ec077897c96bf 0x2f22703c885144e 0x24643e18795026a) (w 0x303c3e2845913be 0x2d7c3db87b10f8e 0x212c17280750aea 0x2a3409a8c1e8aeb)) (q (w 0x7245af87b1056a 0xb943378687041a 0x15d61f587ad0aea 0xf0e66483c30eb9) (w 0x2fec0e48b510561 0x2d7e172866f0d26 0xf1c2da82c7066d 0x1c34539858d1362))) (q (q (w 0x1f025e4c65b0e7a 0x6843de8bc9143e 0xb943df8b5f034e 0x3bc6af4a1f8c22) (w 0xac4127827d01e2 0x1a4c5fd81c9008a 0xc9450f40458cde 0x40778a26943f)) (q (w 0x2041598661049e 0x279c24a8047023e 0x1ef450f87c307ea 0x2640228013034e) (w 0xb9445686dd0786 0x123c60e87c70f5a 0x1efa009c3990f5e 0x18ac1928c550af2)))) (q (q (q (w 0x69c0d082f10f7a 0x1aac4cb87c30412 0x190c44289df008a 0x318422c81790cde) (w 0x13ec1cc80130f8a 0x1edc3d887af0f8e 0x15d424787ad05ca 0x4333812a8027)) (q (w 0x27fc022c0c10003 0x22b449e89e50dba 0xad2023c3590966 0x1f0c0e483f514be) (w 0x1b743438a1f041a 0x12cc456866f0786 0xb943d78da10f7a 0x93c70340818f5a))) (q (q (w 0x6843df82b1039e 0x83c19281c9034a 0x277c34387c3041a 0xb946d087bd0cde) (w 0x1ebc04087c508b2 0x4c2ba87ad0f6e 0x73c02340138f8e 0x4c3d8408185ca)) (q (w 0x2ed460f8a8c8027 0x318a04cc7b905ca 0x2643d6412b8b3a 0x176c2b884928133) (w 0x1f0413a84ad0b6a 0x152c2af843f1ba2 0xfd42a48545061e 0x67c3df87c30a56))))) (q (q (q (q (w 0x152c2da87c082f3 0xe4c5948625148a 0x18046318d3d0b16 0x1c7c0d387bd02f2) (w 0x2d7c36886dd0e1a 0xb94456865b0ea2 0x69c6e787bc82f3 0x4ac4b281c917f6)) (q (w 0x5e63db82e502f2 0xdc1a5831f069d 0x1ef4563854b079e 0x67c0d3863f0c36) (w 0x196c5af85f10e56 0x1ef20e7c2e5110a 0x73c3ca42098a8e 0x11646d18171198e))) (q (q (w 0x1edc27d81790f8a 0x2643d6848f05ca 0x29344f240998f5e 0x34f42c584ad0aee) (w 0x5e61ac860118c6 0x4e00980990f61 0x376a04cc2630f85 0x331c4c087c31876)) (q (w 0xb9427d8d67110a 0x1edc3e284590f8e 0x98c4ef87c2839f 0x1e540e781350566) (w 0xa343e284591232 0x73e3e382e50f6e 0x5c46638c3b0f29 0x190427d84ad13c2)))) (q (q (q (w 0x98c15989351b5e 0x93c2568d94863f 0xd2e1fa8995092a 0x35ba1e7c19f17f5) (w 0x22b436e834b023e 0x36b21a5c7510e3e 0x1ee45da879502e2 0x116418f87c30696)) (q (w 0x1edc172828d0f8a 0x83a0e7c7ad039e 0x2fec343808100fe 0x83218fc2e50cde) (w 0x73c3d8434b8086 0xd2c4ff40138026 0x1b743438081008e 0xc7c456866f034a))) (q (q (w 0x1ed43e3835905ca 0x1ebc27a87b909f2 0x32440f48304808f 0x1d460787bd15ae) (w 0x7245fd820d034e 0x1ebc0bc852b12ca 0x190c4cb866f0d0e 0x1ee43df84f90f6a)) (q (w 0x2c4c31f408189ea 0x69625684ff02f3 0x2e7403e807f0001 0x279424b811f0182) (w 0x2a341788171034a 0x1aac34380810f8a 0xb94456866f0dba 0x1ee43df83590f62)))))) (q (q (q (q (q (w 0x11c27c87b509ea 0x69c3de40478f7e 0x93c192808184ee 0x1ebc0ed82b112ca) (w 0x73e172866f0d26 0x1252182c3b71a85 0x11a1a5c497153a 0x25f2023c7b1039e)) (q (w 0xb1c03e807f0386 0x191c17b8b9d0c2e 0x1f0c08f80c10be6 0xa344e884970f8a) (w 0x1b7435586870e56 0x22b4337865b033e 0x1ec4172831f13ca 0x1ed43dc835901f6))) (q (q (w 0x1f1c27a8c1d09f2 0xc7e0e483ce839f 0x1f021e7cce713a2 0x21cc2c58a2f19a6) (w 0xb9432d870d079e 0x1ec43df81cf051a 0x73e07d84f90f6a 0x93c2eb851b1bc1)) (q (w 0x47c1a543cf850e 0x83c0e4807f056a 0x162c1e7819f17f6 0x1b74343871f08ce) (w 0x19bc3a888850e9e 0xa344c087c5115a 0x1ed41728c1d0f8e 0x338c3e180fb09f2)))) (q (q (q (w 0x28ba1a5c4f50f72 0x165432d87c10e1a 0xd2c14688730b16 0x1ed402381cf19c6) (w 0xb9400984f90f62 0x179a009c3eb0f5a 0x14d42f8894d16a2 0x149c2c581a70e9e)) (q (w 0x27bc2e2854b0f7a 0x281c1e98cef0966 0x8ac3e082230f6a 0x19bc34982290eba) (w 0x11e17286430df6 0x171c2e1847f1455 0xc5c29b854b1aa6 0x73e69987bd034e))) (q (q (w 0x14ac6d58b010f79 0x88c02381cf0f86 0x8a43ae822b0f82 0xb943e386430df6) (w 0x140a0e7c7af0f7e 0x13ec1d884d318f2 0x186c2a58cef0b8e 0x1cac0e787c508b2)) (q (w 0x1f1c456865b11a6 0x8ac3e0822305ca 0x73e3db82290eba 0x69430d8b450a05) (w 0x196c6d688d30e56 0xf3e22c834b915a 0x2d720e7c8f1039d 0x5c46bd44d387a6))))) (q (q (q (q (w 0x15c63e38b090f2a 0x13ea2bac59714a5 0x2daa2b8c4d30ae2 0x152c2a985c71a16) (w 0xc9430d86510f7a 0x1f0c469872b0bf6 0x277c456865b110a 0x1f04112822305ca)) (q (w 0x1f1422c87c70456 0x249436583fc8aa7 0x1d742b881ce8b6b 0x1eb411587c10452) (w 0xf7c647457187d6 0x73c2b88d4b0b2a 0x88c3d887c10eba 0x1eb400982290456))) (q (q (w 0x281458d41cf87d6 0x171c2e183b10b16 0xf7e32d873d0446 0xac22b8c1a719ad) (w 0x19862e181ef12c6 0xf7a333c4590c35 0x1d3467343df8966 0x277c30d87c30a96)) (q (w 0x1f1422c865b0e56 0x1edc11182e5051a 0x1ec43e3822b0f82 0x23c40e787ad0026) (w 0x9da0e7c0130f5a 0x17141d8839f17ce 0x93c0e4857b0b16 0x27fc08f82b3056a)))) (q (q (q (w 0x1b1436e8693132e 0x88c456866f0c86 0x13e43da87bf06b2 0x13d43e387af0f72) (w 0x24662cc8a5a8d97 0x1ef40d385350a36 0x190c37d854b0abe 0x19c466887bc927b)) (q (w 0x17ec3e18baf064a 0x24f43e286171302 0x190c2a5872b0df6 0x15bc2ba83df0cb6) (w 0x88c17287c70d96 0x8a43ae822b0f82 0x1ebc27c84f50f72 0x8ac3e082231b7a))) (w 0x1b2e27a82290eba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,63),(8,123624987840968476690931730),(9,4543735177018993438919041351106608),(11,846849518089030855946956030024),(12,516155),(34,3062420740409147867142),(35,5050899385030162376155488477126703),(38,8154424767462272884882),(50,103367622207080622914215958),(64,11438017187702769074223),(73,113261375783055),(74,8634121186418619629703),(76,102816619585650),(95,4206100871776380977179),(149,1139547611231772860),(158,119859250954395),(159,3383607),(168,14832328853),(183,16980517073),(188,9335043396577268531262),(206,27112407080),(210,76471494611385897558982689),(213,106113677393936),(214,10847144907794660253719),(224,869283246352506959),(229,2176963526717933445159),(231,4543789647590164418706210602623034),(256,66800641758581733673107611),(257,1585390220311461920),(259,111834567592453638510764082),(260,127556637737062),(267,6494042137350181625991),(275,13577348635934796931113),(283,4132304886632685043728),(296,11585118260682304167978),(303,11806479192865823432736),(310,134704335896755),(311,921139219441970303187357958226),(312,7707625170669437038695704552898632),(321,136903762042976),(335,7505387856700126030729720984199195),(368,1094504467595583665),(371,9298276032309361516649),(372,11745452138),(378,96718234826099057001619488),(380,102816284008587),(382,824254950485901447),(386,12987052816778924777545),(398,14020088512500852293692),(399,770207349662416943),(402,16309379303),(403,138554908680404),(404,737366),(411,4427691511731091570728),(415,8560329705974532849870),(421,626470504595802672282905280574),(425,27506161805062804009533446),(432,827043686533867342118183862342),(433,436884901674221593),(436,4243233078742872473638),(437,1058470171944239243),(446,134700376170642),(447,103915594236043),(452,129207784546474),(467,824254950284607626),(481,4543735163719001390034020702101566),(482,12765664862997775466522),(486,118209782145048),(487,626470504595802672282905272382),(488,16174817343),(495,596757221245213858616895324209),(500,1080987069898670224),(501,1008911881325519001),(510,56831271426894235342291427456484769871),(512,1094495120135913672),(514,9187577560622870315190),(519,1139547061408465073),(523,129207784317098),(531,133605831155925),(579,9335174019114981859481),(580,1117015867454570648),(581,106113610784913),(593,79172420902959),(595,6936818045460759527558),(611,123709890977992),(612,1693419988130127897),(615,66196547657538609962229900),(616,139103053766856),(617,132506923425937),(628,1135030266232520860),(629,12987016787981636993041),(681,623996741871054377198452875311),(684,4132543606551738744872),(685,8265069165717538734161),(686,891425031574052344718489616454),(696,108202698242195238399959087),(698,1085496716571312273),(704,130305953980587),(713,4132561623150076985416),(728,36574175444400737622671392),(730,8376917447770257617167462351634511),(758,1099002567986659442),(796,136355885326525),(801,3473470),(802,213856219643910),(803,4612231017210392854588),(804,216055242899462),(805,26038665256),(806,222652312666118),(807,224851335921670),(808,27447951400),(809,3449143),(810,3023169),(811,1139547061408850107),(812,3547451),(813,3383358),(814,9335174029561080512725),(815,1032515441575152628765896966170),(816,73148904462267073267417264),(817,3547409),(818,3547417),(819,1693419987324903511),(821,3318049),(822,3350817),(823,3539006),(824,3187043),(825,3187015),(826,846779546028261515),(827,3186983),(829,2140056525022584700938),(830,2140029501773875068934),(831,3350827),(832,23878683284360327426474001),(833,2482238),(835,3547439),(836,9187564044322335940742),(837,1441220604597854256),(838,36574286084320138648584224),(839,2213875031463086571546),(840,37782916796576828725092377),(841,3547447),(842,3383611),(843,3416379),(845,2842939),(846,108202661326189092844003375),(847,309519165923766777377276010522),(851,5131915129334377348525699335839776),(853,3547457),(854,3318091),(855,195168951697480),(856,222656742391880),(857,1090000867430719627),(858,224306009833544),(859,1824024375511933004),(860,6774587278111916776881606179225670),(861,3394610777814538248221),(862,3023183),(863,2842959),(864,74962293209700666021634215),(865,3481935),(866,3514703),(867,186372858675272),(869,4543792122261280312361992352833583),(870,2842967),(871,3449175),(872,3514711),(874,3383643),(875,3416411),(878,3514715),(880,132504641470601),(882,874060931337305936670510252112),(885,279807093454708262015361998880),(886,100949254004974105169363023),(888,1117025214175707217),(891,299615645646426784365235789894),(892,3449191),(893,3481959),(894,65288746488181016082055303),(896,932341339932188806),(897,3383659),(898,3416427),(899,601692660903768064224295092250),(901,37783101318056363772248104),(903,13651153631026661179442),(904,3088753),(905,34155991763780352463994912),(906,1040427732666998930),(907,13577348635934797078569),(909,8080516174183870578843),(910,3416435),(911,3449203),(912,103366643802266),(916,94905288935628472513347613),(918,113256610586695),(919,76169447804097749049860158),(920,1950092727203282982),(921,72845455270018331017986108),(924,102266595106962),(925,126455515504777),(927,563009333223735356),(928,3121214),(929,123702776389715),(932,2398355985197953187869),(933,436899747296051262),(934,132506721845419),(935,563013732344234046),(936,3440702),(937,1035941177416278159),(938,2809918),(939,11806208975238712262685),(943,8855301942176215605295),(950,114852565094406981989916701),(956,9298140877039728304144),(957,9150287705671201398812),(963,1117015867252736089),(965,9298212923638247186507),(968,9150675058121249792105),(974,4340821930256225428030944488718353),(975,1135026963334570077),(979,9298248970029465772060),(981,9298276025712023183453),(996,2089303614924388966944045621698574),(997,4464621029226962952209),(999,1080959577744744497),(1000,102266795712559),(1050,8929205985121787617370),(1060,8523413693231168536710),(1061,1695834),(1071,12322934001327489499206),(1072,14832836817),(1073,16309346410),(1074,9150621011627119288416),(1075,292768064666468384),(1076,9150666047626010296409),(1077,1950094376940470304),(1078,83571004678233),(1079,3449209),(1080,4464634531228745654297),(1081,1139547061408858300),(1082,1094503917638443206),(1083,71333707672649395509747776),(1084,119311441690777),(1085,8597218681173656813710),(1086,13355924648408021327914),(1087,4464634536726706651168),(1088,13872496542763753201752),(1089,16980517040),(1090,66528238829630),(1091,2891838),(1092,436897547735777312),(1093,8389369885),(1094,131951059804241),(1095,1657421977235554384),(1096,1080981022584717456),(1097,1040455772226904243),(1098,4464634545523806371902),(1099,226507516444776),(1100,136355549880529),(1101,792358097817846377600728416288),(1102,508963937866727472),(1103,71334740879533037279838348),(1104,194071923425368),(1105,1058448728514674830),(1106,91277699689437103546294314),(1107,7084252354570109820987),(1108,11806425149670294937632),(1109,8855419025868775497821),(1110,3506238),(1111,8855139778499468304443),(1112,129204092354606),(1113,1085497267669303457),(1114,91277847263391892245962766),(1115,11142671185715952746510),(1116,4464548962835691454496),(1117,1094477525801844870),(1118,14020088512500382261301),(1119,109962371203209),(1120,132506990739631),(1121,1062978716488294539),(1122,132506923163787),(1123,16980541611),(1124,1139543212648243404),(1125,1139547611231568050),(1126,1589839395724034140),(1127,11806208973588706598929),(1128,103914385932352),(1129,3514721),(1130,279803768724178326556097503264),(1131,309514329630138468605683433504),(1132,2744382),(1133,360331405597065230),(1134,198094285300995605387404460046),(1135,12483739711),(1136,102814874558598),(1137,2892123),(1138,15503081578),(1139,139103322218696),(1140,15906381984),(1141,139102986444960),(1142,1040432131049119914),(1143,1135043460707270770),(1144,139092583391279),(1145,3481903),(1146,1058449279075877039),(1147,963870386218524806),(1148,279249568330465294),(1149,106115489980576),(1150,139101174358176),(1151,1040432131183337622),(1152,136354474958935),(1153,3416445),(1154,869298642199461942),(1155,213310893555784),(1156,103366643802259),(1157,12322934001327489499150),(1158,12215238719),(1159,11437499273745889943574),(1160,12886392895),(1161,1139516821147631770),(1162,103366643826827),(1163,2892079),(1164,8892389113699881304268),(1165,6899884020518647644294),(1166,1062978718233223343),(1167,1139547611231699122),(1168,94018647244934),(1169,1094504467595583658),(1170,3383631),(1171,29319698112943135964528654),(1172,29319845686895725640941582),(1173,1139547611231748312),(1174,1139543210634641553),(1175,119854485659731),(1176,132504104698016),(1177,139104395731104),(1178,139104127246514),(1179,1044962120432017583),(1180,1040432130981970062),(1181,1134992872366907451),(1182,41377110011422233033532717205750734895),(1183,12886327359),(1184,130303940485286),(1185,1085481871218172070),(1186,132505111224486),(1187,981870491076845706),(1188,13208413754460270542886),(1189,128650578813027),(1190,133056611278947),(1191,842269899086766219),(1192,1139523416203935892),(1193,1117025214578606256),(1194,1085489020795486384),(1195,3481969),(1196,1085489020191482032),(1197,1135030266030686301),(1198,15772238013),(1199,69521278372144197561409710),(1200,11806208975237906956305),(1202,1089974476467519658),(1203,6494024117452704669832),(1204,981878737481195666),(1205,37783211921949166332543005),(1206,113809252556943),(1207,129756332163184),(1208,226507516346456),(1209,8523413692131522830515),(1210,120409946644614),(1211,1855518784765788192),(1212,12550815898),(1213,3099395317538511470598),(1214,234209172063862790),(1215,206723823378548),(1216,138555109056627),(1217,15385147569556775731260),(1218,96218744406158),(1219,11745411214),(1220,131949784834155),(1221,132505379938511),(1222,3121467),(1223,129207784136843),(1224,129207784038539),(1225,111834973213594453799485490),(1227,3481963),(1228,12685009038),(1229,11585073225236054728730),(1230,109411771653779054783848495),(1231,139104060145781),(1232,139102986403949),(1233,481918149437308975),(1234,1085497268072218825),(1235,11437445230550093021231),(1236,1117027414004564156),(1237,9298248997517256466510),(1238,1139544860908855483),(1239,109412398870107956040917039),(1240,14020088508102268911676),(1241,13577366650333239574576),(1242,121510599155912),(1243,9150670557827942711496),(1244,136904298930380),(1245,129204428857510),(1246,121510196502728),(1247,9298280542513307254996),(1248,136904768684149),(1249,139103993299101),(1250,9187577558973267247304),(1251,1914089222441615402),(1252,8486326530506415587462),(1253,2176963526717463412742),(1254,132506252378321),(1255,1042418959786412277015595376678),(1256,1094477526070509718),(1257,1094477526070542490),(1258,106115422830746),(1259,109962371137673),(1260,133605831188693),(1261,138555110105305),(1262,1094498968359362743),(1263,563016481593032766),(1264,436899747295903776),(1265,414381199000584218),(1266,3948017612972844769342),(1267,4612122917624525439038),(1268,127007620407462),(1269,11806479192865823260701),(1270,13356005721448725102666),(1271,1121528813870252208),(1272,123709622419609),(1273,132505110650929),(1274,7626978365443625745080110658600992),(1275,16175136976),(1276,1085495068109471920),(1277,36574175471427284195606553),(1278,62871522110311706454532236),(1280,139104395952285),(1281,1099011914909311159),(1283,737358),(1284,133604756594739),(1285,13577312604388730871887),(1286,12987052816778924392473),(1287,3800425643785434152982),(1288,3407934),(1289,569517707998579937309006938246),(1290,4612122917624927993888),(1291,1855551773738893372),(1292,128103306305670),(1293,9187577559523492823249),(1294,133606435250378),(1296,32989308665882),(1297,279255615845777434),(1298,37782510927659966860099613),(1299,34088551858198),(1300,3579082729848245305369),(1302,65893393987040003142942866),(1303,111225344855148633803726895),(1304,75264635363109005894017224),(1305,29319845736435871566266394),(1306,355825057190625294),(1307,1794144),(1308,13208413754460270772294),(1309,129207784259659),(1310,8523413676186859257991),(1311,37783212016548400826384464),(1312,8560329705974331457736),(1313,133605830836307),(1314,1121530463808970968),(1315,1139547611231781084),(1316,129758143275051),(1317,972895731106103367),(1319,9298276039463033012434),(1320,3579082729848245248025),(1322,1612416766616289350),(1323,73752592536779443454320793),(1324,1139544312226996437),(1325,8707921672962785788108),(1326,972895731105456151),(1328,1099011912291991699),(1329,100949475365906288218857546),(1330,846779546229465235),(1331,1121528814205984976),(1332,911186135677808726171221499951),(1333,79172421165135),(1334,116560246309013),(1335,1396151622304153638),(1336,292768063793922065),(1337,4612194984014522073136),(1338,76473708761179823231574216),(1339,133605831123122),(1340,16980541660),(1341,66497229585940075653529739),(1342,4612172457219889520669),(1343,9187573055923462799573),(1344,26297235985448724523532298),(1345,106114684551325),(1346,36574175480427336356495400),(1347,2842686),(1348,9003105606939157643476),(1349,9298276039462093471922),(1350,35738289045536),(1351,14429143118),(1352,134156726722611),(1353,136905372786896),(1354,1040432130444902538),(1355,1139540462862344379),(1356,9187573055923462873301),(1357,1855545176132223056),(1359,35738289143840),(1360,11745452090),(1361,7708172398800109287980992372891677),(1362,792729753094414482),(1363,225331384385924658206408327174),(1364,297137346941367964621597106216),(1365,106115422879904),(1366,132504104689824),(1367,4612194984016132833342),(1368,111225787599529900205940815),(1369,941305654608904224),(1370,75264524642109967228846280),(1371,34155991687204314250870816),(1372,103366643630131),(1373,66498742345056558871937164),(1374,8707921672962987213006),(1375,34457559077345613054541842),(1376,12765628834750780817487),(1377,1932097572630626384),(1378,4169401060405654708286),(1379,139103053611165),(1380,1139540461520126109),(1381,139104060407985),(1382,1693419988130340905),(1383,74962256293718162583216328),(1384,8486430115490425069607),(1385,1085494518957662409),(1386,1085473625686147217),(1387,1121523315976626377),(1388,132506990485703),(1389,132506990485680),(1390,1085495067505336465),(1391,1094504467595583690),(1392,1139544311555875029),(1393,1504253408134668358),(1394,846853145309220565352855535686),(1395,76473229042228024200052892),(1396,9298276039463033086162),(1397,8597223194668955984042),(1398,127008761258150),(1399,1139516821147566234),(1400,73450951463264434129682638),(1401,5132051339918259620950751416254652),(1402,846779546028187787),(1403,1058449279075721355),(1404,118207768879242),(1405,63475173277808086433841299),(1406,11806479219254303875113),(1407,562985691509030944),(1409,12618036865563303231567),(1410,63144820480378256494233441151901745212),(1411,129207784521915),(1413,129205569806490),(1414,13577366650333038387277),(1415,13577366650333038239821),(1416,132506654998729),(1418,121510733349021),(1419,15772434634),(1420,79169199677487),(1421,436899746759032864),(1422,1044962122311057582),(1423,8929061901822569136274),(1424,1121528812595183792),(1425,136903762043084),(1426,1121523315976511686),(1427,12987070831177098764368),(1428,136903761952921),(1429,9298280542513307295960),(1430,76171514204273961841959128),(1431,9298280542513911234761),(1432,8892389116998885998797),(1433,139103993299146),(1434,11806479192865823481888),(1435,309519165923712737481087778833),(1436,139103993299131),(1437,9298280542512233455817),(1438,522480785270915134),(1439,127006881423459),(1440,842273746773524627),(1441,8707921668563933954147),(1442,132502963167313),(1443,34760417753075723381891134),(1444,3039294),(1445,2974049),(1446,1094478076094898330),(1447,1914087023150121030),(1449,6493974576207536177288),(1450,5132066197314388150353245138157755),(1451,139104597450940),(1452,9187573052624927908041),(1453,139104597401788),(1454,132506923434129),(1456,34156139337730741036646417),(1457,8265136760399987286172),(1458,1842034374364004401),(1459,16644243545),(1460,1121529913046376658),(1462,132505111339184),(1463,1121529913046393045),(1464,132505111371936),(1465,138555110080629),(1466,1094477525197996179),(1467,1085463728873496722),(1468,34156139369260888915304480),(1469,7140032177226189398194071995605024),(1470,1044962121035997319),(1471,9150666051479267909830),(1472,1121523315976560841),(1473,9298239996914467348573),(1474,12618090910408166268950),(1475,12618090910408166268998),(1476,8965964399367460831366),(1477,227808473021303582470382632986),(1478,279256166205571098),(1479,8892375600151817486536),(1480,819746951604134034),(1481,139104597016753),(1482,136355549880537),(1483,37783396502006285545832488),(1484,1085484072456224913),(1485,12765561280206010277917),(1487,60147638608553252579704846),(1488,1058448728716075162),(1489,37783396411922195216072729),(1490,1094503917571096746),(1491,562985691710447664),(1492,14020088505352482938909),(1493,9150404769024406110233),(1494,8523413684433464967302),(1495,1747432393037717551),(1496,123709890822301),(1497,1819489987075645487),(1499,792729752825897095),(1500,72846451542859436610936974),(1501,72846377854976078946623630),(1502,132502896590990),(1503,96768768655499),(1504,8486322025257252274310),(1505,1585388571379564576),(1506,8670987648019868237962),(1507,1139516821147631786),(1509,8117414157133615882380),(1510,70427603630808318149271692),(1511,16980345009),(1512,7708187196958688130282974519984208),(1513,896342341883292443312474710090),(1514,103366643761299),(1515,132506990543037),(1516,990879889489084564),(1517,94905289007702009469853725),(1518,96218677100583),(1519,85768416796689),(1520,75264487744115471537578184),(1521,117655865139289),(1522,124258908258418),(1523,3288653839),(1524,623997044361407791259610415304),(1525,1139544861982597307),(1526,911200341183801878918338584624),(1527,1117025214578606255),(1528,8265082710607321956496),(1529,8966135548799832473746),(1530,76473561110659443088392348),(1531,111829918476942290041921591),(1532,129206173147179),(1533,279249568330498086),(1534,1396179110363324454),(1535,1441257438036066336),(1536,127008760782983),(1537,139102986543292),(1538,9335174031210079281335),(1539,1121528814205796553),(1540,9335174031210683621558),(1541,38386042742666413368365827767422861486),(1542,79170139185167),(1543,113259361722383),(1544,105560699969583),(1545,12322888959833724805134),(1546,13577312602188029493265),(1547,4462669911485913097198725470716042),(1548,132506923581610),(1549,138544975421531),(1550,138553095626845),(1552,105563586043937),(1553,562985691509047338),(1554,103915661418662),(1555,27808651518889292021841934),(1556,846779546095444138),(1557,103366643810479),(1558,824256600088977543),(1559,1135043461848514738),(1560,534850549165912247018506551430),(1561,4464634536726975152160),(1562,102816283975834),(1563,109420848037343917704527946),(1564,136352328212647),(1566,8043694750228364476572),(1567,8486466149785069477952),(1568,127008760971335),(1569,1139543759182545066),(1570,1139547061341700271),(1571,136353803935833),(1572,139103993348271),(1573,1080977169931051089),(1574,1134992874514653275),(1575,106115490078895),(1576,9150566928848098377817),(1577,39881627076877574323610770959315894412),(1578,4612231018310575874088),(1579,12322906976431257542726),(1580,12322906976431257542670),(1581,968374537145409671),(1582,8929070911221920907410),(1583,981884786002575423),(1584,76171477153080652962709536),(1585,1139547611231781052),(1586,71032730812578761746538634),(1587,1058470170803527855),(1588,1135028616763613340),(1589,1094498966211616915),(1590,1843286),(1591,1843278),(1592,6775072594737610544871108510490672),(1593,123709286932626),(1594,1761376),(1595,1085491219280551951),(1596,85770296369245),(1597,134154512908402),(1598,1040455770549117063),(1599,788210208870621318),(1600,96217066512527),(1601,842269899086774417),(1602,1843290),(1603,360331405865500686),(1604,123709286916241),(1605,1067481219825541326),(1606,96768768532615),(1607,1139540462124204220),(1608,139102248304811),(1609,15906332847),(1610,132506923581615),(1611,1693419988130340967),(1612,8265100726655300206736),(1613,14020088509751603241019),(1614,15906234534),(1615,12987016787981905813536),(1616,13577348635934797389872),(1617,1396214295138066470),(1618,65289410570967669760229521),(1619,132506655137993),(1620,792729752825905286),(1621,1121528814205984944),(1622,3948013103325701980174),(1623,134702188167317),(1624,134155586912370),(1625,119853948723275),(1626,139104932995265),(1627,12765628834750780792858),(1628,132505379938449),(1629,563013731270246460),(1630,5111783787408283668599256194359496),(1631,85768014356507),(1632,16108036313),(1633,13355929156955920621615),(1634,15772475506),(1635,123154966519841),(1636,123158188392481),(1637,132506923163790),(1638,13208386729564038815782),(1639,9298086833846011830353),(1641,1139547061408899260),(1642,792729752087707787),(1644,981899631557959818),(1645,1117024664487215270),(1646,869298094726308010),(1647,1794126),(1648,102815746990234),(1649,1094503914685292727),(1650,1085463728873414798),(1651,1094478076094898346),(1652,846779546565165170),(1653,842270998262898835),(1654,106115489947808),(1656,3473467),(1657,103915594268838),(1658,114908562792582),(1659,1062952877964779659),(1660,827014676888993628745944915982),(1661,869298093920878737),(1662,6936818045462236225706),(1663,1099011913835569335),(1664,106115489857681),(1665,130307631538351),(1666,1067467471634702478),(1667,1824026575072108616),(1668,1135030262205456471),(1669,1837537373954220104),(1670,842259452384067718),(1671,34457559077345613054541851),(1672,931042135330241528719900909616),(1673,995398333932773533),(1674,1058442681200525451),(1675,4612194984015730008106),(1676,106390084321065885076029457),(1677,8523413693231168536719),(1678,7895909093815544946774),(1679,824255500577259655),(1680,1121528813869990059),(1681,1085497267669303441),(1682,13577312602188029632529),(1683,8966135553199758000274),(1684,3579082724900241408017),(1685,7708172341677700124820318760296474),(1686,9187573055923462873297),(1687,4612122918723365797928),(1688,4612122911575868964893),(1690,1139543209493790877),(1691,8523413689380864647334),(1692,126456052375695),(1693,12765583798204147130397),(1694,1139547611231649980),(1695,3579078221850369851421),(1696,544999333096513598),(1698,73446855664506345412321306),(1699,14020088509750865256508),(1700,116010960470195),(1701,1139543212648169648),(1702,1085497266528444561),(1703,129758144315567),(1704,15772238001),(1705,1121528812594921617),(1706,94904624722236330264117295),(1707,7674638256169058181262),(1708,13651108587333000773682),(1709,100615582834826),(1710,1085494517279621265),(1712,481939041164967978),(1713,4612194960923368480800),(1714,981897982156300431),(1716,871575681714698272472981307409),(1717,72846488503912025076138128),(1718,15906332826),(1720,139104933027954),(1721,4243165518152533000218),(1722,522480784197009458),(1723,129206375235754),(1724,4362567712),(1725,68723839074333),(1726,138548934615072),(1727,136905372786877),(1728,623989487689213108793859620896),(1729,136905372631185),(1730,129206375235771),(1731,932341341542989959),(1732,4612208489316584243260),(1733,96218677125262),(1734,102816082436238),(1735,83568722632727),(1736,132506923581627),(1737,4169256928723025125408),(1738,1139531664621789362),(1739,792357796324418850234189602848),(1740,76473745663672971553325268),(1741,4280162589091381624882),(1742,139100771729547),(1743,131945757810735),(1744,3800308532600855977998),(1745,5131915131752229028287354331594784),(1746,981870491076804751),(1747,9335151509912937791675),(1748,139104395952315),(1749,284758551601733290343841325103),(1750,76471494611385897223438368),(1751,9335115471218233794738),(1752,139103993028762),(1753,76471494611385897156329504),(1754,4422080329850899015947756206391432),(1755,138551351279648),(1756,7600707130047165087776),(1757,292768064599228445),(1759,98410317701146),(1760,3947882487389689864218),(1761,8043708243427744768027),(1762,16980517009),(1763,626470506330012834728263368848),(1764,16711360566),(1765,9335142502711602667702),(1766,1090000315057922230),(1769,8892267480221964443790),(1770,3579078220201102409754),(1771,103366643630219),(1772,7674566196924947480712),(1774,9335043381186522202257),(1775,119857237680263),(1777,842261101785858196),(1778,102814874550411),(1779,73450914358082910672863366),(1780,72846488503903778537603216),(1781,119859250946183),(1782,8892262976622337073294),(1783,1062946280492335165),(1784,626472921414338682616343060625),(1785,66498779112442267255906444),(1786,16980222109),(1787,38219726978965011892785803203463151766),(1788,1085481871956377754),(1789,1139547611231772829),(1790,508942496181903392),(1791,71335294308875746952953994),(1792,9335110965419515814026),(1793,517946946456313882),(1794,37783101309056311812931632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088325,get4 s2088325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26044b1ccff0f85 0x1cac1f686170be2 0xf7c32d89e50a96 0x2dca4cac7c50f8e) (w 0x1cac3df861719c6 0xf7c32d89950a96 0x1f1c60e828d0f8a 0x1ed43dc86cb1106)) (q (w 0x13e427a87b10f82 0x4c111822b039e 0xbc2009c7ad05ca 0xb940e7c66f0d56) (w 0xf0a4cac2b90d97 0x1edc3dc84fb09a6 0x303c1de87c88787 0x5c46bc44d38eba))) (q (q (w 0x1ec415c82d30f2a 0x163440b40138026 0x5c454f49ff902a 0x2d143334a058f2a) (w 0x196c469872b0a06 0x1fba50fc459115a 0xe640234a2b862e 0x2c54023c4fb0786)) (q (w 0x354c18480df02c6 0x8ac66387c100de 0xafc5d382f30446 0x1ebc172866f0d56) (w 0x7ec0af43c38f8e 0xa942e184ad023e 0x1efc2a58a1f039a 0x8ac2a986670f82)))) (q (q (q (w 0x2e9c32c872b0446 0xf0c3e2866f0cb6 0x1f1c15f87b705ca 0xb943e382bf140a) (w 0x341401b8ac88787 0x562502c06f0162 0x25b406c8df111ee 0x1bc5f68a050112)) (q (w 0x1aac38682f7198e 0x25b63da866f0cb6 0x1efc08f82591b81 0x34f44e18ddd0f86) (w 0x1a9c27d8cc709aa 0x1ebc172896d0732 0x187c2e046a791e2 0x1f040b78b570b46))) (q (q (w 0x5c43a4416f8d4e 0x23c40b787950d4f 0xfbc00b416f85ca 0x192c32886730d6a) (w 0xaec4b6c54d0aae 0xbc433383c70782 0x234c355872b0a06 0x19bc32d81a50da2)) (q (w 0x11646d18a07115a 0x18643888a2e834b 0x18fc32085f10b16 0x6941cc84fb09aa) (w 0x1ef20d2c45905ca 0x2fec28d852f163a 0x16543df81cd1986 0x199c31e854b0b16))))) (q (q (q (q (w 0x221439589970be2 0x1164172865b0c86 0x1f020d2c1a50f82 0x694111822b079e) (w 0x6963e287b705ca 0x17c44698bc30c7d 0xaf4179868d0d52 0x11640d2879502e2)) (q (w 0xb941e1816f0f8a 0x4c3db83eb0f5a 0x6960b8879a82df 0xf0e12c83f50bb5) (w 0x2e9a1e7c28d02dd 0x2e321f5c7c705ca 0x17ec0e689a3017e 0x154c44289df0f7e))) (q (q (w 0xafc22c83eb044a 0x9cc17287c70f8a 0x1edc3d683cf017f 0x186a1e7c16f0026) (w 0x140c1e383c112da 0x22b446986d108b2 0x2a121e0c65b0e56 0x17c42c58615044e)) (q (w 0x12c4257863f0c82 0x1c3422c83c1095a 0xf06172865b0e56 0x278466382490695) (w 0xf1c2568178878f 0xe6442583c10f82 0xf0615d82e508b2 0xf0427d84d502f1)))) (q (q (q (w 0x1e5414687c508b2 0x1aac17882e50d4e 0x1f021e0c2e50cde 0xf04111822b0696) (w 0xa343e2845905ca 0x5bc00987b70f5a 0xb94023416f879e 0x281a023c22b0f82)) (q (w 0x123c3de854b0ae2 0x1f040238d7f0b86 0x7c40fc86cb0456 0x1edc15c86430df6) (w 0x11e3d787c705ca 0x1f041a5c1f90b85 0x2e9c2a582230456 0x1cac02387c50cce))) (q (q (w 0x1f1c17287b70cb6 0x11c14680be808f 0x5bc00987b70f5a 0x21442598830808f) (w 0xf064788994817f 0x11e3d6804702de 0x220b7c3d30b89 0x7ac2c243c780ce)) (q (w 0x17946a485e6879f 0x154e12c87c287d7 0x2b6c2148ac709cd 0x1efa346c63d0c82) (w 0x1a342c58595133a 0x8a43e0875d125a 0x1b2e3dc82230456 0xfec3e284630c29)))))) (q (q (q (q (q (w 0x147429786c918c6 0x3043de864f129a 0x2b1c4f2849715da 0x190428d85f1095a) (w 0x162c2be819f0c7a 0xd645fd807d00fe 0x1efc0e688b7133a 0x1a1c45686dd0532)) (q (w 0x265c32d872b0cde 0x924638407d8c86 0x175a03fc5951a6a 0x19042f884e31686) (w 0x1f04517858b0c7a 0x4ac3e1825900fe 0x1ed414c828d0f5e 0x26a2095c4f509f2))) (q (q (w 0x153431e87bd064a 0xeec51785b90b16 0x4ac3e2807f0f82 0x1b2c353879500fa) (w 0x1b1421882990782 0x1c343378687115a 0x1c7c32189970cb6 0xb9427a87b90ea2)) (q (w 0x17b203ec4f90f6a 0xfb42e6824f0a36 0xd644f289a30afa 0x17c43218997039a) (w 0xa3449e87ae80ff 0x254a095c4f509f2 0x4ac4c087c3064a 0x1d741ef85c507b2)))) (q (q (q (w 0x88c11582290f82 0x196c39e86350b16 0xafc6c4807f0f7e 0x13d43dc8c1d0f8e) (w 0x2e9c17284f90f6a 0xb94023807d0f8e 0x1932009c0130f5a 0x177c31e40478252)) (q (w 0x7242c5807d8562 0x146c295857d0aee 0x4ae16a8ce280ff 0x7e42c243c18cae) (w 0x4e00987ba87b3 0x3102023c127008d 0x4c3d943df833e 0xfc61f8897a8027))) (q (q (w 0x28fa1fdc49d0c81 0x32dc3df45cd8b1a 0x195e0d38ccc8bdb 0x1ef2353c3bd0eb9) (w 0x134e3d787b709a6 0x69c364cbfd0f61 0x194c3e187bd0f5e 0x372c43946cb8ea2)) (q (w 0xb6c669471185a2 0xa3c38886ca91e3 0x2752388c7ad0026 0x125c2be811f0392) (w 0x284438286d706b2 0x15f63da8c4d0a3a 0xca63da8dab0651 0x24b618081e912c9))))) (q (q (q (q (w 0xca249ec2cf0302 0x1b2c3df893d0afa 0xca600987ad0e22 0x152c2a686610fbd) (w 0x17cc4b2861703d2 0xca43f087e3120a 0xa3c36582990e22 0x1eb432d872b0026)) (q (w 0xca63dd87c30f7a 0x1e543d884b50d75 0x67c6698cda8afb 0x268c14782b917fa) (w 0xca429587b104b2 0x1d4432980130f7e 0x2c72330c7af0f5a 0xa3c3e2898112fe))) (q (q (w 0x14ac32d872b0026 0x103a194c6610652 0x103e1688301051e 0x1efc1ac86a7073d) (w 0x198660786430d86 0x2f8c44446cb8f6a 0x1d743e284f5077a 0x24163da87118f72)) (q (w 0x5940c586cb051e 0xca43d68013081e 0x1b2e166892c881f 0x62c330492d8026) (w 0x4c3d68329125a 0x1e7441546618f6a 0x34a43b5479d8ed2 0x34243ce84f50f3e)))) (q (q (q (w 0x24f449681650316 0x103c3308a070026 0xca63dd87c30652 0x103e3da83590af9) (w 0x325c42746618f7e 0x2412496c845109a 0x101c22646618cc2 0xa3c330493d81ea)) (q (w 0x25b60b281810316 0x31c24bfc2db0025 0xc04111824503ea 0x190c34386c312fe) (w 0x4c3d6896d0cde 0x69c65b882e92db 0x1f5a4cac27715a2 0x24b44ca87d5196e))) (q (q (w 0x284439586530dae 0x472496c65b0ea2 0x6dc1a689958052 0x2c7466d8cc10ada) (w 0x93c2f885df125a 0x2fac08f849f02a2 0x7d44ea84ad178e 0xa3c55688eb03d2)) (q (w 0x24b616887ad0602 0x91c2d18d6b1b51 0x162c25185b69347 0x1c3425688ab152e) (w 0x22ae625865b1636 0x1f02502c9351b5d 0x1ed426984a38946 0x1132269c8ab09ea))))))) (q (q (q (q (q (q (w 0xe8458e830f0bba 0x1b8c18389250ada 0x12b4302850709ce 0x2e7a455ca9717d6) (w 0x178c31f844d095a 0x377c0db8cdb0bbe 0xb4445589351ada 0x2faa455c4fb0f6a)) (q (w 0x84249ac2d11b4e 0x12b40e48507122e 0x245e1688a9703fa 0x287e34384a3041d) (w 0x1cdc2d9861710a9 0x245c2c58a1f0e32 0x6dc183800300e6 0x336c2a5856d033e))) (q (q (w 0x24d42f885df163a 0x43c26988ab140a 0x312c14782ff0232 0x6040c58c0f1346) (w 0xca43d6892d02ca 0x1ce009896d05a2 0x21743d48bdb106d 0x1efa269c7f5109e)) (q (w 0x303c3378687116e 0x185c26947378f5a 0x196c508872b0d2e 0x145d6897509a7) (w 0x30bc1f582690be2 0x3d413448ab8f5a 0x1f9a48bc5e9089a 0xfb44f284951b86)))) (q (q (q (w 0x1ee43df844f122e 0x1b8c36b85f10a06 0x256c32d8a1109a6 0x199c3e244d389f6) (w 0x13d43db865b0e56 0x152c455853b09a6 0x17142e18adb0762 0xc0416c81f912a6)) (q (w 0x1eb4009828f048e 0x3602269c0730652 0xa3c00948ab89ea 0x6040c58661122f) (w 0x1eb400984d302ca 0x1f9c45a881489a7 0x1f044d787c68cc3 0x284438287bf0f62))) (q (q (w 0x24b61f5851b0f5a 0x151c003852717e5 0x6c0db832d012e 0x15b41f180b50172) (w 0x183c21083090616 0x128c39b4421925a 0x7dc21047378f5a 0x1cdc12287370602)) (q (w 0x134c48b83290026 0x734426432980e6 0x151c42244218fe6 0x16e42b9854b0a62) (w 0xe8418784210b6e 0x1984106819f073e 0x1c3434386c3041e 0x108632d866f0c86))))) (q (q (q (q (w 0x88c1228c4b181e 0x103c3dc45739506 0xca427a85730f7e 0xca626987ad0026) (w 0x303c62584a30841 0x4c26983290316 0x2ab400943298f5a 0x10863ce880c881f)) (q (w 0x108427a895b1b71 0x34240c5818102ca 0xca40398013081e 0x1f1c70287c0881f) (w 0x2aac11187b50f7e 0x1cc20783290026 0x312c45584208653 0x5940c0818b1a12))) (q (q (w 0x4c039840f0652 0x2f7c3ae40738f76 0x205c11687668653 0x103e63c87c6845b) (w 0x2c009828900e5 0x10861dd87c080e7 0x18d43f18e0310b5 0x7241a885870b16)) (q (w 0x1b7465f8b8d092e 0x134e32d873d115a 0x16dc3ef8da1108d 0x7242a385870b16) (w 0xe841068351061e 0x1b143438957073e 0x15ce456866f0c86 0x19862cc8de912b9)))) (q (q (q (w 0x2c6c3dc84b50f29 0x352c56d8c908e6f 0x24cc0c582ff1b8e 0x222c323479d8b2a) (w 0x1f1c3ca87c50f86 0x30644a98525108b 0xa3c541859903d6 0x62c12583010572)) (q (w 0x1986330830090b7 0x1f1c3ca82c51089 0x1e5c69887f6908b 0xec45f88adf108a) (w 0x16642e28adb12a6 0x216c330818102ca 0x1cc486879d051e 0x1eec00982470026))) (q (q (w 0xe1401b83e28cc3 0x2a2a3cec0b5015e 0xf8c29484a50612 0x22641c2854706de) (w 0x6c01382690172 0x16c04b8005004a 0x7dc4ae83cf0f3a 0x62c18082db03f2)) (q (w 0x4c147866100e6 0x1e766258b1a87c7 0xca43da857d0e21 0xb644ae83510f76) (w 0x123c39b457d8f5a 0x6043dd8c4b120a 0xf8c2be830102ca 0xa3c330890d00e6)))))) (q (q (q (q (q (w 0x15cc3da43e38026 0x159c2becc4b181e 0x18f44d485250372 0x7a42c282fb0446) (w 0xa3c1f1824503ea 0x4c039890d0f5a 0x2e5c2eb47118cc2 0x16e417085551032)) (q (w 0x2b440d081cb0b6e 0x1f5440b881b103a 0x834107839f0fce 0x1a1c4ab86c30e3e) (w 0x1eb433786430ea2 0x1c443dd41a18446 0x303c62581a08397 0x156c0d042e18f5a))) (q (q (w 0x303c0e582e1107e 0x161428d8d5106a2 0xa3c12281f503d2 0x4c330890d0f5a) (w 0xc020d0c07307c6 0x254a0e5c2cf0302 0x259461e82e1974a 0xf8e16681db0b32)) (q (w 0x166425482e112c9 0xf8c1668b0b03b6 0x1cc12381cb051e 0x15ca170c1a10026) (w 0x15f4408883f0ab6 0x248c60781b90ace 0x76c0fa824512ca 0xa3c16681cb0446)))) (q (q (q (w 0x24343d681a105c2 0x1ed20e5c01300e6 0xc3c3dd8c4b1252 0x62c0878c0f089a) (w 0x21e418085e302ca 0x256c6c28d510b12 0x259427d8ae7187a 0x1bda1f1c1db0562)) (q (w 0x20a44108823061e 0x24c0178827101a 0x62c08781171a12 0x6e428d80090b16) (w 0x2e942c485870602 0x12a409c8b391aa2 0x2f541f184f5093e 0x72c58581db12ca))) (q (q (w 0x1eb4039828f059a 0x1ce17081a10026 0x45e0e4811f0569 0x1ce009828900e5) (w 0x31820d0c3d316d9 0x1edc14782d90652 0x13e448682db0342 0xbec3dd801300e6)) (q (w 0x32fc34f41a18026 0x212c3df87b10f2a 0x72e4ad87c10f8e 0x68427b82db05b2) (w 0xb8603980130f5a 0x168c34683cb0b89 0x4c170824709ee 0x59463042fb80e6))))) (q (q (q (q (w 0x13e43db8301051e 0x1eec1f1c2470797 0x1cc009890d05f6 0x267c6a042fb85c2) (w 0x1f1224fc7c503ea 0xc0414781651b66 0x15cc147849e8ae7 0x13e43db8013121a)) (q (w 0x15f63dd82e100e6 0x3504650822718a9 0x1f1c3e2858d135e 0x255c3df87b10f82) (w 0xa3c1118643132e 0x1edc0e581810602 0x15f43dd84f709f2 0x24343d682e105f6))) (q (q (w 0x352a0e5c0730026 0x18f4214898b048e 0x89e2ca82db0c82 0x72c113890d07c5) (w 0x1eec0d080730026 0x1eec24f83008343 0x1eda113c4f90f6e 0x89c17f84f90ae6)) (q (w 0x1cc4bf890d051e 0x140a113c7bb0026 0x1f143ae84590792 0xb8612287c1183a) (w 0x1edc3dd88ad11a6 0xb6418082fb851e 0x4c48684f70302 0x89c0d0807309f2)))) (q (q (q (w 0x32fc6a284d287c7 0x243442587b10f8e 0x89c1f1895b0396 0x1eec15c807309ee) (w 0x13e417d83ca8397 0x89c0e587bb09ee 0x4c48680730342 0xb3439789308343)) (q (w 0x4c48681a1044e 0x72e03984f90f6e 0x234c39782e10601 0x684166828f115a) (w 0x2434113807309ee 0x13e43db81cb0026 0xb34680407380e6 0xa2403987ba8343))) (q (q (w 0x245409d40138026 0x2c63040738566 0x20120e5c4f90f6e 0x1df2113c78f02ee) (w 0x61468042e182ee 0xf2e22d89e085f7 0x5ae3be816b0f29 0xf8e3c2846b1035)) (q (w 0x1f1423582db1b59 0x222224fc77d0516 0x2c24f44d38776 0x127e27e81ff0026) (w 0x13f40ff801302d6 0x15f623587f48ae7 0xef43bb846b0eb1 0x1986282850707c6)))))))) (q (q (q (q (q (q (q (w 0x5d418082450eb9 0x1df424f868d82ca 0x7fc009857305ba 0x1d7224fc7b309fa) (w 0x1de22b9c3bd05f6 0x142428283bd05f6 0x72c3da46f7891e 0x1c4444386f68e23)) (q (w 0x1e4c235885c8e23 0xbec44386608e5f 0x1e1c27c872f0966 0x13f40ff80130e22) (w 0x256c4f047118516 0x1e0239bc48f09fa 0x164c31a457d8afa 0xce41dd83590832))) (q (q (w 0x1aec6ea8d890e7a 0x32fc162865b1636 0x1cbc27c83e30afa 0x7fc00987870ef6) (w 0x106624784fd12b6 0x1c4614587110e6e 0x142239bca8f1019 0x1c4450388870ae6)) (q (w 0x1e1c27a8c508ae7 0x3474415475989fa 0x1dee27e895b09ea 0x1e3e3cd84c31039) (w 0x221c3c9c40f0a09 0x4c38887590ae6 0x15ce14584fd03fe 0x15cc346c68d0ef9)))) (q (q (q (w 0x15ce27e81ff0026 0x142428284b3199d 0x1dac27a87688e23 0x1df239bc737077a) (w 0x2e0a3b4c7b708b6 0x312c27b877909d6 0x1cba40cc5090a0a 0x37e2410c6610966)) (q (w 0x2dec27d8135048e 0x13f440c87370862 0x1cde28483b10516 0x141439b82fb081d) (w 0x13f40ff80130eb2 0x1c4239bc28b0ae6 0x1bdc40e47119042 0x1bde2828c4d0966))) (q (q (w 0x377c5ea8a191b69 0x17146b681ef03f6 0x21a412283b115ba 0xf8c6268c9f0a0e) (w 0x123c38886f705f6 0x13f40ff80130e6e 0xa2c0e5828b0ae6 0x2e8c3e241cb910e)) (q (w 0x4c34681ca85f7 0x1e4a0e5c4fd03fe 0x13f40ff80130eb2 0x313420c85048ae7) (w 0xb3416c88870ae6 0x5aa20cc1cb0516 0x7fc009841905b2 0x1ef20e5c1cb09fa))))) (q (q (q (q (w 0xeec434441990c6 0x13f4282850707c6 0x1a360ba877c8ae7 0x1ec3b546f78eba) (w 0x1f2c4094737901e 0x1e1440d8767102e 0x20744ff86348f27 0x1ecc00581ca9027)) (q (w 0x7b40af41cb893e 0x57c21580e2893f 0x26243df481982b2 0x208e1668ce29043) (w 0x35a2414c02313a1 0x1c443bc883918a2 0xe3427246618cc2 0xb6403581608e23))) (q (q (w 0x122e0c2848a8ef3 0x215442b89df10a5 0x211632d89709057 0x211242ac2db16b5) (w 0x18a454d485b8a9a 0x153444a8ac50cb6 0x153444e48ab8776 0xf261e489b2920b)) (q (w 0x72a486c58d0e9d 0xe3c682491785da 0xd2c18049238b52 0xd2401e434b848e) (w 0x20da494c0af016a 0x21743d488591546 0xb6449847a98fea 0x217600d8cf490b3)))) (q (q (q (w 0x37923afc1ff0ebd 0x64151492d8262 0xa9600c82a48547 0xa82153c019054d) (w 0x6439442a18032 0x22d600c88b48e53 0x2992478ccb511e1 0xb944b049358196)) (q (w 0x25b64968e0092c3 0x29824b8c0191715 0xbac6d0497584ce 0x26261758dfc92ff) (w 0x2a324cfc0191445 0x645c649a385c6 0x80610082b4935f 0x1d22502c0191545))) (q (q (w 0x15bc03f47498032 0x243e00c890e80ff 0x3552454c2e51151 0xd1459d4a1f8032) (w 0x235617288d4868b 0x34d2511c1711449 0xbac3e44a2585be 0x28be1de839e8f93)) (q (w 0x28ba51fc3091931 0x29363b187e700f6 0x304a529c6590545 0x1df235ec5b90d7a) (w 0x1cb43de4a5f88c2 0x47c12782ae8e5b 0x21144ef82e6855f 0x298618b882e85cf)))))) (q (q (q (q (q (w 0x1a7a532c3bf1825 0x11843c6469f824a 0x33b46734a83904a 0x9840044a8585a2) (w 0x2a6e0d88cda951f 0xb9e42282e70f21 0x1e9a370c6e10075 0x20d431a86310976)) (q (w 0xca43dd47918c62 0xb9e173882a8f4f 0xc02415c2d911f5 0x20d611c81b1184a) (w 0x23ee1318527185d 0x1b541518a911735 0x12ec34f4a9d8d2a 0x1ec43df87950f72))) (q (q (w 0x2a8e3e3869f8f82 0x1a7e3e3869f0f59 0x2b260058db90f75 0xc323b6c4bb0ed9) (w 0x15345bc4ad1994e 0x2b9e3058b9295bf 0x1df43ca81670eb9 0x297c3e24167848a)) (q (w 0x327c4718cb694bf 0x1ee2471c125096a 0xb6c6804b01997e 0x2c4e0418d149613) (w 0x2cee10e81ed1251 0x82a5a1c2e10f65 0x5dc3c04b519822 0x6ec4e84b5b8fca)))) (q (q (q (w 0xdae0f1836a96bf 0x5625b5c3ff0bd1 0xb5c2534b6d82fe 0x2de66868c2096e7) (w 0x36ea5c1c6a10ead 0xb945384b8b8032 0x2e360cc811c94e3 0x35625cec08319c9)) (q (w 0x27943df4b9f87ea 0x29d41864ba38f6a 0x2e960058a1494eb 0x226a5d6c59917dd) (w 0x1fe244dc65b0d42 0x33c6354bb5987e 0xe961d2836e9787 0x2f263df8cb70f69))) (q (q (w 0x2de25edc7b9183a 0x1392098cc210262 0x33540044b7993b2 0x2d401b8b9897bf) (w 0x19c0418967099e 0xfc2267c243173a 0x93c52143f187ee 0x259e0e9822087ef)) (q (w 0x2daa521c1df056d 0x38c0b04b998c0a 0x2f8e20385ee973b 0x8743d64bed84ca) (w 0x307e49d87b09833 0x1d7259bcb370f65 0x363c3db4c25846a 0x30fe61e85889877))))) (q (q (q (q (w 0x276452789bd162d 0x318616489b09883 0x1f543b08d250fbd 0x31c62af833e98d7) (w 0x2ff2648c58d0fe1 0x10a42f54c99833e 0x77c5e04ca1883e 0x330e32a82f09783)) (q (w 0x32da072c0e50239 0x2e8c3dc46bf8d7e 0x1df2668c3ed199f 0x1bdc3dd4cd382e6) (w 0x335e15f8d788def 0x6459a4ce38f66 0x339636a8cb6966b 0x33be1ac8cbf12e1))) (q (q (w 0x15ec65b829d1361 0x196c4cb86dd0e7a 0x163400c8cf1115a 0x1d1e5618746853b) (w 0xafc3e083bb1362 0x1c1a561c7bf0f66 0x13b2383c0191b7e 0x2bc4292839313b2)) (q (w 0x33be0e68cee99eb 0x3406183830909c9 0x1a063b581cd0d01 0x13c4682ccc919c5) (w 0x34561118afe9a13 0x1cca68ec0270011 0x163c55f4733895a 0x234c0938577060a)))) (q (q (q (w 0x22b43838ccf0e0a 0x29fc28d87c51422 0xe34272841313b2 0x642e584ad0e66) (w 0x90c3df83590f76 0x2d0c00984f10862 0x338c3da8d090f76 0x4a399c2bf09e2)) (q (w 0xe4c2e28d338486 0x149c4ec84e5071a 0x34243dd87331686 0x1ee43d984f119c6) (w 0x14941c98b788e67 0x21c6654b7995e2 0x10a42f482650012 0x15d458984e5083e))) (q (q (w 0x16642e245758486 0xc6c0df897c9997 0x146c29982f10a6a 0xe342818a5b0c26) (w 0x18d42c589b70762 0x1be409481270bf6 0x3624355890311a6 0x284445687510e0e)) (q (w 0x6425687c50cde 0x86a4bec7bd057e 0x75c0cf85871aca 0x146c2e28535071a) (w 0x1894202858b0a96 0x240c37c85f10c6a 0x15d450887511b12 0x2de43de87bb095a))))))) (q (q (q (q (q (q (w 0x2d0c4be8d330026 0x2de468080190f76 0x1ed466482bf0e66 0x86e3d984f119c6) (w 0x1ee22bac38d12b1 0xc142c9421b8436 0x240c46985f90c6a 0x1f1450888ad1b12)) (q (w 0x6415f87bb0f6a 0x2f6c0938abe8e67 0x1b5c20a84670766 0x28446678a151636) (w 0x172c25687b50032 0x2ba220ac7c50f76 0x216427444678a36 0x1c4220ac41502ca))) (q (q (w 0x15d2388ca9314fe 0x149c4ec84e5048e 0x13c421884150e22 0xe4c4db44158436) (w 0x122c51f4959871a 0x91c2ba84e51996 0x13c420a821b09d2 0x140658a128437)) (q (w 0x17241478bcc882b 0xe4c1c6824b030a 0x86c3dc45c9872a 0xa2c20a82688437) (w 0x25f620f84290bd2 0x204a10dc21b0f8d 0xa72409c7f9057e 0x1f043df829d86b2)))) (q (q (q (w 0x28444818813147f 0xb1409287069027 0x342614e87c095d3 0x12b451fca3f0f69) (w 0x2aba69ac21b1a67 0xeec562890d0c26 0x34d669a87b88c27 0x1c1a6a0c21b0f81)) (q (w 0x2ba43cc82bf197e 0xccc3854d43895a 0x17e43d98afd1762 0x12b431a86330bf6) (w 0x2844481866f0d56 0xafc3d945f98032 0x35046a185f91a8b 0xc145cb45f98f8a))) (q (q (w 0x1eca6a0c7b50f76 0x18cc3e08d4115fa 0x240c33786ab0c6a 0x6445688d31422) (w 0x1c2c3158acc9a83 0x2b141828a0b08c6 0x201440087ff0a9a 0x350415f82c30ff2)) (q (w 0x196c469870d0e56 0x2de43e28019115a 0x34d410d84ad0bf2 0x17e620382688587) (w 0x1c2e0b281851591 0x1c2c564cd510601 0x1c1c24b82b906a2 0x284436b84e9095a))))) (q (q (q (q (w 0xc6c32747078032 0x2c3428d86b51472 0xc142a68c4108c6 0x1eec3de87b51156) (w 0x234c2568129024e 0x1be432d870d115a 0x1f0438380190ea2 0x13c45bc8d010586)) (q (w 0xb0e3e2821b1a6a 0x20bc356831306c1 0x162c2fd8af1033a 0x18d431983030772) (w 0x240c3628afd160a 0x19bc50888ad0d56 0x203c2b78019095a 0x67641b8833057e))) (q (q (w 0x204a161c2c30f71 0xc0e10d8019095a 0x2d6467a8bb116f1 0x18ca181c2c30606) (w 0x34044e285f11a8a 0xc0c508890309e2 0xb0c10d8019095a 0x2ac41878b3e8607)) (q (w 0x1c0c4ab8c570aee 0xeec39e8745124a 0xc4e1ac89b10b1a 0x2f321b0c0cb0e71) (w 0x1792356c38d072a 0x34ca383c6250a76 0x1c2e10d84f116f2 0xa2c2f285f90bcd)))) (q (q (q (w 0x312c3728d188bf3 0x204440b89ff0ece 0x1ce600c8cce8dcb 0x128c4bf89170f5d) (w 0x2c6a3a2c7bd0f76 0x2b22409c4ad02ca 0x1eec1dd881305b2 0xe1c51f87b50f82)) (q (w 0x13a4680897d061a 0x64256870b09e2 0xb0c181821b0532 0x1eea10dc7c70f72) (w 0x1ccc3d942c39586 0x1f02181c56f0b56 0xc0c3dd87bd1156 0x1efa181c7c50032))) (q (q (w 0x1aac59a470b9582 0x113c28287338dde 0x1eec5a187b3095a 0x25f62c6899c9027) (w 0x1ed451fcac50f81 0x25541218d049583 0x113c25687b50586 0x3404246801310c2)) (q (w 0xb0e10d84250a16 0x1ff2561c1811055 0x2de44ac8303033a 0x4c56187b50586) (w 0x13a422784ad091a 0x142c27283771a02 0x17920cec21b084a 0x2a4c2e085270c3a)))))) (q (q (q (q (q (w 0xc0e1ac89ec8587 0x1eea564c7c10f7e 0xb0c3da8019147e 0x218421284e50726) (w 0x674256844f0882 0x204a161c21b0a16 0x86c285819d08f2 0x1a1446982029027)) (q (w 0x9043d68c0f041a 0x17244aa86f70446 0x80e2278019095a 0x204c1018ac10f75) (w 0x11e416185870392 0x21844da8393033a 0x142c2748d0109ca 0x10942278019095a))) (q (q (w 0x17b20cec7c70436 0x284436b87b9197e 0x1e12101c7b50032 0x34ec3cd421b9452) (w 0x1eea161c811101e 0x1b5c5e445ed9842 0x32fc00c86859422 0x90c10f479b895a)) (q (w 0x231c679863c9027 0x2a6c14385df1a06 0x13c400980fb0362 0x2b1c2d189a4936b) (w 0x2c6c1d883bb0f82 0x1ed43cd819d0032 0x269625684f10f76 0x1d7251fc2431ab9)))) (q (q (q (w 0x2b1c31b8adb0492 0x1ce43e083ed0bca 0x149c58d83bb077a 0x12b43da87bb134a) (w 0x1e6c278819d0032 0x20c11d80ae934b 0x3d407c800900ce 0xc8439c83ed089a)) (q (w 0xdc00985ed02ca 0x13c466487bb1686 0x2c361218ada959b 0x2cfe06c80f50239) (w 0x30e4191823b1951 0x2cfc5f980fb089a 0x149c39c83ed0bde 0x2b1c0098037159a))) (q (q (w 0x67425687bb1686 0x17b466481650532 0x1ce63dc84f1134a 0x139a4d2c59515b5) (w 0x2bc4292839315c2 0x2d661838b62959b 0x1bba210c4210f69 0x141c15c824f14a6)) (q (w 0x139c1d88c8f1732 0x12b42ca8959136e 0x2c6a529c4fd16b2 0x32fc5298b638842) (w 0x13f45668019095a 0x31063dc8a53833a 0x1ebc1e68af30899 0x219c4d1846b0572))))) (q (q (q (q (w 0x643d987c513c2 0x16544d28ad90446 0xc34256801916c6 0x31d462084e309c2) (w 0x2e6a1e6c19d0e72 0x2a1e00c87a1150e 0x2c32579c22b05e1 0x67c0174b0d8b2a)) (q (w 0x14d457c8323010e 0x161c28d81e30012 0xfaa0f1c03714b6 0x2bc429289b50c6e) (w 0x78c589836e8a6b 0x282c2dc858b0446 0x1d442a6870d0df2 0x1f143e084210cb6))) (q (q (w 0x2cfc58685350f7a 0x31d45a18013006e 0x17b427184e1061a 0x59427887b51992) (w 0xa6400c8739079a 0x156c55b41e3833a 0x25da1e6c7ff107e 0x1e8465f82bd153a)) (q (w 0x17b400c882d0ffe 0x11241b088ca8a6b 0x231c10c801286c3 0x107c5fa829103e2) (w 0xfac29e853b089a 0x1c1c226473989e2 0xb0c38587fc8e0f 0x1b8c35586d505e6)))) (q (q (q (w 0x1ab462585070dde 0x139c5fa82b903e2 0x65c38383ed083e 0x157c29a8739051a) (w 0x18043128019095a 0x13c42f6829906c2 0x2fd40f885748587 0x149c4e28ae109ce)) (q (w 0x13c43008b590586 0x22a432a8a688587 0x1eec0e587c11686 0x2e4c10c858b0f5a) (w 0xa3416f88c70c7a 0x149c2f383eb04fe 0xb0c56385650ac6 0x1804312854b0532))) (q (q (w 0xb0e278819d03c6 0x25741c389bd1bed 0x2b344e2859518c6 0x14d6278860116b2) (w 0x14d22b2cb430f75 0x78c1b082c31bf6 0x1ef20f1c19d0532 0x25042e142c39472)) (q (w 0x19560b288fc8a6b 0x1ab63dd816b14a5 0x13c43dd865514a5 0x1ee42568203033a) (w 0x4c35687b88cab 0x78c25682030caa 0x904512420389e2 0x6740f182030cab))))))))) (q (q (q (q (q (q (q (q (w 0x1c2e31b85e88d5b 0x11342a38029036d 0x11322b0c5610642 0x17bc31b80cb15b2) (w 0x158429385e517e6 0xfb45d14561958e 0x6425686ad0ac2 0x1ee414c8203033a)) (q (w 0x59467d86f68ac3 0x23f2356c5730c6f 0x196c37186ad0302 0x60616e80190f76) (w 0x60439cc0130529 0x80c27884ad0ac2 0x26920c0c19d03c6 0x221c3564561848e))) (q (q (w 0x2b0c00c84ad0f76 0xb74563856109e2 0x6042788739033a 0x1eea0c0c1e30406) (w 0x1ab63d68561922e 0x1eea465ccbf0545 0x15824bbc7ad0396 0x60432a87ad09e2)) (q (w 0x15860ce81e30406 0x1eea32ac18519f5 0x18dc32a89a58f3a 0xb741448019095a) (w 0x80c1768977033a 0x13c42b081e30302 0x107c1b0844c8303 0xe4c2b1853b061a)))) (q (q (q (w 0xb6c42a8c630a4e 0x60430086250bf2 0x6060ce829903c6 0x1fe20f1c47111cd) (w 0x2b344ac41a5834a 0x29443c2420396b2 0x20121b0c7f90faa 0x28245104471915e)) (q (w 0x49415e83ed112a 0x1e8441f8a871076 0x14ee00c88410ffe 0x89c562821b0ff1) (w 0x86e22789e110f2 0x2b341018c410a75 0x113c0ce84ad0f36 0x142c2f6842509ce))) (q (q (w 0x1eca29dc7b90302 0x644aa822305ee 0x1aac00c821b10c2 0x113c5a185050dde) (w 0x14ec27188790f76 0x12b40ce81810a16 0x6040f187ba8437 0x32fc5e441e3833a)) (q (w 0x59456a86f68a77 0x113c00c84ad13c2 0x78c0c084fd05ba 0x21e410d819d0f36) (w 0x6043cd819d09c6 0x86c00c8ac08437 0x78c0c0844f095a 0x139c1018ac08437))))) (q (q (q (q (w 0x113c0ce8019095a 0x78c27e8181084a 0x232456042038436 0x78c10d820309c6) (w 0x113c0ce8019095a 0x89a0f1c7b90302 0x141428181a50776 0x232c5488494834b)) (q (w 0x1b543778659197e 0x299c0d242038dc6 0x11042f282030a4e 0xe4c1c68479089e) (w 0x2fd415c828309ce 0x78c2398601084a 0xb6c256819d0302 0x674300842517ea))) (q (q (w 0x1ee40c081e308e6 0x78c23a819d158e 0xe1c4ae41a58302 0x18042128bf509ce) (w 0x78c239819d034a 0x78c23a8ac70302 0xc0a0c0c19d0302 0x5a43ca419d8a36)) (q (w 0x2f4a0b4c7b30efa 0x24344f287050be2 0x13a20d2c3591422 0x6043d841e389e2) (w 0x86e17282f48407 0x6761f6819d0bc9 0x1efc3e081a50f69 0x136426e8ad0844f)))) (q (q (q (w 0x1094549848c8507 0x55c39042dd9a02 0xbd63d88157829a 0xd82239caf51711) (w 0x1eea1b0c81107c6 0x1e402243e39636 0xe7c2498cb70086 0x141c37189250daa)) (q (w 0x1efc3ae8359077a 0x12b43dd87b5008b 0x6040f182830286 0x2f6c2318d0e88eb) (w 0x118e36b87c5199e 0x11ca274c1b3176d 0x13a42b0c8e105a6 0x80c23a85f98486))) (q (q (w 0x17e4664447583c6 0x78c141820308ea 0x22ec4bc44758f72 0x27842318a108bf3) (w 0xf8e1f183b3076e 0x27941d183ed1495 0xf8c3da446386b2 0x24fc3dd85cb0862)) (q (w 0x12b40f184750506 0x6d407f89d08f37 0x2d3402e8d0c81ff 0xe3416e47a199ce) (w 0x1c44212847909ca 0x78c141879b05bb 0x1e6e14187ba8e23 0xa0c3cd80131685)))))) (q (q (q (q (q (w 0x11d60f184750e22 0x13c4680895909c9 0x1c4623a852713b2 0x13c4272823d0ae9) (w 0x1e6e23a852713b2 0x1e3413884650b25 0x2794481833910a2 0x9c650889e11636)) (q (w 0x1fe43ea83630f09 0x66c40c43399022 0x17bc08f84150492 0x113c1f682b9196e) (w 0x278413888670dae 0x149c2d585cb1422 0xce43dd87bf0446 0x4c2e287b30446))) (q (q (w 0xddc6808611095a 0x13941ca8393071a 0x27640f1871109e2 0x1e6c49f84750a4e) (w 0x9c46c18cc884e3 0x149c4ec871109e2 0x187c4fb427188ea 0x13941c682711406)) (q (w 0x2764388820309e2 0x9c63dc84750a4e 0xbd60c082f51055 0x2afc28d858f0aed) (w 0x15d4272841313b2 0xc1452680c10496 0x1c1437186c3196e 0x284432d86430dae)))) (q (q (q (w 0x1fb448b87d113ce 0x172c25684310506 0x78c13882f50f5a 0x1fdc3f387f106b2) (w 0xf444f240c18302 0x149c4ec8a4f07da 0x1f9c3f887f50182 0x3061388181095a)) (q (w 0x21640a68b4d0529 0xc1616782830026 0x23cc24a81170419 0x303c50886430dae) (w 0x88c12583d10f5a 0x13941c683930b8a 0x276452783ed09e2 0x30416783050a4e))) (q (q (w 0x78c13882f5095a 0x45e14182dc8183 0x1bdc106c0450f75 0x50c25687b50507) (w 0x13c427285c9051e 0x60408b852713b2 0x30613881e30182 0xc1412081570601)) (q (w 0x15d427242dd859e 0x25fa17ac24109e2 0x1714111824b0e6e 0x13c4272838d0726) (w 0xbd43e688fb0fae 0xb74293882f13b2 0x9c40c080c10fd6 0x1a3469442dd83c6))))) (q (q (q (q (w 0x245c2e48c5f0ed6 0xbd441684e50f9a 0x45c29389d909e2 0x30440782dd051e) (w 0x3060f184ad04e2 0xc0c317871718a9 0x1b544ab89970e7a 0x16341ac84930db6)) (q (w 0x1cf45e88ab0822f 0x1c2438188d30e1a 0xc0a138c3bb0b1a 0x13c43f6827108ce) (w 0x1fcc3fa811707da 0x1f9c3f887f70fca 0x25208bc52d095a 0xbd60d982dd8ada))) (q (q (w 0xc1657a8d0d08e5 0x45e08b82d305ea 0x45c4ec8acf149d 0x20f40d2883e822f) (w 0x2d0c1f142f59086 0x4c2e587b505ea 0x274217ac431127e 0x12b417a43398892)) (q (w 0x3042788d01022e 0x26ca08bc18103c6 0x234c3868c9f05de 0xbd61dd87090e06) (w 0x26cc0248ce50e19 0x1bd433f8b6503a2 0xbd44f6857b0a42 0xc4c2c683bb058e)))) (q (q (q (w 0x1f943f987ed06b2 0x14b43f387f10fee 0xd7c33d42f583fe 0xbdc4f685790462) (w 0x1b8c355870304be 0xb8c0bb85050dde 0x27fc40b87d50f0a 0x204440e87f9102a)) (q (w 0x1134011896685c7 0xc4e2b0832b0366 0x178c16981d30561 0x1141e643138626) (w 0x7f411d82231992 0x6cc04a854b03a6 0xb8c4888143060a 0xe5416981d319ce))) (q (q (w 0x113c23c8b230726 0xbd40ff851b0626 0x25625685cb09e2 0xb8e19581b30a91) (w 0x12b417a80950ac2 0x13c406081810b96 0x1baa04ac1e3022e 0x2b243e341179042)) (q (w 0x2c4664820c85eb 0x8360a184ad029a 0x2d6a189c0ff0521 0x1eb42c686eb0026) (w 0x1fdc3f287f30fda 0x17e21afc7e70fe2 0xc4c1af437791c2 0x4c4968377095a))))))) (q (q (q (q (q (q (w 0x25425684f106be 0x1ee406081e30302 0x1eb43e881a4812b 0x1f9c3f887f70fe6) (w 0x23846eb85f8834b 0x1040e84313859e 0x1bd4203867f0012 0x14844ec8a4f05c6)) (q (w 0x9c44f6857b0a36 0x1fd43f683590b1a 0x1f9c3f887f70fe6 0x7fc29685cb095a) (w 0x6cc2b685468083 0x10416783050656 0x245c0d2404189e2 0xc4c0d2c7ed0f5a))) (q (q (w 0x3042788d010082 0x78c04a84ad0302 0x74407f873883a3 0x13c46808041034a) (w 0x3040f18181095a 0xb741714041812a 0x69616783050366 0x1f3448b8c5f0c25)) (q (w 0x13c4680882d034a 0x1fac4188833106e 0x12b4020880f1072 0x25406081e30302) (w 0x8b42278b608083 0x27fc40b87670dca 0xa0a0d2c811103a 0x7460a184ad030a)))) (q (q (q (w 0xc0412286f70089 0x12b43da87bb03a2 0x11614782cf0286 0x1043dc84f10f62) (w 0x1060f18181012a 0x12b404ac00b199d 0x276452781d187da 0x89a116c0410a4e)) (q (w 0x12b406087c71222 0x1e840aa891a844f 0x6920aac26318b6 0x25e4058820d1992) (w 0x2d7c4e8801f004a 0x5543d68d130892 0x89c1318bed13ba 0x30411687b1095a))) (q (q (w 0xe541c6818103c6 0x149c4ec84f109ca 0x53418040418082 0x13c402280408183) (w 0x8b40f181810f62 0xae461440418f72 0x268c022c2f30446 0xe4c1c3891c82ab)) (q (w 0x28e452e8278834b 0x320a106c83b0fb2 0x1ef4664854d111e 0x8343da83bb193e) (w 0x196c38688ad11a6 0x24443a886f90ca6 0x30a2106c7c10f8a 0x2eb41068239059e))))) (q (q (q (q (w 0x17a428d824f04ce 0x10a44ec842519fe 0x2de40d284e5083e 0x78c25681e109e2) (w 0x202106c2030082 0x28a2040c7510ca6 0x2043ec877f1756 0x20044d387d28103)) (q (w 0x2063a886530102 0x836278820d0e71 0x89e20f842919fd 0x1394116c3871b09) (w 0x8340208271844e 0x2352106c20309e2 0x2ddc6f1417782ee 0x10a42f4826702ae))) (q (q (w 0x694272841f0856 0x4c148415783c2 0x1ec40f18157059f 0x55e0c0804109e2) (w 0x34042728b2317c1 0x1eec17088d485bb 0x1eb43da87b30f82 0x55c16e81a50026)) (q (w 0x8340c084ad0f62 0x55e278804116f2 0xc4e585814d10b1 0x80c189822d05b9) (w 0x2de410681e302ae 0x80a0abc04109e2 0x55c02084f104e2 0x15d411189a28083)))) (q (q (q (w 0x54021867c82af 0x118c43e8cb7040a 0x1b5c07380bd14de 0x289c34986c3132e) (w 0x19bc3218a111346 0x146c12787bf13ca 0x139c4ec8b99084a 0x6043d984ad02ae)) (q (w 0x1ed427880410bda 0xef4124876a802b 0xbdc35488d30a0e 0x2f625685750446) (w 0xcac1248bbf1175 0x3144226876b0026 0x14140cf80e7077a 0x234c53782790a0e))) (q (q (w 0x20b435086a9027e 0xae45ab4157849e 0x2e64212815705e6 0x2f4273841f0852) (w 0x1ed400a87fd105a 0x80c02084ad0bda 0x72443e401589e2 0x1aac4cb851b02aa)) (q (w 0xfb433786430bca 0x2d8c3dd40bd93ca 0x12b400a81558bda 0x29d200ac7af09e2) (w 0x2b84273838d16b2 0x13c402080150a4e 0x244425684f102aa 0x1042788acc802b)))))) (q (q (q (q (q (w 0x1e540b6875c82ab 0x1a940d389ce82af 0x2354454883b10ca 0x26dc16a8c8e82db) (w 0x78e0208b590b2a 0x1132022c04505ed 0x67c07388a30ea6 0x1a8409f8a6f04f2)) (q (w 0x109412781e1008a 0x694273841f1732 0x2102102cb590082 0x1eb43e0816d11aa) (w 0x78c3d784ad040a 0x540aa82030f6a 0x1ecc27885ed09e2 0x262441f40159222))) (q (q (w 0x5b6443857282ab 0xb8c0e98c9d00f9 0x1f616b83050366 0x8a46ae82830ed5) (w 0x1f020f1ca8d0446 0x5560f1815511aa 0x2b4c371870300fd 0xd6423587df0a0a)) (q (w 0x1f643ee877f11aa 0xd840aa87d70fc2 0x50c03e87ad0026 0x3344226407d85ae) (w 0x196c2f8889682ab 0x210441f8865017a 0x55205ec82d107a 0xc8c0b6847701f2)))) (q (q (q (w 0x1ed41828c45017a 0xb5c563818100fa 0x80c00a804109be 0x3e43bf40bd895a) (w 0xfb4227846b089a 0x1f643ee89e513c2 0x1ed405e87d70fc2 0xb5c56383050646)) (q (w 0x104101801509be 0xfdc04040bd895a 0x149c3df87b913ca 0x2f43d6801306c2) (w 0x137c0c084ad00fa 0x10400a8203158e 0x2060438d8c80fb 0x1eea05ec2d7060a))) (q (q (w 0x332405e801305c2 0x5410184df00fa 0x54101896d0082 0x5648887b30082) (w 0x2f1a03ec7931021 0x178405ec2d1145a 0x32cc3df4155880e 0xa54627801282db)) (q (w 0x104101801505a2 0x7d4614401589e2 0x4c16a81d318c6 0x5410184f10522) (w 0x377c08041818082 0x2fd44e2841f0e0e 0x2bbc5ea84f116b2 0xe4c591828f03de))))) (q (q (q (q (w 0x60465a82d117d6 0x10400a86010406 0xa4461480128303 0x180416b8b9303de) (w 0x30457741e389be 0x2d540f181ef1726 0x138c27084df05ae 0x80c00a86010302)) (q (w 0x25a467340158082 0x2fb45018639169a 0x60600982968183 0x78e2788575047a) (w 0xa5a102c2631b39 0x149c060420d936a 0x13c427381e3041a 0x5410182270082))) (q (q (w 0x1e8462d81808183 0x98c06084df05ae 0x30600a80410406 0x520f1c39b0b71) (w 0x30410180410256 0x1504246844c8183 0x2fb45a082890a4e 0x2d6405e815501fa)) (q (w 0xb44113826317ea 0x2f46898a84817b 0x98c02080c109e2 0x80c41180150406) (w 0x2205ec0150182 0x33fc20380ff040a 0x4ac29340c18c02 0x2f41018c050182)))) (q (q (q (w 0x206a00ac041002a 0x263439440419356 0x8c17e40bd8eda 0x3f61bf86748183) (w 0x55603a807b1831 0x2c82101cc3b0f5d 0x12ec35f4205848e 0x1ec43ca8c57197e)) (q (w 0x1efc3da872d0f72 0x8b63db820d8f8e 0x10bc2f580c501c1 0xa0e0c4885884e3) (w 0x1ee43df8cef0f61 0x1f243d742d78f6a 0x2efc048821e85bb 0x1d460942e1837a))) (q (q (w 0x16ec52d42fd8762 0x34e410e431387aa 0x14a418943238432 0xd6467c88248627) (w 0x207c2b887d686bf 0x1cb41d14361905e 0xdfe0f08c3e86ef 0x1ad21cac1d303f9)) (q (w 0x23721cdc46508d2 0x14aa1f1c359039a 0x13a410c884903ae 0x1bc0cb43f78476) (w 0x12c428344638166 0x1bc1ca43b38766 0x13e420a439585a6 0x11960fd8160882b)))))))) (q (q (q (q (q (q (w 0x2f5a09ac13519c1 0x118c05b44678b46 0x11a62cc8caa88c7 0x2e2239c4590e95) (w 0x2c1223ac11d10c2 0x19bc32d86ab0e7a 0x2c5a23bc019057e 0x1c66a448d86a2)) (q (w 0x138e1728d9289c3 0x1462272c3bb124d 0x86a273c18d13e2 0xe141d2421b8592) (w 0x35440f883fa874b 0x8042c343fb8b3a 0x158604889988403 0x33aa2bac0831b19))) (q (q (w 0x9fc17c457b84c2 0x15222c9c0fd0b1f 0x72c3ff45958362 0x16ae2f984c88397) (w 0x13ea2ddc85f1009 0x23846f34137826e 0x17ae0da8a3c8b93 0x1b3c13e83df087d)) (q (w 0xc4c2e243df8ca6 0x13cc2778cab0b86 0x7c40fb80b88627 0x18be1c3836e8bf3) (w 0x18e611e874d1779 0x19ee41383f51065 0xf1233ec2bd12e1 0x964347467f86a2)))) (q (q (q (w 0x1a3e1fa84948d1b 0x2cf2352c3f5087d 0x5cc53846a987ea 0x160c1c28a5a8d7f) (w 0x1b9611e8c2a8db7 0x150a375ca8d0f65 0x146237aca41067a 0x2e401b811b1762)) (q (w 0x17c317470780de 0x1c266a88b391b62 0x2f12388c4bb15d1 0x12ec32f47178392) (w 0x1cde0eb8d8a8e53 0x15123a5c239043d 0x10fa3a6c19f0a36 0x2c50847538da2))) (q (q (w 0x137c0c488ea8edb 0x1c744c98cce8eff 0x1edc3e18a1107ea 0xd7c1cf47858016) (w 0xb543c28c8486bf 0x1e4e27984f109de 0x2baa1ecc1d707b1 0xcc05b479b8b7e)) (q (w 0x271c32147cd810e 0x1f5e25985048fa3 0x1efa3eec0d902b5 0x1eec3e087b911c6) (w 0x1f863ca87b50f62 0x1fb60e982cd19b9 0x285a3f8cd7f0dc9 0x289a408c58d0cb6))))) (q (q (q (q (w 0x34c135481b8406 0x7d4631896484d7 0x784022482383d2 0x20b60d98d86904b) (w 0x20ee08f8ab904f9 0x15621e4c2350791 0x1be43a84559838a 0x1f461ac87d0907b)) (q (w 0xacc2f78bc30099 0x1284068840a809b 0x1cc4337441f883e 0x1cc60c782028943) (w 0x12623e9cc6b0fa5 0x1efc3e183f506b2 0x1ad2420c7b50f72 0x1bb2428c45108ae))) (q (q (w 0x1cac4fa46ed91b2 0xed435a48658d42 0x14541a743b58772 0x22221dcc51711ce) (w 0xafc39f45158032 0x219e2f9874e8e7f 0x192a447c5251789 0x118444242cb8596)) (q (w 0x225600586468c97 0x23e2457c00b0dd5 0x9e43ec48c9833e 0x23562d189528fb3) (w 0x82a46ec259133d 0xb3467e48e38456 0x17f247cc23903a6 0xafc39f86310836)))) (q (q (q (w 0x32922fec65b0e7a 0x4ec15a48fb82fe 0x2ee05d864e9223 0xe9248bc0cf1b49) (w 0x242c40e43a580b6 0x8f410c48439086 0x246e1ac8d609217 0x1f0c3b6871d040d)) (q (w 0x1e4e59c8792840f 0x1aa63e186a90f71 0x255c3e08c150eb9 0x7ec2c3491d8c86) (w 0x255611589b2924f 0x300a4acc1ed0165 0x1f0226dc4db05aa 0x77c4854969913a))) (q (q (w 0x25c617287b292db 0x7941004977915a 0x8060ec81fc83cb 0x262642b822b1015) (w 0x1eea1b3c3670b0d 0x156c41f498d983a 0x263408b455b9896 0x1ed43dd87b30f8e)) (q (w 0x2bc66441178f82 0x1d7c546483f82ca 0x267e1118a8c9327 0xc034c0691251) (w 0x17b40058992934f 0x214034499389e6 0x65c0e5899f1326 0x2c49687ad0bda)))))) (q (q (q (q (q (w 0x13cc00180130516 0x23413f822080d3 0x2ef2034c06903be 0x1d6a042c1df011a) (w 0x269c17987c70592 0x196c53882230d42 0x17b40cb8993951a 0x1eb40e58013125a)) (q (w 0xad24d5c4f30016 0x15c1d48d6d17ae 0x21414589ab03b2 0x2a7c0e5406980d2) (w 0x35b40b485c507c2 0x1eb4146892d0492 0x1a4049828b0016 0x16402b82b50572))) (q (q (w 0x2c54681ca80b3 0x64c4c987b2810b 0x5a400589ab8492 0x151c2cc82069367) (w 0x10bc2f8861f0b86 0x13bc286832d0822 0xf544e689b909e2 0xaac10042078006)) (q (w 0x2fc42d2806d00c6 0x81c0cb89a707ca 0x16412783451366 0x1eb449680e103b2) (w 0x984034827f0516 0x212034c263051a 0x1fea036c1cb1632 0x264c40387fd1ae6)))) (q (q (q (w 0x1b428c84f1095a 0x47c09c80b30326 0x28643118d6d03f6 0x2c00185c70b8a) (w 0x26ac146828b02d2 0x164496816900d2 0xa34145800b0f5a 0x9fc4b6405984c6)) (q (w 0x13c40e5405980b2 0x365c3d940698ff6 0x5a4036c65b0d42 0xa2c3d6800b125a) (w 0x16602c8593051a 0x1ab2042c1e10b09 0x13e400a40e191f2 0x30ca0e5c4f50327))) (q (q (w 0x72c3c386370be2 0x190425689a90512 0x126c54442018c7a 0x802103c9d90bca) (w 0x21a428a420185b6 0x21b444442ab8fe6 0x1d8c3e5878087cb 0xaac1f280190fde)) (q (w 0x5942d1808d1896 0x23f411c81ef043a 0x1d8c46984ea8a2b 0x186400c87350fe6) (w 0x2b1c31f85f1110a 0xeb42448787069e 0x145404884f90752 0x159c0b28039032a))))) (q (q (q (w 0x8e40f7821d0b46 0x2b7c3f343ad91fa 0x13ae3f787f30afa 0x13ac00c842107c9) (w 0x6bc10e83ad0116 0x340c0f7828902ca 0x23f411c8c9d0b46 0x384100858b05b6)) (q (w 0xa240b542018f8a 0x1eb41d6c1651056 0x13ae07087b087cb 0x278423582890ef9) (w 0x80460d80190f8a 0xf963d683e509d6 0x644f082890eb1 0x13ae07087b1075a))) (q (w 0x183c255830b06e1 0x99414385e90192 0x171462543718812 0x21bc37385090762) (w 0x9c49b854b0c36 0x515810e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,63),(8,123624987840968476690931730),(9,15033811097),(10,1094496220117393614),(11,846849518089030855946956030024),(12,516155),(32,9298276038911934242894),(34,96720965439677298989580320),(35,1824007880823758854),(38,601707171555927807610074914994),(44,9298280512273448853643),(50,103367622207080622914215958),(52,864791739540963375),(54,76171181937653913114501152),(57,8043627195683594010770),(62,614090803521236687583272108110),(63,109417121750045719400374346),(64,102816082436231),(66,1062978719843836079),(73,113261375783055),(74,1053962173397303378),(76,102816619585650),(93,224859992965126),(94,37783396492986988307562525),(95,9298212975316300472413),(96,824254950485975175),(112,123158255853751),(114,534854175943384603354314457224),(126,102816082608267),(127,8966158069546815512711),(139,5111761502069503500065468852854816),(149,1139544312159625399),(152,7084391982655930638369),(154,120409073991837),(155,8265105228604384698515),(158,119859250954395),(159,3383607),(168,14832328853),(170,792726998207307791),(171,85771571175457),(179,869292045331791905),(180,105563586494497),(181,85772108308513),(182,128657490829387),(183,1085497266461343889),(187,34155733486838174628306969),(188,9335043396577268531262),(192,136354475802798),(201,133605495619799),(206,7342836464707931695615793362001999),(208,106115422748817),(210,1058467422225785007),(213,106113677393936),(214,10847144907794660253719),(224,869283246352506959),(229,16309264599),(231,35738289143856),(232,1053963823471026382),(241,111225344837124339421208624),(242,71335294322376649089450123),(256,76473708684598286923194465),(257,117659959230487),(258,1121528812595183809),(259,1099011914909589718),(260,127556637737062),(262,5111746645579884840904463313723472),(267,6494042137350181625991),(269,96718677764131256539545629),(275,1094496219781619895),(278,5111746645579884876944257462796368),(283,4132304886632685043728),(296,11585118260682304167978),(303,11806479192865823432736),(309,133055068422323),(310,134704335896755),(311,921139219441970303187357958226),(312,4949509650462526626770342456295576),(321,132506252222621),(334,37783101309053563839307835),(335,7505387856700126030729720984199195),(336,1414163272303001642),(337,1414163272303001626),(338,1414163272302936090),(339,1414162721943142426),(341,5030631860631180019494246156992544),(343,846779545691775003),(353,13208904651218371756102),(357,1747465378990456861),(359,123158188703918),(363,579421832443623279609919275055),(366,450641307349827296994112430094),(368,69520835506151446830776454),(369,1040455773166362759),(371,623996742129952887595940380734),(372,11745452138),(378,109417084915129649931706447),(380,102816284008587),(381,74958012939024632014700569),(382,12323366372182095224911),(385,109412398870107956041179215),(386,8965964399368870273158),(393,75264561580639609889235120),(398,14020088512500852293692),(399,770207349662416943),(401,1035927981665935530),(402,16309379303),(403,138554908680404),(404,85771571437601),(411,4427691511731091570728),(412,8966086009753754329254),(415,8560329705974532849870),(418,1135044011537080521),(421,132506721984672),(425,27506161805062804009533446),(431,827014676889547573699134742542),(432,7261672156419722481872720093634607),(433,436884901674221593),(435,1062978718434410635),(436,4243233078742872473638),(437,1058470171944280203),(440,343045836853380259687883773848954986455178),(443,100953792367884799778045966),(446,134700376170642),(447,71032730812568866141888668),(452,129207784546474),(458,8707705472689995227281),(461,1837521980254421017),(466,119860794843279),(467,824254950284607626),(470,869295345141293089),(473,12986944727088460570656),(474,1837530776011939919),(476,76473118393306922014220424),(480,1139547060938694839),(481,111829881506892948957519927),(482,12765664862997775466522),(483,707145415577936006),(484,111225787599529899735916561),(485,3579082729298287919129),(486,39881383643388024099338071821840154656),(487,129758144512189),(488,16174817343),(492,129207784415407),(495,8539466439743022005193428015923222),(497,2170443156859309931684232843091982),(498,74961665826747370617659438),(500,1080987069898670224),(501,1099011914909302966),(504,34759827421229969580310534),(507,73148535446330700582928529),(509,139103993290929),(510,56831271426894235342291427456484769871),(512,1094495120135913672),(514,9187577560622870315190),(519,138548934877277),(522,69521204589670402100715667),(523,129207784317098),(524,16308322406),(527,121510397894811),(528,131955220553809),(531,133605831155925),(561,554660008826812765283393061000),(562,8744747586220979339412),(563,139104395854013),(564,1121528814138876080),(568,8855301932278463569979),(569,4464548965584940433470),(570,4482848325663525781442146834940040),(571,37783396483980339681173563),(579,9335174019114981859481),(580,1117015867454570648),(581,12953297041),(582,15772434507),(591,8117414163181131243674),(592,34088551858214),(593,131951059410991),(595,6936818045460759527558),(611,123709890977992),(612,1693419988130127897),(615,4888602985113667842125120987603083),(616,139103053766856),(617,4169401058206027333664),(621,139103322087611),(624,96768768565387),(625,508942496047685664),(626,34155733468823776454246414),(627,8302025739450220486801),(628,1040428282691068039),(629,614085966452714502981222629466),(650,2631802388564981486068296506709242109212950560),(666,1085495065357705382),(669,104580717400719211002290235),(681,133044866834483),(684,4132543606551738744881),(685,1080987069696835665),(686,891425031574052344718489616454),(688,7600909834914840526982),(690,123158188458017),(696,108202698242195238399959087),(697,871584749913088801011032358944),(698,102816082436235),(701,842273747041968275),(704,130305953980587),(711,842273747377643659),(714,1040455772025577647),(725,13872514559911175839769),(728,36574175444400737622671392),(730,8376917447770257617167462351634511),(733,827016488875797518287096037440),(740,8966176069101917806726),(742,37783212016547851070570576),(757,1040455771018903687),(758,123158188490785),(764,936852637080494216),(766,7545365893840223675289281323556916),(777,309521583996834510408291835966),(791,995415378242396298),(796,132506721837198),(801,3473470),(802,213856219643910),(803,4612231017210392854588),(804,216055242899462),(805,544999332425220121),(806,222652312666118),(807,224851335921670),(808,27447951400),(809,3449143),(810,869298093920854161),(811,108203104088588605979025455),(812,3547451),(813,3383358),(814,9335174029561080512725),(815,1032515441575152628765896966170),(816,7140032177226632345236223594078240),(817,3547409),(818,3547417),(819,1693419987324903511),(821,3318049),(822,3350817),(823,3539006),(824,3187043),(825,3187015),(826,846779546028261515),(827,3186983),(829,8855419057754814152787),(830,227808473021317092718367973402),(831,12766061192959392145434),(832,36224383817068255530060829392864927776),(833,2482238),(834,8634004018602950770714),(835,3547439),(836,9187564044322335940742),(837,1441220604597854256),(838,4243021385370123419674),(839,12765664863547799822362),(840,37782916796576828725092377),(841,3547447),(842,3383611),(843,3416379),(845,2842939),(846,108202661326189092844003375),(847,76171182126839190647062684),(850,12618090910408099020822),(851,79171347423311),(852,8929205980172441542718),(853,3547457),(854,123158255820974),(855,195168951697480),(856,222656742391880),(857,1090000867430719627),(858,224306009833544),(859,1824024375511933004),(860,6774587278111916776881606179225670),(861,3394610777814538248221),(862,279805884750227058823260405774),(863,35737282224145),(864,74962293209700666021634215),(865,3481935),(866,3514703),(867,186372858675272),(868,1396218146784206886),(869,1089977225246589088),(870,2842967),(871,3449175),(872,3514711),(874,3383643),(875,3416411),(877,8707921672962785812686),(878,3514715),(880,1085464276884332678),(882,132503769145519),(885,105557277409312),(886,32342566113845914806902846),(888,1117025214175707217),(890,8560329705974331482318),(891,123155504037921),(892,3449191),(893,3481959),(894,65288746488181016082055303),(896,932341339932188806),(897,3383659),(898,3416427),(899,68009751991579060135469201),(900,9335110967070058569905),(901,9335147006313444819122),(903,13651153631026661179442),(904,1094443435035156509),(905,34155991763780352463994912),(906,1040427732666998930),(907,8670987648019867975723),(909,8080516174183870578843),(910,3416435),(911,3449203),(912,103366643802266),(916,1032515441575152628214060523546),(918,126457662332999),(919,9298275989428407902297),(920,8301998709604642725911),(921,1589839392301080608),(923,129204361502862),(924,136354475720878),(925,126455515504777),(927,4612172457769041379387),(928,3121214),(929,123702776389715),(930,72544035688064085943246862),(931,1715924790516842576),(932,292766414593589277),(933,106114617491598),(934,127558851780647),(935,563013732344234046),(936,3440702),(937,1932092074401251350),(938,2809918),(939,11806208975238712262685),(940,1116976276981891161),(943,1080969473349263407),(948,117657945514073),(950,416),(956,8117436673482283974795),(957,1134992874514653270),(959,139103321989277),(962,5132048863433090933067232408461362),(965,9298212923638247186507),(967,9298086840441269624910),(968,7707939644315490162489976549113916),(969,9335142496116680384562),(973,72846377854976078946623658),(974,72543149884007797647458336),(975,1135026963334570077),(976,8965964399369407144070),(979,123155772473377),(980,517286693199944774364586859855298941616190),(981,9298276025712023183453),(996,255041945181199821217651351566),(998,62870636662092568835793031),(999,1080959577744744497),(1000,3984978655114472964138),(1001,911196412064140109638250856502),(1003,12987070831177367224352),(1004,93700015981186695819575318),(1006,66496823744058005826723980),(1008,594281949282553230761127018528),(1014,12953542831),(1016,1121528813870080175),(1032,4612208498113751007292),(1033,1085463728604979342),(1036,56825417187140972361957516),(1037,7896026202246914433074),(1040,131957099831405),(1041,9335174000970892230833),(1042,96722736381154319414050848),(1044,8965959893569615552647),(1045,106114617442461),(1046,1040445325121503367),(1050,1040437629077020832),(1053,767579650769819194992057606166),(1054,2940990),(1055,67706930240855147390500897),(1056,104581012674759272432328730),(1057,827020116834338899993043746830),(1058,66527433523262),(1060,8523413693231168536710),(1061,1695834),(1064,1837521980254511180),(1066,139104597401793),(1068,132504104468637),(1069,544997684231733310),(1070,14026924169),(1071,12322934001327489499206),(1072,14832836817),(1073,16309346410),(1074,1020135437826175646525613916192),(1075,4612231017211466842174),(1077,1950094376940470304),(1079,3449209),(1080,4464634531228745654297),(1081,1139547061408858300),(1082,1094503917638443206),(1083,71333707672649395509747776),(1084,119311441690777),(1085,8597218681173656813710),(1086,13355924648408021327914),(1087,4464634536726706651168),(1088,13872496542763753201752),(1089,16980517040),(1090,66528238829630),(1091,2891838),(1092,436897547735777312),(1093,8389369885),(1094,131951059804241),(1095,73450914551754740368490634),(1096,1080981022584717456),(1097,1040455772226904243),(1098,563016481593065532),(1099,226507516444776),(1100,136355549880529),(1101,76472675203001665288912928),(1102,508963937866727472),(1103,71334740879533037279838348),(1104,194071923425368),(1105,1058448728514674830),(1106,91277699689437103546294314),(1107,7084252354570109820987),(1108,1441214007527989280),(1109,309521583996816496009513918526),(1110,3506238),(1111,12885295136),(1112,129204092354606),(1113,1085497267669303457),(1114,11142315338119512449038),(1115,11142671185715952746510),(1116,4464548962835691454496),(1117,1094477525801844870),(1118,14020088512500382261301),(1119,109962371203209),(1120,132506990739631),(1121,1062978716488294539),(1122,132506923163787),(1123,16980541611),(1124,752135225852944398),(1125,11585257889863274291250),(1126,1589839395724034140),(1127,11806208973588706598929),(1128,103914385932352),(1129,3514721),(1130,1139547061341700272),(1131,309514329630138468605683433504),(1132,2744382),(1133,360331405597065230),(1134,517946396431958042),(1135,12483739711),(1136,102814874558598),(1137,91278068637833224842985510),(1138,15503081578),(1139,139103322218696),(1140,15906381984),(1141,139102986444960),(1142,1040432131049119914),(1143,1135043460707270770),(1144,139104463233217),(1145,3481903),(1146,1058449279075877039),(1147,963870386218524806),(1149,65289410557456870878118033),(1150,139101174358176),(1151,1040432131183337622),(1152,136354474958935),(1153,3416445),(1154,4464621029225822404656),(1155,213310893555784),(1156,103366643802259),(1157,132502896591014),(1158,4612208498113751253054),(1159,1396179110363324438),(1160,65893393987035604089716874),(1161,1139516821147631770),(1162,103366643826827),(1163,981883135527706767),(1164,8892389113699881304268),(1165,3948044634570407526442),(1166,8855085730906832879664),(1167,1139547611231699122),(1168,94018647244934),(1169,76171182140358783877128334),(1170,3383631),(1171,129206173646989),(1172,53198639705774138227523718),(1173,1139547611231748312),(1174,12550643851),(1175,119854485659731),(1176,132504104698016),(1177,139104395731104),(1178,103366643605651),(1179,1044962120432017583),(1180,1040432130981970062),(1181,1134992872366907451),(1182,8966090515553142907027),(1183,12886327359),(1184,130303940485286),(1185,1085481871218172070),(1186,132505111224486),(1187,981870491076845706),(1188,13208413754460270542886),(1189,128650578813027),(1190,133056611278947),(1191,842269899086766219),(1192,1139523416203935892),(1193,1117025214578606256),(1194,111225787599529898595065903),(1195,3481969),(1196,7674638262215566803080),(1197,1135030266030686301),(1198,15772238013),(1199,69521278372144197561409710),(1200,1441187618040840209),(1201,1098993770350174322),(1202,1089974476467519658),(1203,102816082608270),(1204,1080921090542780464),(1205,37783211921949166332543005),(1207,129756332163184),(1208,12885418031),(1209,8523413692131522830515),(1210,134156727574675),(1211,28724166703),(1212,12550815898),(1213,3099395317538511470598),(1214,896306371543924372040243961903),(1215,463901001410535438),(1216,138555109056627),(1217,15385147569556775731260),(1218,96218744406158),(1219,11745411214),(1220,9298239982621621100591),(1221,132505379938511),(1222,138553499271261),(1223,129207784136843),(1224,129207784038539),(1226,65288156192370657376403591),(1227,3481963),(1228,12685009038),(1229,11585073225236054728730),(1230,109411771653779054783848495),(1231,97311141642272),(1232,139102986403949),(1233,35737819283488),(1234,72543814246043466611540000),(1235,6493974573458757107851),(1236,1117027414004564156),(1238,1139544860908855483),(1239,32989308600346),(1240,14020088508102268911676),(1243,9150670557827942711496),(1244,136904298930380),(1245,129204428857510),(1247,9298280542513307254996),(1248,136904768684149),(1249,139103993299101),(1250,9187577558973267247304),(1252,8486326530506415587462),(1253,2176963526717463412742),(1254,132506252378321),(1256,1094477526070509718),(1257,1094477526070542490),(1258,106115422830746),(1259,109962371137673),(1260,133605831188693),(1261,138555110105305),(1262,1094498968359362743),(1263,563016481593032766),(1264,436899747295903776),(1265,414381199000584218),(1266,3948017612972844769342),(1268,127007620407462),(1269,11806479192865823260701),(1271,1121528813870252208),(1272,123709622419609),(1273,132505110650929),(1276,1085495068109471920),(1277,36574175471427284195606553),(1278,62871522110311706454532236),(1280,139104395952285),(1281,1099011914909311159),(1282,940939013525403965817992208413),(1283,737358),(1285,13577312604388730871887),(1286,12987052816778924392473),(1287,3800425643785434152982),(1288,3407934),(1289,569517707998579937309006938246),(1290,4612122917624927993888),(1293,9187577559523492823249),(1294,133606435250378),(1295,11585037196439035723823),(1296,32989308665882),(1297,4612122915974117048349),(1299,34088551858198),(1301,8486339991271142645818),(1303,12322861933837510909966),(1304,75264635363109005894017224),(1305,29319845736435871566266394),(1306,355825057190625294),(1307,1794144),(1308,13208413754460270772294),(1309,129207784259659),(1311,1085494517279613073),(1312,8560329705974331457736),(1313,842270998598467723),(1314,1121530463808970968),(1315,1139547611231781084),(1316,129758143275051),(1319,9298276039463033012434),(1322,1612416766616289350),(1323,73752592536779443454320793),(1324,1139544312226996437),(1325,8707921672962785788108),(1327,136349643120727),(1328,8486484108109022879815),(1329,100949475365906288218857546),(1330,100949475365900790123339790),(1333,79172421165135),(1334,116560246309013),(1336,35737282281489),(1337,4612194984014522073136),(1339,133605831123122),(1340,16980541660),(1341,66497229585940075653529739),(1342,4612172457219889520669),(1343,9187573055923462799573),(1344,26297235985448724523532298),(1345,8634040080387332194393),(1348,9003105606939157643476),(1349,9298276039462093471922),(1350,35738289045536),(1351,842273747645841542),(1353,136905372786896),(1354,1040432130444902538),(1355,1139540462862344379),(1356,9187573055923462873301),(1357,9150666051479267631279),(1359,35738289143840),(1360,11745452090),(1361,76171182126839190646915119),(1362,792729753094414482),(1363,225331384385924658206408327174),(1364,297137346941367964621597106216),(1365,106115422879904),(1366,132504104689824),(1367,4612194984016132833342),(1368,111225787599529900205940815),(1369,941305654608904224),(1370,75264524642109967228846280),(1371,34155991687204314250870816),(1373,66498742345056558871937164),(1374,8707921672962987213006),(1377,106114617417881),(1379,139103053611165),(1381,139104060407985),(1385,1085494518957662409),(1386,1085473625686147217),(1387,1121523315976626377),(1389,132506990485680),(1390,1085495067505336465),(1392,1139544311555875029),(1393,1504253408134668358),(1394,846853145309220565352855535686),(1395,9335169527059756581041),(1398,127008761258150),(1401,11806425149670295044143),(1402,846779546028187787),(1403,1058449279075721355),(1405,63475173277808086433841299),(1406,11806479219254303875113),(1407,562985691509030944),(1408,119857236893723),(1409,12618036865563303231567),(1410,63144820480378256494233441151901745212),(1411,129207784521915),(1412,139101174235281),(1415,13577366650333038239821),(1416,132506654998729),(1417,1058442681200550027),(1418,121510733349021),(1419,15772434634),(1421,436899746759032864),(1422,1044962122311057582),(1423,8929061901822569136274),(1424,1121528812595183792),(1425,136903762043084),(1426,1121523315976511686),(1427,12987070831177098764368),(1428,136903761952921),(1429,9298280542513307295960),(1430,76171514204273961841959128),(1431,9298280542513911234761),(1432,8892389116998885998797),(1433,139103993299146),(1434,1441220604597854240),(1435,475406758186895072525885374481),(1436,139103993299131),(1437,53199193144128995025076358),(1438,522480785270915134),(1440,842273746773524627),(1441,105563317608481),(1442,132502963167313),(1443,34760417753075723381891134),(1444,3039294),(1445,2974049),(1446,1094478076094898330),(1447,1914087023150121030),(1448,91280983439569653065924646),(1449,6493974576207536177288),(1451,139104597450940),(1452,1008927827197239452),(1454,132506923434129),(1456,34156139337730741036646417),(1458,1842034374364004401),(1459,16644243545),(1460,1121529913046376658),(1461,1099011914171326642),(1462,56825306493165181198278796),(1463,1121529913046393045),(1464,132505111371936),(1465,76471457997153916479946886),(1466,1094477525197996179),(1469,7140032177226189398194071995605024),(1470,1044962121035997319),(1471,9150666051479267909830),(1472,1121523315976560841),(1473,15200409884801269760029),(1474,12618090910408166268950),(1475,12618090910408166268998),(1477,35738087587869),(1478,4543794599349140874029354768793736),(1479,8892375600151817486536),(1480,819746951604134034),(1482,136355549880537),(1483,37783396502006285545832488),(1485,12765561280206010277917),(1486,544757697290689817830759743628),(1487,111829881547431942942285874),(1488,1058448728716075162),(1490,563003285842886688),(1491,562985691710447664),(1492,14020088505352482938909),(1494,1117025214511497391),(1495,1747432393037717551),(1496,123709890822301),(1497,1819489987075645487),(1498,8486466157489234174016),(1500,72846451542859436610936974),(1501,72846377854976078946623630),(1502,132502896590990),(1503,96768768655499),(1504,69520134529876093897367686),(1505,133605830647955),(1506,8670987648019868237962),(1508,12766200854575686836250),(1509,8117414157133615882380),(1510,70427603630808318149271692),(1511,16980345009),(1514,103366643761299),(1516,990879889489084564),(1518,96218677100583),(1519,792729752087707782),(1521,1094498968694833299),(1522,124258908258418),(1523,3288653839),(1524,623997044361407791259610415304),(1525,1139544861982597307),(1526,1094498968694874259),(1527,1117025214578606255),(1529,8966135548799832473746),(1531,111829918476942290041921591),(1532,129206173147179),(1533,279249568330498086),(1534,1396179110363324454),(1535,1441257438036066336),(1536,127008760782983),(1539,1121528814205796553),(1540,9335174031210683621558),(1541,38386042742666413368365827767422861486),(1542,79170139185167),(1543,113259361722383),(1544,105560699969583),(1545,12322888959833724805134),(1546,13577312602188029493265),(1547,4462669911485913097198725470716042),(1550,138553095626845),(1551,1135009371148263485),(1552,105563586043937),(1553,562985691509047338),(1554,79172421034033),(1555,27808651518889292021841934),(1557,103366643810479),(1558,824256600088977543),(1559,1135043461848514738),(1560,534850549165912247018506551430),(1561,4464634536726975152160),(1562,102816283975834),(1563,109420848037343917704527946),(1564,136352328212647),(1566,8043694750228364476572),(1569,1139543759182545066),(1570,1139547061341700271),(1571,136353803935833),(1572,139103993348271),(1573,1080977169931051089),(1574,1134992874514653275),(1577,39881627076877574323610770959315894412),(1578,4612231018310575874088),(1579,12322906976431257542726),(1580,12322906976431257542670),(1581,968374537145409671),(1582,8929070911221920907410),(1584,114852565058373786924490781),(1585,1139547611231781052),(1586,71032730812578761746538634),(1587,1058470170803527855),(1588,1135028616763613340),(1590,1843286),(1591,1843278),(1592,75264524642109967430238414),(1593,123709286932626),(1594,1761376),(1595,1085491219280551951),(1596,85770296369245),(1597,134154512908402),(1598,1040455770549117063),(1599,788210208870621318),(1600,96217066512527),(1601,842269899086774417),(1602,1843290),(1603,360331405865500686),(1604,123709286916241),(1605,1067481219825541326),(1606,96768768532615),(1608,8633913964753821999162),(1609,15906332847),(1610,132506923581615),(1611,1693419988130340967),(1612,1396207701423775799),(1613,14020088509751603241019),(1614,15906234534),(1615,12987016787981905813536),(1616,1094498969097773234),(1617,1396214295138066470),(1619,132506655137993),(1621,1121528814205984944),(1622,3948013103325701980174),(1623,134702188167317),(1624,134155586912370),(1626,139104932995265),(1627,12765628834750780792858),(1628,132505379938449),(1629,563013731270246460),(1630,5111783787408283668599256194359496),(1631,85768014356507),(1632,16108036313),(1633,1661864000788856880),(1634,15772475506),(1635,123154966519841),(1636,123158188392481),(1637,132506923434160),(1638,13208386729564038815782),(1641,83567246057489),(1643,68723839295520),(1644,981899631557959818),(1645,1117024664487215270),(1647,1794126),(1648,102815746990234),(1649,105561505357856),(1651,1094478076094898346),(1652,846779546565165170),(1654,106115489947808),(1656,3473467),(1659,1062952877964779659),(1661,869298093920878737),(1663,1099011913835569335),(1665,130307631538351),(1667,1824026575072108616),(1668,72540161344831921641349179),(1669,1837537373954220104),(1672,931042135330241528719900909616),(1674,797205857883873312),(1675,4612194984015730008106),(1677,8523413693231168536719),(1678,109411206029450),(1679,824255500577259655),(1680,1121528813869990059),(1681,1085497267669303441),(1682,13577312602188029632529),(1683,8966135553199758000274),(1685,7708172341677700124820318760296474),(1686,9187573055923462873297),(1687,4612122918723365797928),(1688,4612122911575868964893),(1691,8523413689380864647334),(1694,1139547611231649980),(1695,3579078221850369851421),(1698,105561505374267),(1699,14020088509750865256508),(1702,1085497266528444561),(1703,129758144315567),(1704,15772238001),(1707,7674638256169058181262),(1709,100615582834826),(1712,481939041164967978),(1713,4612194960923368480800),(1718,15906332826),(1720,139104933027954),(1721,4243165518152533000218),(1722,522480784197009458),(1723,129206375235754),(1724,4362567712),(1725,68723839074333),(1726,138548934615072),(1729,136905372631185),(1730,129206375235771),(1731,932341341542989959),(1732,4612208489316584243260),(1734,102816082436238),(1735,83568722632727),(1736,132506923581627),(1738,1139531664621789362),(1740,76473745663672971553325268),(1741,4280162589091381624882),(1742,139100771729547),(1743,131945757810735),(1748,139104395952315),(1752,139103993028762),(1755,138551351279648),(1762,16980517009),(1764,16711360566),(1766,1090000315057922230),(1769,8892267480221964443790),(1770,3579078220201102409754),(1772,7674566196924947480712),(1775,119857237680263),(1777,842261101785858196),(1781,119859250946183),(1782,8892262976622337073294),(1783,1062946280492335165),(1785,66498779112442267255906444),(1786,16980222109),(1789,1139547611231772829),(1790,508942496181903392),(1791,71335294308875746952953994),(1793,517946946456313882),(1794,37783101309056311812931632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7c27a837107ed 0x145400480910916 0x75c5df8d03095a 0x6c43a582390432) (w 0x146c68b883286e3 0x20e43f580bf0b8a 0xdc427b83a91a6e 0x7243a58d03075a)) (q (w 0xa243ac821903ae 0x12aa05fc1b10472 0x16c1a7859f0802 0xfa401c84e11186) (w 0x108443f43718122 0x99420485e90be2 0x12241b880830012 0x14a425683ad0eb2))) (q (q (w 0x6bc1988bad0ace 0x8e429381d70432 0x1f1427580bf09ea 0xcc614480e10402) (w 0x1e3c27280191455 0xb6415588890ef6 0x1d44a98cf71896 0x1de4211840c8557)) (q (w 0xc0413f8195185e 0x16c25582ab03f2 0x8e40038bbf09c2 0xa2427a84ad075a) (w 0x1fa2155c0e10402 0x6420d87ef0b6a 0x1424444887f0dc6 0x254c2e58c4b00fa)))) (q (q (q (w 0x6bc6468c9d163e 0x8e41558091000a 0xa243ac84f5075a 0x1f1427580bf0662) (w 0x108203ec0e10402 0x1982155c3b10b8a 0x1b02198c95b0916 0x312c3a5821d03de)) (q (w 0x1d64284823900fa 0x22b446982890662 0xeb40ff83e509d6 0x103a03ec28b0402) (w 0x13ac425807d0916 0xa2c0ff83e50402 0x312c4fd878080fb 0xf4424587f30512))) (q (q (w 0x2fc27b87970fde 0x1fdc27587eb0986 0x8043e283e5075a 0x1f400c81ff01c2) (w 0x1f635687bb0516 0x2624115858d1005 0x243205fc5b90b66 0x202c40187990976)) (q (w 0x1b43d640e18ffa 0x1f02100c93f02d2 0x251a198c6ab1152 0xa421b8c8ff05f2) (w 0xeb66c18a7f08fe 0xe821e8cd2d1525 0x61c05b43e5877e 0x212460089868803))))) (q (q (q (q (w 0x3b421e440d8362 0x1226637807c88ff 0x24d2255c0251051 0x1f1a261c57b03d6) (w 0x274a272c86314e6 0x1ca43e344eb83d6 0x2ffc35187b90f2a 0x13ae2758b4c8a2b)) (q (w 0x1efa198c3310cdd 0x7bc621457b973e 0x164e0d98aec8afb 0x2cc22cfc1570f65) (w 0x18042f245b58616 0x81e0e582068b73 0x5a2175c2eb1149 0xfec384416782ce))) (q (q (w 0x18de00c87568c37 0x212330c2e511c5 0x641f146a39926 0x34e069841487c7) (w 0x208a20ac0190e7d 0x15f42d446ad83e2 0x1b064b88b508afb 0x133a026cca10099)) (q (w 0x2bdc0f244cf82fe 0x1b9e172886a83cb 0x2cea384c1711715 0x4cc26747298476) (w 0x133e0bf87068267 0x217a173c61105cd 0xc3c21f470786a2 0x1f1422c8c328e6b)))) (q (q (q (w 0x4e4521473f8f76 0x18fc1c98c628273 0x18042b182d5061a 0x1de616a863e8eaf) (w 0x1dee0bf81e9015d 0x21123c0c4ef00f9 0x2c17f85c70a96 0x13c43db84610a26)) (q (w 0x1f40c7877d0f8a 0x2c16d81788f0f 0x13c43db84610a1e 0x1f40c7877d0f8a) (w 0x15545cb888482f3 0x1f142db8c150aae 0x2c3e3864312ae 0x86418182e88aaf))) (q (q (w 0x1f0454d81b10a36 0x1e043dc8a110e0a 0xba6111800b0912 0x1cb45328be71291) (w 0x128c3d682e90f7a 0x190c36186fb0aae 0x1edc23081790f8e 0x1e1c3e081c109e2)) (q (w 0x1f140d5800b0efa 0x63c27e84890732 0x207a0bcc07d0322 0x6ae1af83a114c2) (w 0x92c56a81f70169 0x1cb44a441c187c2 0x1edc3e287c10f7a 0x8e44cc830085d3)))))) (q (q (q (q (q (w 0xe6460787ad06bf 0x155e03a81790912 0x1e1e0bc807506bd 0x12ec4ae83510d75) (w 0x1e5455187b10f8e 0x122c0d08b090602 0x1ee40bc8557048a 0x7043c087870f5a)) (q (w 0x5e403e80750aae 0x213c54188448383 0x1ee41a8835912ba 0xd2c2a588d9073e) (w 0x2dc41d884f10016 0x122412383010512 0x5e40e0878100fa 0xd642c3884e8697))) (q (q (w 0xfd424c870f06a2 0x20dc2d587888aaf 0x1edc3e187c70aae 0x1d4436b871d10de) (w 0xac408f824f1422 0x21cc278800b056a 0xc0467381f50512 0x1f424482cd19da)) (q (w 0x13222abc1790f02 0x21bc3be87c51302 0x2c31387b70ea2 0x1f0c144807d09e2) (w 0x1aee532882e8b57 0xefc48284e50f79 0x1d743e287c10946 0x2c1a584890b56)))) (q (q (q (w 0x5e441545ab8c4e 0x1ec438887948e1f 0x20ca3c7c7b90f0f 0x1aee40f876b0d76) (w 0x1e943ad8a650f45 0x1e042ab878e8eb7 0x1dae2d587ad0e1e 0x1f041cc872d07c9)) (q (w 0x1d8c502877487cb 0x1aec3db875b07ca 0x1a5c36b89030d86 0x1dac41a8a110c86) (w 0x12242d587ad0e1e 0x155c0e081790f02 0xd2c03e800b09e2 0xb9c2c68a8287cb))) (q (q (w 0x14a43d483d90f22 0x240c36b86970572 0x27f2173c6271422 0x25741d2836f060e) (w 0x1f041738c2f0a4e 0x86404181b104fe 0x7dc14481eb06be 0xe6411f8cfb0e1e)) (q (w 0x1f400584f10912 0x1e042ab86270696 0x25a144c17907ca 0x17e405a801b00b6) (w 0x25741a8839f0762 0xe64122830103ee 0xb9e24583e480b7 0x190c361805b1545))))) (q (q (q (q (w 0xf9414487ad05ce 0x5e43c084890c4e 0x2c2ab834b0382 0x1b5c5cd42898f8e) (w 0xb9e50883f5095a 0xb6c26b8ae70601 0x1f40bc828911d6 0x22dc2d7899c80fb)) (q (w 0xd641cf87b10f82 0x7043c087b903fe 0x284438285570696 0x122432186c311e6) (w 0x28ea1f2c7bf0016 0x24143de45578392 0x1f0443184a3077e 0x2c1a584890f8a))) (q (q (w 0x1d741f2856f00fa 0x22b4362805a80fb 0x12240ff800b0382 0x16e1f2807d02f2) (w 0x16c3d688fd0511 0x1f1a02dc28b02f2 0x2f1203ec2b91976 0x2364532417983b6)) (q (w 0xa261c2836c8383 0x10e2145c057134d 0x32e4048434b8e5a 0xf960d587b486db) (w 0x2c6a244c19b17b1 0x303c1f245ab931a 0x203c34087fc8e1f 0x8a41f146819062)))) (q (q (q (w 0x1efc3d987b50eba 0xf8e6648c0f0d02 0x256c3d8893b05ad 0x10c403484f109f2) (w 0x19f2340c4f500b6 0x32fc0e68359096a 0x1eec3df87950f62 0x1eb403487b50f72)) (q (w 0x16c27a84f90862 0x13e43f0406989e2 0x13d4278805b0bda 0x1eb46a6875c8863) (w 0xb5c1d883bd0b16 0xd641628c2714fa 0x1f1c3ca87b1197e 0x1ed43dc87bb0f7e))) (q (q (w 0x28343e242d792b6 0x168c523467d8f76 0x1eec64f867d0f82 0x1dae005865a8eb7) (w 0x1b8a3bac05b0f5d 0x1ed43ad87818ed6 0x1ee43dd8795096a 0x1e3e00582fa8eb7)) (q (w 0x9c23c8c00b1445 0x81429383ff0c06 0xec412389ef1996 0x1ecc64f85070f82) (w 0x1e3c3da84b51af6 0x5ac0e5875b0f8e 0x13c43dd879509f2 0x221c3be84f50f72))))))) (q (q (q (q (q (q (w 0x1f1c50a800b089e 0x1eec005816b0eb6 0x13d427c877d0f72 0x161a138c1cb09e2) (w 0x231411e85c519b2 0x8723adc59903ae 0x17123c7c991082e 0xe242cb86db03d2)) (q (w 0x1e5e00982708713 0x26444c7821d02c2 0x7d40fc81ef178a 0x10b427881cb03f6) (w 0x13d452d83ff0bca 0x5a23ccc30b09f2 0x1f1a3cfc16502ba 0x1df43dc87bb05f6))) (q (q (w 0x2f144c782b485f7 0x9c01689668f47 0x19d207cc0f9089a 0x289c3f14675837a) (w 0x1e946a387b88f4b 0x1a4c32d873d0fb2 0x39c15c800b0cde 0xcbc004844d0cea)) (q (w 0x93c27c801301f2 0x3e627884f501a6 0x15ce28386f10ae5 0x2dbc5f980f90529) (w 0x2b841ff85e50be2 0x109c1848a7701a6 0x1bc63ac888481f3 0x1bc4259872f1109)))) (q (q (q (w 0x196c37185730f56 0x261a2b9c00b1686 0x11341978027005a 0x1eec2b9801301f6) (w 0x13c427c80f900b6 0x17c45b784270612 0x2b8427a83ff0bca 0x2efc11e8cda81f3)) (q (w 0x2dbc5f681b10012 0x3e4278801305c6 0x58a2b9cb6f0526 0x1bc60a0813d00a2) (w 0x13d42788b6f05f5 0x15cc5a1800b15c2 0x16c5b782948ae7 0x1f467d472f8ae6))) (q (q (w 0x1e7203ec00b0316 0x87429f81ef0b86 0x1f43d380910e96 0x256c00982390016) (w 0x113439780131586 0x2fcc00280070196 0x13d427c857300b6 0x29dc570842709e2)) (q (w 0x3e41ff85e50be2 0x2f2203ec4f10f76 0xae42b9c2b5023e 0x77c00584b31b12) (w 0x22b436e87c71176 0xb8c3dc84f90016 0x1e641ff85e50be2 0x29dc03e80f909ea))))) (q (q (q (q (w 0x11320efcc7515c2 0xb8e19585490052 0x1cbe45d892d04e1 0x1f40ef801305c6) (w 0xffc2138a7701f2 0x2dfc226407d89e2 0x29e418685e10642 0x187422640f98396)) (q (w 0xec5c641df8bca 0x24b4657857505c7 0x150c14788bb0896 0x11e456b84f10026) (w 0x112e39785e50c3e 0x24b42ba8a6d05c5 0x112c22488bb0fda 0x4c03e8ad708f2))) (q (q (w 0x30e2171c4f10e5e 0x13c400980fd0fda 0xb8e171872f1176 0x112e03782d302c1) (w 0x15240cf84a10f5d 0x98c171832b0016 0xb546ca42e3849e 0x111c2a183270943)) (q (w 0x72c17185ef0bce 0x235c3d942e380fa 0xc9e3dc87b10f8e 0x26343e084210b99) (w 0x152c2f888630f8e 0x150c2af85e7123e 0x13d427885ef088e 0x173627887bb09f2)))) (q (q (q (w 0x187602d88ff0301 0x1d4443786170f89 0xa4a397c8df0a96 0x1d2e2d3864105b6) (w 0x1874223872f0a85 0x17c42e684f10892 0x173617185ef0bce 0x2f6230ec4f10f2d)) (q (w 0x1cbe0b286f70516 0x101c134827f0a91 0x1d6617185cd088e 0x169c66d828501f1) (w 0x23b430e42858b46 0x190416f81eb03e2 0xa160e58601050a 0x150a3ccc61f0a89))) (q (q (w 0x9fc3cc41df83be 0xa14307479d8bca 0x17942e6807d0f3a 0x1d2c18642858eb2) (w 0xa1403e81cb15da 0x1d2e3ac85e50c02 0x6dc233836d1331 0x2b4c18685a10c82)) (q (w 0x119e2f687e086db 0x25442d3864105b6 0xdb40db8c4901f2 0x13d427c86010e96) (w 0x179403e81cb09e2 0x3145e18007000a 0x1d641428bf30196 0x9c207cc5cd05c6)))))) (q (q (q (q (q (w 0x28c0fe436d85b2 0x9c2051c091042a 0x1d2e0f685a182c2 0x13e40e580a3043a) (w 0x28c0fd85a08147 0xa4411c836d0602 0x1582051c1b70396 0x1c45ec816102fe)) (q (w 0x13e4051828f08ce 0x6dc0e584f109ea 0xdb60eb888e8147 0xdb405185a51181) (w 0x13d427c81b70a7e 0xdb60b281168147 0xc340ef80a30f31 0x32c07c8a4f15ae))) (q (q (w 0x140038bc3018a 0x1d642f2828517e6 0x28e03e82e30b9a 0x222207cc1d70645) (w 0x7a420b41df9896 0x77e22781de850b 0x34e20380d30bdd 0xa16051828501f1)) (q (w 0x37ac171c0e30b41 0x1f40e584f5000a 0x77a29fc4f10026 0x2405980d30dee) (w 0xc1c29f8097007a 0x7bc3dd86db14b6 0x7a40f581dd03da 0x13c400980a303b6)))) (q (q (q (w 0x25e27a84f90016 0x263c02a81f905c5 0x2f142c48585000e 0x72c1428013012e) (w 0x13c427c84f500fa 0x1540fc85a081a7 0x2f142c48585131e 0x13e400980e3012e)) (q (w 0x13c403e81cb09ea 0x2f1204bc0d317da 0x25c069c1d70f1e 0x246204bc4f509f2) (w 0x13d427c81dd8712 0x1bc43cf4097812e 0xce44ee41df82ca 0x112414085ee850b))) (q (q (w 0xce6397811685c7 0xdb45ec43898012 0x13e41c48deb0893 0x16c27a80970396) (w 0x2fb403e80e309e2 0x2efc68e821e8713 0x119c22683890f5a 0x17945278621051a)) (q (w 0x1f427884f509f2 0xa1402d8bed012e 0x21c24484308713 0x2efc10f80090282) (w 0x16c0e584f109ea 0x1bc1b680b88913 0x13e4017809300d2 0x16c27887ad09ea))))) (q (q (q (q (w 0x10c402d833886db 0x12243d6836d0012 0xa341a6834701c6 0x13d427c8625138a) (w 0x25c051807d0396 0x111c2208bed09e2 0xa1c142838904da 0xce61a7889e84db)) (q (w 0x7b400d836d87d2 0x25041ba8009010e 0x4c5df821f0432 0x111c13682970ace) (w 0x13d427c83890882 0x28c03e81cb09e2 0x9b65f6805b012e 0xa5c4a989410025))) (q (q (w 0x7b40b082d68713 0x8640a0807503d6 0x1a02223cbbf043e 0x72c278819b17b2) (w 0xf8c3d8448980b6 0x1a45ec86f10572 0x360c590819b0762 0xa3407184470f5a)) (q (w 0x13d427c826d0712 0x25c051807d0396 0xa1402d8bed09e2 0x66c0b1806884db) (w 0x8f40f981f10492 0x38c02d81cb09e2 0x1a6278823d0026 0x13d427c81170f59)))) (q (q (q (w 0xf8e02d838989e2 0x8ec0cd81630861 0x13d407181df07c6 0x7cc02d81cb09e2) (w 0x5020efc06903e2 0x312c193405780ae 0xf8e11d87bb1992 0x88c03481df0026)) (q (w 0x1f427884f904da 0x2fb402d84f5012e 0x5045ec41df850a 0x9b6037806b0336) (w 0x183a0efc2e303bd 0xb8e03e8285851a 0xb8c218c27f0bcd 0x77a171c1df04e2))) (q (q (w 0xa1603e82850862 0x58c5ec80571331 0x5840ea81408863 0x9b411d8999043a) (w 0x6bc218819b18fe 0x1122218c05b04da 0x6ec6f584891b06 0x13d427c84310f5a)) (q (w 0x13c404b80a30396 0x38c17181df00b6 0x111e5f6807d050a 0x7c40fc8953022d) (w 0x1eb40dd8deb02c2 0x2d0c02d826d0862 0xa1407184470f76 0x72c27884f905c6)))))))) (q (q (q (q (q (q (q (w 0x13d404b80a300fa 0x9b60ef805b17da 0x1eb441f85c3022d 0x7c0f781e903da) (w 0x2467381af0956 0xa1602d892d05a6 0x4ec6ef82f90375 0x13ac307861f050a)) (q (w 0x77c1368a0304c6 0x13c427a84f917da 0x6ee04b80a300fa 0x202c25987130ff1) (w 0xf3454688050ffa 0x13d4591834f0a96 0x13c41f48cc90016 0x11041a741df89f2))) (q (q (w 0xc340ef8a4f0ace 0x7cc0fa83e9072e 0x30ac6c686e50446 0x72c27884f90fda) (w 0x8ec1b6426d9332 0x1f82142c1f303ea 0x20fc19c83e90ef6 0xa1419181ef03da)) (q (w 0x122c13842e38522 0xfa4171828f06db 0xc8c0f781ed0672 0x13c427c8639050a) (w 0x2c6a142c4f50396 0xf364c682e38016 0x111e1d884318f76 0x183c220861f0509)))) (q (q (q (w 0xdd413683eb17e6 0x1400f8025005a 0x13e40dc81bd0006 0x13d404b80a300fa) (w 0x13d4218401f8376 0x261c3d6426d89e2 0x15a142c075181e 0xa1416b44319786)) (q (w 0x13d427c84671b06 0x183c00f809709e2 0x112603e81bb07d6 0x183c224828f04e1) (w 0x112603e81bb07d6 0x1f1a244c4f10e89 0x1eec2f88507119a 0xa3c224848b0dee))) (q (q (w 0x1f40dd83eb0c1e 0x187c2e1858b09e2 0x122410282470762 0x122c27c82850146) (w 0x6ec1f5860f0892 0x13d44c6801f00fa 0x145ce420589e2 0x864170843103da)) (q (w 0x8143d689870472 0x13e4147848b05b2 0x7c05181cb09ea 0x1f40dd83eb0c1e) (w 0x1c04842058892 0x3142f74285800a 0x31fc0f5840702c2 0x8ec03780870432))))) (q (q (q (q (w 0x10c627a84310396 0x8f43dd8c4b04d9 0x7c4c384311992 0x13e42788449040a) (w 0xec44a1855a8913 0x10c4664848904da 0x7c27884f9130e 0x2f8a136c2050892)) (q (w 0xa42218c0e3018a 0x13c41368013040a 0x112c0cb42058376 0xb343a541978336) (w 0x72c278819713aa 0x65e03e8431040a 0x8140cb8de304e1 0x1eb20cbc07d0862))) (q (q (w 0x9b603a8c0f12ce 0x1a12218c78b1071 0x47c00587b9131a 0x25c27884f9032e) (w 0x77c2b3419789ea 0xe5c43c830d0672 0x24400d802707d2 0x8e40f9823b047a)) (q (w 0xdd419182210446 0x4c64e80fd03a6 0x13e400f8205032e 0x28c03e81cb09e2) (w 0x7e0dd84f5012e 0x207442b84311085 0x65e00986f6812f 0x180446a85a31595)))) (q (q (q (w 0x7c05181cb07d6 0x1a452389528377 0x28c03e81cb0b46 0x1a60dd8bed003e) (w 0x291a03ec00b15e5 0x119a0ddcd3d03f2 0x13c427a84f905be 0x108465641df80b6)) (q (w 0x1ed43dc87bb0f7e 0x5940af85ec840b 0x2c03a82048673 0x8d611a8a8c840b) (w 0x13d427880690409 0x8740c0420589f2 0x7bc02d84f1040a 0x1a40ef864103ea))) (q (q (w 0x60600f81cb0376 0x77e3de8c970f89 0x1d4443785f10f82 0xfac30088df0146) (w 0x1a6034801f0302 0x6063a8886f03bd 0x1f02102ccbf135d 0x167452d41818302)) (q (w 0x19021cbc4f909ea 0x72c1cb859b079e 0x6ea034c01f00d2 0x19d21cbc01f0396) (w 0xa521e7c13b1bbe 0x10c600984a104c6 0x98c32081f50645 0x10c425082d503a6)))))) (q (q (q (q (q (w 0x28c00f8069072e 0x58a00fc1cb09e2 0x1ce2034c0e30336 0x312c2d540a384c6) (w 0x1b9411d87bb1992 0x13e40518c2b0fda 0x1de400584f109ea 0x28e0e5801f0bbe)) (q (w 0x38e1ac898d1465 0x1ed43df8cc90f72 0xe5e11d87bb1896 0xc2c4e2847900d1) (w 0xf3c02f836f060e 0x7cc1cb85251aa2 0x30ac3f686e50476 0x99c27884f509f2))) (q (q (w 0x7c2ef877904c6 0x28c15a811f0396 0x161c0288cd8872f 0x91c2cc81fd0b8a) (w 0x161c1c5836e879f 0xba028c1fb00a2 0x24c01f84450886 0x24183848b138a)) (q (w 0x13e402f836f187a 0x13c400982b509ea 0x2cc6078744805f 0xd0422681010046) (w 0x18944e2834d1916 0x36146a885871646 0xa441e78051005e 0x13d427c85250372)))) (q (q (q (w 0xad413182670bc6 0x1eb427880130146 0xbe00f85df072e 0x1ed43dc80e310c5) (w 0xfe37b87bb1896 0x13c401f836d022d 0x2d0a071c4f909ea 0xfc07181650342)) (q (w 0x1eec27c84f509e2 0x91c4fc403f89e2 0x29142af846d0522 0x1eb40178527007e) (w 0x47c05183970026 0x1de413184f1056a 0xbe0e5801f0bbe 0x327a01fccab0529))) (q (q (w 0x26343e0887d1696 0x13e43da87b910c6 0x1bda051c4f109ea 0x28c0b28b430342) (w 0x4c01f87bb09e2 0x74c0f781e90a4e 0x13c401781c903b6 0x177c3bc82630a36)) (q (w 0x2692017c1cb003e 0x86401280090aea 0x13e413880131332 0x7c4154800b04ce) (w 0x177c3bc84f512b6 0xb3416985ed0396 0xfe00f84f1005e 0x17142e1879b0f2d))))) (q (q (q (q (w 0x7c41548527007e 0x7c01782d303f2 0x3e43cb403f89e2 0xb4c0f8803f0a4a) (w 0x7c2788263005e 0x113423c8270805f 0x17a4197860f007f 0x251c20383070616)) (q (w 0x377c02f800906de 0x149415882d312ba 0x128427a84f903b6 0x7c01789790396) (w 0x8642a0803e8147 0x244a381f1080e 0x18740e982f90562 0x13d46ef80a30a4e))) (q (q (w 0xfe00f802f12f2 0xe22071c7f1059d 0xfc16982b103a6 0xbc25084f101c6) (w 0x7c05185270396 0x188422085e8807f 0x158c2458c5281c7 0x17a4312813b07fe)) (q (w 0x25e40e584f112ea 0x13e448a83750a4e 0xac40f681ef09ea 0x2e42080c0e3059a) (w 0x45e2268547126a 0x45c19588e104e1 0x38c08085dd0c3e 0xac40f781e91956)))) (q (q (q (w 0xfc3f682cd0026 0x149c017897909e2 0xac201fc01f0146 0x4a071c2cd19da) (w 0x4c45a18cc90102 0x2064bc816501c6 0x15042f489db0899 0x4ec4a38219080e)) (q (w 0xbe415882d303e2 0x128400f84f503a6 0xbea080c9790396 0x20401f81010026) (w 0xbc25084f509e2 0x7c05185270396 0x1e5a01fc4f10f76 0xfc07f88e106e2))) (q (q (w 0xbc27a897909e2 0x2c00f80a30a4e 0x11042378a8a805f 0x1ee43c387c6807f) (w 0x552040c02f09ea 0x1c0c517887d0392 0xef428386e3124a 0x218c4c6875d06b2)) (q (w 0x1954051c7b50f72 0x13e4293808105b2 0x8e428d84f109ea 0x149407c40ff803e) (w 0x40407f87ba8203 0x16c00f84f10472 0x73448d87b481ff 0x1ee43d887bf0016))))))) (q (q (q (q (q (q (w 0x122c35341178a36 0x13c43dd8271079a 0x3fc00987b509ea 0x65a07fc4f109f2) (w 0x4c60b2848b1056 0x20c2a0893d0011 0x26641918219004a 0x16c1478013007e)) (q (w 0x1e9c122830103d6 0x3fc0b284f10262 0x3fc0988271003e 0x161c08b40ff89e2) (w 0x1c410e836f0f5a 0xa1417f81ed03f6 0xb64245815d02c2 0x1c06780c50102))) (q (q (w 0x13d427c80ff04d2 0x16c017801f0396 0xc84087844c8103 0x149c18682950232) (w 0x16742d385dd0c0a 0x23ac320863f1a7a 0x72c02d808105b6 0x170c3f04081803e)) (q (w 0x7e42f682190a7a 0x33e29382df03d6 0xd3c08681610fc1 0x2a94041833907d2) (w 0x6cc22680f50012 0xc3410e853d0a82 0x32742ee860510f2 0x168c2d381ef03f6)))) (q (q (q (w 0x13e406786410c7e 0x13d427880130102 0x72c00f8527005e 0xf8a067c1cb179e) (w 0x1eea07fc223047a 0x2f7c0af40a38146 0x4360bf806f1796 0x146c05184e91b6e)) (q (w 0x432087c0ff0a4e 0x43c66485ed09d2 0x33c07f85270396 0x7c01780810026) (w 0x43627c84f509e2 0x1b1404b898d0c69 0x2c32d88ad0e7a 0x1b144108096821f))) (q (q (w 0x14f42e1810f115a 0x7e44cc821900ea 0x3fc08682b903d6 0x13d427c8527019e) (w 0x204017800b003e 0xf3204bc4f10026 0x332432087bb0842 0x1d6c11d81f503e2)) (q (w 0x13e400980970202 0x7c0e584f109ea 0x28c29340978102 0x3fc086c101019f) (w 0x33a087c6f70a36 0x1ef208bc6f70a36 0x2daa08cc7af12fe 0x58c1348069085a))))) (q (q (q (q (w 0x7c412682d71796 0x464292811703e6 0x13e408787ad181e 0xbc00f81cb09ea) (w 0x13c404080970336 0x146c27a80ce80d3 0x13c404b86f7003e 0x33e03484f90446)) (q (w 0x33c2cc84470b89 0x1bdc27a80810ebe 0x1a411184f1012e 0x33c08687ac819f) (w 0x13e437b80690446 0x7c28d84f109ea 0x1a443be4069812e 0x1f1c4c687b10f66))) (q (q (w 0x13c42c580cf8f76 0x13d404b8081005e 0x240548bca821b 0x1e6c5dd8bbf03d6) (w 0x170c2e2806f0a7a 0x8ec29384e905ae 0x1f1c41080ce8153 0x13c408680a9021f)) (q (w 0x25c040802f0396 0x7c034823b0202 0x43a054c4f909ea 0x1d410f853d0c72) (w 0x25c04084f10152 0x8ec0808527005e 0x2a600f84f500d2 0x1f0412482ab0799)))) (q (q (q (w 0x1df406781770b16 0x1eec3da898d0f66 0x13e403480a90f5a 0x25c2b2802f09ea) (w 0x226a034c4f10102 0x1ecc3be87c508d6 0x6ec2b2800b0f76 0x72c278809700d2)) (q (w 0x73443e40698102 0x72c0dd8296812f 0x33e2c582aa8153 0x2bfc20a8b1b0446) (w 0x1f1c4c687b10f66 0x159400584f90f76 0x2a627a80a909e2 0x7ac04383390145))) (q (q (w 0x2efc10c800903da 0x99402b863b01fe 0x6c447f89870bbe 0x72c27a84f91a06) (w 0x3ec27880130a36 0xfc1848a128147 0x9942f4828d0c1e 0x28c07d84f9080e)) (q (w 0xbc04080690152 0x8ec589403f803e 0x40661287c081ff 0x312c193810d8f66) (w 0x28c293875b1992 0x20403480a90026 0x13d400f84f1005e 0xe9c10c410f89f2)))))) (q (q (q (q (q (w 0x1eec087823b01fe 0x28c29381d704ca 0x20405484f10026 0x45e017801f00d2) (w 0x2407f810f0f75 0x4c08b8c5b007e 0x2a4051852709e2 0x7c017808100d2)) (q (w 0x44c08885f8807f 0xe94004809101aa 0x316c0f889991186 0x177c2ee813d0c82) (w 0x29e459989c30b3a 0x3ec0518527007e 0x20403480a90026 0x13c427a84f9005e))) (q (q (w 0xbea00fc01f0396 0x1bc40ae402f8016 0x1a655e8518807f 0x14a42ed824f11fd) (w 0x2e3a040c5cb0a36 0x1ae2051c42510c2 0x211a054c39d06f6 0x232a06ac8170f92)) (q (w 0x206a07dc795057a 0x129c12787af09e2 0x4b4003800b0566 0x140b28cfb02d2) (w 0x4460e487d0821f 0x5a208bc3050f85 0x320a08cc2cd05a6 0x59467d8565021e)))) (q (q (q (w 0x2aaa087c23b0232 0x260c3df4119847e 0x222c317895d1422 0x17e408d851909de) (w 0xada08dc2b90016 0x356c07a88f70196 0x29c23e80db023a 0x348c3e0811b1912)) (q (w 0x320c6c680050116 0x1f1c0fc81d3129e 0x1d044d8411b85aa 0x17b408d8794827b) (w 0x4660b2810f0232 0x30aa08dc00b0279 0x2d4a08cc23b0232 0x2409ec0870066))) (q (q (w 0xb4c57a823b1212 0x4660b2810f0232 0x2c3ca816913d5 0x240c3b641558f66) (w 0x1f1c25687c118c2 0x1ecc5d8879511ce 0x157c0518b2c82ef 0xbcc14681688147)) (q (w 0x65e005865b0d42 0x1e5402d87b30592 0x66e47387c71762 0x16c3d982c91129) (w 0x6e63e287c70f2a 0x162c1118d2302ad 0x1a8431a82f105e6 0x72e3b6865b1206))))) (q (q (q (q (w 0x1e543d982c90016 0x1f0c43181770f8e 0x239c5d8819b0372 0x5da0cdc05b095a) (w 0x2c17682c90396 0x1e5447387c7095a 0x2ab20bbc8631762 0x1b5c69541b98a1e)) (q (w 0x196c50882050e7a 0x6e43d882c5197e 0x131c3dc84ad0016 0x2ec43ca88e70f8e) (w 0x5de0bb87b310c6 0x13cc3da819d0129 0x243450885f10e0a 0x218c19281770f82))) (q (q (w 0x131c3dc84ad0016 0x1ed20bbc8e70f8e 0x2c27989650222 0x28144d887b10572) (w 0x284439e86590dae 0x1efc410865b0cde 0x131c3dc84ad0016 0x5dc3e18bb10f2a)) (q (w 0x239c3e387c10336 0x2e6c34d899a8223 0x2f20cec2c5197e 0x1d0c2ea40bd84b2) (w 0x7943178b170a36 0x191c43382b90b16 0x1c7425687c51302 0x284436b8a050f62)))) (q (q (q (w 0x1ee432d873d0f86 0x13cc3378659098e 0x5dc47387c70016 0x6e60888bb10f2a) (w 0x88c2a581e30925 0xc0459583f5087e 0x143c28587b70406 0xb243d984f1051e)) (q (w 0x13cc3da84ad0572 0x1b5c45686d10e1a 0x1ee432d87c31422 0x239c3e3800b098e) (w 0x2ec43ca819b02ee 0x176c1278c34839b 0xd4458b85870a36 0x1c744f18493023e))) (q (q (w 0x284436b8a050f62 0x19bc32c84c70f72 0x162c3e18bb10f2a 0x1cf40dc81cd0c6a) (w 0x5dc00581110cb6 0x12b447387c70f82 0x1f0c26387b90e86 0x22543e1411182ee)) (q (w 0x5dc05187c5095a 0x6e647387c70222 0x1df463683f510e1 0xb243d98931031e) (w 0x1f144c081b90572 0x5dc3e181110146 0x131c3dc819b0f5e 0x2ec43ca88e70f8e))))))))) (q (q (q (q (q (q (q (q (w 0x219c2c589b68147 0x12b400585170223 0x239c3e280a30f8e 0xae432341778f86) (w 0x66e3e2800b0602 0x4443d68c7712fd 0x5dc0cd82230482 0x28c3de84ad0016)) (q (w 0x1f0c3e288e70f8e 0x5a44b541118f5e 0x5de3ca800b0f66 0x2c0bb81110301) (w 0x28c3e38bb1095a 0x4463e188e71302 0x2c2a6865b112d 0x6060c78aac82ef))) (q (q (w 0x66e3d982c90c8d 0x4440bb87c10302 0x2c3d780bd0f62 0x1f1c26387b9095a) (w 0x28c3de8bb10f2a 0x1f0c47389810f8a 0x2f402d819a817b 0x1f1c256800b0f8a)) (q (w 0x1f0c5d8879511ce 0x1ecc1648197017b 0x1f1c5d8879500b6 0x2924249411191ce) (w 0x1eb41fa822b05d6 0x162c51880850f6e 0x18cc31a87bf0be2 0x1a1c29482c918c2)))) (q (q (q (w 0x22b436e8a050f62 0x196432d873d0f86 0x1ef43e0800b0cde 0x124c1a88582810b) (w 0x162c51887b707ea 0x18cc31a87bf0be2 0x1cf445686dd1362 0x5de00587c10cb6)) (q (w 0x1edc101883b1ae5 0x69c27887af0016 0xa3c349837f0f5a 0x1ecc29481770572) (w 0x2f408887af010a 0x1b7450287b1095a 0x196c39e87c3115a 0x19bc32c84c70f72))) (q (q (w 0x1ef447387c70016 0x2165d887950146 0x1edc6b982af173d 0x15e42f881c91462) (w 0x1efc410894d121a 0x1ec40bb82b9010a 0x1964382871d140a 0x19bc50886dd0e7a)) (q (w 0x2c3e088ad0cb6 0x1f1c26387b9095a 0x1f0c5d8879511ce 0x2f405187bd0a52) (w 0xfd42798094810b 0x12b427887b90f6e 0x364205ec7c3098e 0x21405e80a30a52))))) (q (q (q (q (w 0x1ec43a1819c810b 0x131c3dc84ad010a 0x2ec43ca88e70f8e 0x21608887af0f86) (w 0x190a05ec5271511 0x1cb4088c51b169e 0x16d427985830a96 0xc2c1c98387017a)) (q (w 0x2143de84c70016 0x2f605184f10f6e 0x1cb4103854b0221 0x2f44dc84f30c4a) (w 0x1edc04287bd0016 0x1eca05ec0a309e2 0x44615c82c91262 0x2f400585f11976))) (q (q (w 0x1e543e384ad0a1e 0x2ea205ec8e71762 0x1ec4162820517f2 0x1ec1a887ad1772) (w 0xe743ae87bf00ea 0xec41f086ed1826 0x18d20bbc7950016 0x1e544db858b0222)) (q (w 0x190c361872d02ee 0x1edc005865b0e7a 0x21405e87b5002a 0x239c3e380a30f7a) (w 0x12b45d884c70f72 0x4462938206817b 0x2f628784f30179 0xb2a0bbc7110f61)))) (q (q (q (w 0x15c429185510ce2 0x1ed400a87b70d3a 0x1ecc02d87af0b96 0x6943d684f30592) (w 0xc343df82c50f62 0x17c4214890d0c66 0x2ec43ca84c7095a 0x196c39e80a30f7a)) (q (w 0x1f1c3e086430df6 0x21405e800b11ce 0x2142638192802b 0x1f1428d84048303) (w 0x69c0c9c9490a72 0x89c4af419784e6 0x65c3d7817719fe 0x1e5426387b903fe))) (q (q (w 0x1bec05187bd1762 0x239c3e387c10c86 0x21400a80bd0016 0x694113830c82ef) (w 0x32020cbc7110f62 0x1d741da835b0176 0x104c0e083a10746 0x694451830d00ea)) (q (w 0x12c4e540bb8016 0x32fc10288cb092e 0x6a405d87b1058a 0x1ebc0c9819f0346) (w 0x1cb40bb87ad032e 0x6043db84f30f6a 0x1e5426387b9095a 0x22b436e86c51762)))))) (q (q (q (q (q (w 0x19bc32c80a30f7a 0x1f1c3e086430df6 0x21405e800b11ce 0x2140518111002a) (w 0x153435e4015802a 0x21665688628097 0x14cc1a8851b162d 0x28e36186fb073a)) (q (w 0x1d9a05dc8250f59 0x2f63b0876f0f92 0x4463ae83bf0f81 0x1ecc3ca87490f61) (w 0x7d463187c282ef 0x1b3421f418183e2 0x2f3c26f87948327 0x1ee400c82e6832f))) (q (q (w 0x2f3c2658181032e 0x2f3c26587b8832f 0x47c15a87b08337 0x7a40cd800b1ae6) (w 0x65c0f88bcf095a 0x60627887b70302 0x65e18b851d1471 0x161a0cdc18f11d5)) (q (w 0xd443e181c90e16 0xfd45e482a5049e 0xaf407d849707da 0x1ec43d98b9b024a) (w 0x1b5434a84ad0f2a 0x35cc08f8db081f7 0x2c3e183f5012a 0x68e6738292833b)))) (q (q (q (w 0x7ec2fc81ed18c6 0x7a40d141a58172 0x1ca0d1c18103e2 0x68c0d24073926a) (w 0x12b427784f3033a 0x1edc642850f0a1a 0x161c5e4419d89e2 0x7ec45681ed0dba)) (q (w 0x2dc05c804f0c5e 0x49415e82f10446 0x1e543d9819d0f62 0x137c25684ef09e6) (w 0x3214005850f0a1a 0x233a027c76b0d42 0x1e543d880fb0d42 0x1ab4149419d8f66))) (q (q (w 0x68e16a80730502 0x68c07281e917a9 0x1edc3ae819d05aa 0x13bc27884f30446) (w 0x142c28784d709be 0xaca0d1c04f190a 0x54608e8a6d02a2 0x1eb409f86a112c1)) (q (w 0x40c3d78c8d04f2 0x24d4039824f0502 0x1ecc005815101ce 0x1ce3ae859f05aa) (w 0x1cc3d880fb1705 0x13cc3db87950f66 0x143c26b84ef09e2 0x167c642800b0a16))))) (q (q (q (q (w 0x13e0d184df009e 0x1ec407d86a10c6d 0x52039c7950f66 0x1b8408040fb806e) (w 0xd43ae819d0446 0x321426f84f3006e 0x239c27887b7009e 0x3ec2cf413f8f66)) (q (w 0x24ac14940fb89be 0xf043c241519886 0x93c0a8828d19ce 0x13c416a8d9d03b2) (w 0x4fc642850b09de 0x13cc0278015069a 0x67653887ac82a3 0x3ec09f82d51212))) (q (q (w 0x54400480370eba 0x1ecc0278015006a 0x1ef404289a8806b 0x1f140fa804b0c7a) (w 0xc0460784a3077e 0x1eb43ae87c1051e 0x23f4584893305b6 0x2c3db87b90f6a)) (q (w 0x13bc27884f3006a 0x60414a40358a1e 0x143c02d82db0602 0x36c43d8404b806a) (w 0x2546b9811f024a 0x1edc3ca87c307ea 0x12b427784f109e6 0x13bc3dc800b09be)))) (q (q (q (w 0x186c02881fc809f 0x13cc2ce8db103b6 0x2a22028c2d509de 0x221438285f100fe) (w 0x1443df83591422 0x135c230807305aa 0x1ee426f81690016 0x1ed427887b709de)) (q (w 0x13cc02580350efa 0x149c095807280a3 0x24ac6cc85630522 0x1edc00a80510f8a) (w 0x135c27784f30f72 0xd402581690a16 0xd6278804f09be 0x2102025c8410f6d))) (q (q (w 0x139a027c8ad0dba 0x2e2c3d840519912 0x1ce3ca87b30b3e 0x1ca03fc46110c9) (w 0x2c0e740859b8a 0x1e543d882bd01f7 0x2143e087b30456 0xe8c21b827a824b)) (q (w 0x67c0d880750f5e 0x126411d8219043a 0x1b74362886306b2 0x4ae3378693115a) (w 0xba40cf823b0431 0x1ed43db812b0376 0x1be4042807309e6 0x26bc0e4800b0ea2))))))) (q (q (q (q (q (q (w 0x1ec415e87b9197e 0x4943d687b30f2a 0x21627884ef006a 0x24e40b480831ab5) (w 0x1624294808105e6 0x380c24c87af06a2 0x2143e1884107ea 0x1aac38f81c90f5a)) (q (w 0x1d444d781250dba 0x1edc27988ad0cde 0xaf43dc8cbf0016 0x1cc3d987950f62) (w 0x13a039c4f109de 0x1edc277800b09e6 0xd40cd404f89e2 0xa9c2ab84988103))) (q (q (w 0x80c1ef86990db2 0xfd402d800b0102 0x20612c84f10f6e 0x20428d8b490785) (w 0x13bc3dc800b009e 0x1ec43e184f10f6e 0x9e2027c05b0f5e 0x80c21f86d30d26)) (q (w 0x13bc3dc83f50016 0x1ec412c84f10f6e 0x16c01a819b0f5e 0x32fc027872d0f86) (w 0x1cc27787b90f62 0x13e27984f10f6e 0x29e4300819b0529 0x1cc02d8035009e)))) (q (q (q (w 0xd44e187be809f 0x16543d64073809e 0xe0c187899d0103 0x2ecc178408595c6) (w 0xa6c12a88ff0f5a 0x131420d8d75049e 0x19143de86df010a 0xa7c09480470a3a)) (q (w 0xd644f288410a56 0x1c7435580730ade 0x189c3b6866f0e0a 0x13c0a1800b09fa) (w 0x1ee41fa84f30f6a 0x16c3d987c309de 0x1df407580e901ce 0x1b7436284f10f6e))) (q (q (w 0xc342958b2480e7 0x29e46fa89c30c0e 0x10fc3e2830f0e5a 0x22b403986d100ca) (w 0x1ebc3be87c307ea 0xd427784f30f72 0x13c00584f10f6e 0x17c432587c480cb)) (q (w 0x1edc3be8a790376 0xd4032800b09e2 0x1e34264884e80cb 0x1e24264883680e7) (w 0x32743d68073133a 0x1a4c437827b033e 0x19bc3a8858b0e0a 0x17c463786410eda))))) (q (q (q (q (w 0x29e40dd89c305be 0x363c005803509de 0x13c27887b700ca 0x2c2a98a2680e7) (w 0x13c43db80651b1e 0x13a032c7b100e6 0x7ec0b140738efe 0x6aa042c60b01be)) (q (w 0x23242a3412591b2 0x1d7c1d88347024a 0x1eb428c833d181e 0x44c08a80af061a) (w 0x2f2c0b18057154a 0x7d40fd8c6f02be 0x7bc5008df51386 0x1cc00584f109e6))) (q (q (w 0x60c32080850c0a 0x18fc277804f00ca 0x26c1784073806a 0x31646098418810b) (w 0x13c16f80728137 0x47c36b884080e7 0x270c0fd815f0eda 0x1edc27986411a7a)) (q (w 0xd403984ef09e2 0xb7c02780650306 0x1cb4352404f809e 0x1baa032c7b90f86) (w 0xae46bc40738ebe 0x45639682c28227 0x16da095c7c10f8a 0x177c3d1413f9986)))) (q (q (q (w 0x10cc24c41518562 0x1db44428a270dae 0x1ee43e287af06b2 0x6063df87b70016) (w 0x128412782630f25 0x6020cdc035009e 0x13bc278857d1a7a 0x31bc53c85f109b6)) (q (w 0x12841278b391b52 0xb543208d6d023e 0xd60cd804f006a 0x12e3b686d70095) (w 0x20cc4268b9f108d 0x16da027c82710a6 0x2c412641818456 0x7b4673419b83e6))) (q (q (w 0x172c59741a383ee 0xde41c08576834b 0x70619180128373 0x21f4024831b12f5) (w 0x6e419a83f907e6 0x279428e8cb70746 0x265c361835918b2 0x6e645686dd0c86)) (q (w 0x736422843504f5 0x31620e7c48d0925 0xb743de41d98d8a 0x25fc3b041e3877e) (w 0xec444e41e58ede 0x152c0b28bb10a32 0x78c0f24227890a 0x13cc63787b7181e)))))) (q (q (q (q (q (w 0x89c2b184f1051a 0x1d7c664859f12e2 0xcc4ca41e58f82 0xef40ba8888844f) (w 0x90602d87b282eb 0x472126c05b0ac9 0x7a44ac4271883a 0xa0602d8cc884e7)) (q (w 0x1dc20efc98103bd 0x1ee214fc76f173e 0xa963db87bd0af6 0xad41a8811f0789) (w 0x334c3ae42a78b12 0x6760ce875c855f 0x13cc009805b052d 0xa040ce82408567))) (q (q (w 0x267c10f419d89e6 0x2c0ce808f035e 0x23e27982810482 0xacc0d789851b0d) (w 0xa340cec08f0112 0xace27984628503 0x20cc15c81db054d 0x2a7c0278853104e)) (q (w 0x1b74294824f1152 0x1c7433786ab12ee 0x98c02d800b1422 0x936279824c809f) (w 0xeba027c04f0f59 0xc2c1b982b30042 0xf4c6c18d910492 0x16c1318529009e)))) (q (q (q (w 0x22427b80030482 0x6740478281049a 0x7bc0fc82b08043 0xcc2027c24902de) (w 0x13c120816f8016 0x9343d68021011e 0x157c0b740218502 0x904126802116fa)) (q (w 0x863d68281033a 0x840d7823b043d 0x1f1a010c08f0112 0x2263d8804f966a) (w 0x1ec2047c6d10875 0x88c6f7416f9442 0x9c20cec2f705e6 0x344275424d8846))) (q (q (w 0x9c613189dd1a4e 0x236001808d1781 0x6ac3fc8a710ecd 0x2c32186c3181e) (w 0x6bc0e9890a8503 0x76c3598dfe854f 0x1b2159c59910ea 0xa344c0406d8016)) (q (w 0x2c6c2d78414856f 0x2c55b42bd95fe 0x1f1c55787c08587 0xb2e59b87c0858b) (w 0x1bcc2fa851f1679 0xd6c1ac864d06a6 0xb6e03a83a085af 0x2d942e787270bf9))))) (q (q (q (q (w 0x163412885791846 0x19bc32c8cf1132e 0x94600c82bf1022 0x279200cc019174d) (w 0xb7600584b707de 0x222425783b70d69 0x234c1d9839b13c2 0x89454642e7915a)) (q (w 0xbae230847e844b 0xbe610e83ab0b11 0x11920b8c1711a7d 0x118444d42fb885a) (w 0x51c0a2831c8637 0x51e46c8c56828b 0x241a190c653121d 0x35d2192c4af0962))) (q (q (w 0x17844d6432784b2 0x22243dd432b883e 0xf2c3dd432f8016 0x59400587b70efa) (w 0xa3c54b84ad19da 0x16c62181ef10e6 0x64c24a433185a2 0x377c01c83b9061e)) (q (w 0x64e26584ad023e 0x1c8c1dc86d10e69 0x93c00285d90072 0xfd40c9891318ba) (w 0x64426582030f72 0x187c14783310312 0x33b42f88a9710e6 0x1f0c62188c703de)))) (q (q (q (w 0xe6168805b0f6e 0x16c46386010529 0xc0435682948323 0x140a0c9c2d100b6) (w 0x1eec44684591142 0x12b431e85f10f8a 0x684475828f03ea 0xb443db8301155a)) (q (w 0x36a44464331806a 0x1cfc22c84ad10fe 0x59401a87b70f76 0xcf614783310316) (w 0x128c3ae8b610f81 0x2d5c2c587bb08b2 0x1edc19e85f117d6 0x1fb43d6803505a2))) (q (q (w 0x1f14198818b02ca 0x2acc0594331851e 0x2d646ef8917007a 0x318c0fd84ad05fe) (w 0x34f40a681950016 0x59401a89d5052a 0xcc40c882b10326 0xf602d82d10072)) (q (w 0x1e5406b81c7066d 0x1f04084810b1416 0x1bbc374866512ae 0x113c282877d0f6a) (w 0x13dc3ab83330c4a 0x184401e84cd09a2 0x14b4631858b095a 0x2154293814d0406)))))))) (q (q (q (q (q (w 0x34f419585b90c02 0x5944ea8295196a 0xcc40c882b10326 0x1eec02d82d10072) (w 0x27843dd4039806a 0x1dcc03d80d4807b 0x1ee206ac3990fbe 0x174c5f240d78a76)) (q (w 0x105a084c3ed0a36 0x14942b4410b8a4a 0xb0412a82a2829b 0x64e1f6808e8323) (w 0x2cf20cac72d0739 0x265c2bb89e50c52 0x71e1ac800b0c86 0x1f0a14acb750f85))) (q (q (w 0x40445742c1803e 0x14217fc7b305a3 0x2714183830918d2 0x318431988630be2) (w 0xb24445865b0e7a 0x1f0401a84ef0f8e 0x121400587950f66 0x1462f6859f02d2)) (q (w 0x2112195c8990de9 0x1cf4582855508ba 0x222c164865b0d42 0x1f043e280350f8e) (w 0x13c43db87950f66 0x14602885ed0016 0xbc2198c5551089 0x72a178c6b516ca)))) (q (q (q (w 0xd43e3888b0592 0x17b4028800b0f2a 0x1ecc6be80518f66 0x30ac16741cb806a) (w 0xe416a863d03ea 0x1bda167c035003e 0x3322087c4fd021e 0x43c14783378232)) (q (w 0x4c2b2410f89fa 0x4c40b5433d89fa 0xcf6009833d0683 0x1bda087c4fd021e) (w 0x13f41a0434d8916 0xcf627e833c8683 0xa341a7c3411685 0x3324098832886b7))) (q (q (w 0x643d8413189fa 0x88c00cc7b30f8e 0xd3c147810f06db 0x72416d821c86e3) (w 0x281c0e282511552 0x12fc25e82c514e6 0x105436285010966 0x18443e08821115a)) (q (w 0xdc4005801f0f6e 0x1f1c1ad87af0f7e 0xa3c3d9810f0f62 0x360a128c33d069e) (w 0x724611824f14ee 0x9441d685270646 0xd6c3d987c70f62 0xd3c098828f021e))))) (q (w 0x2d2087c371067a 0x502098c51902a6 0x74c0f581ed1796 0x14427081310a1a) (w 0x8742428165051e 0x14340f5849e8263 0x15382ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(5,63),(8,123624987840968476690931730),(9,15033811097),(10,15101305032),(11,846849518089030855946956030024),(12,138551351525424),(15,1990871),(16,963884132261617799),(23,9298276029017135185952),(26,2072801),(28,139102583791803),(30,1008856899971956768),(31,544759510679549847462585991314),(32,9298276038911934242894),(34,96720965439677298989580320),(35,1824007880823758854),(37,8929278093849358090266),(38,73450582465323217091780786),(39,1441290423586218016),(40,133603548954657),(43,981886983751221391),(44,9298280512273448853643),(45,1581239),(50,103372086837130244748140566),(52,4787230566592869173743951543910560),(54,9298239982623768567840),(57,8855301925678038245408),(62,1441214007528095791),(63,8356949506672030891834229574074393),(64,1040455772025577518),(66,96716463925156080678739983),(68,1441290431706439712),(70,8486434621845811880075),(71,1932092624492707862),(73,113261375783055),(74,1053962173397303378),(75,109411734719758510718410799),(76,102816619585650),(77,100954271465316759145930766),(81,128457038772199984766509126),(84,6774587279018832520536411041497158),(93,96722736381093846073065504),(94,38219483505848382429570116017480400910),(95,7464550728467797665528642026471471),(96,824254950485975175),(103,927838287577227345),(105,1058470171877425327),(106,39881505278410015833158796054064660527),(107,104580717454789898616406075),(112,5111746641952147926150275731554366),(113,106115422896288),(114,534854175943384603354314457224),(124,1058472368484516015),(125,4362567728),(126,102816082608267),(127,129204361502859),(128,131951059542065),(132,97863179329587),(133,1094503917570891946),(134,131954281414705),(135,9298280543063196311585),(136,131951059673167),(137,12684107808),(138,108207347285591268805853271),(139,6936818041062914310258),(140,102816082436129),(141,563012083009683516),(146,579425459663930040273724751886),(149,108208011521560239305146455),(152,338961617317708632307107954941031355629601),(153,72845861093901949281116299),(154,120409073991837),(155,8265105228604384698515),(156,986391134678147211),(158,53199193144131744341041287),(159,34156139261156903927382064),(162,114852565094406978030247963),(163,3948013103325702045758),(166,8966198612941665493192),(168,606664070164329536047505957034),(169,8301976179510200188961),(170,1441257444345053309),(171,85771571175457),(179,97317249286177),(180,105563586494497),(181,85772108308513),(182,128657490829387),(183,102258608324634),(184,3579078221850571423773),(186,3579064710501731868689),(187,864793393505894432),(188,8670987648019868377226),(192,13577312604387119996975),(200,11585073224685896048666),(201,1932160244524965910),(202,100953792367884799845195850),(203,886401642377635721902182555727),(205,594274090083949449775426945160),(206,96722773198062031714369568),(208,106115422748817),(209,133603213631629),(210,9298280541962477576307),(213,827014676889565655717609332750),(214,10847144907794660253719),(220,284758551601755814940188852238),(221,139104933011676),(224,8486511180290295414937),(227,37783175096033157212422223),(229,133605763842204),(230,767559398200293732505983836198),(231,12766205369170430484562),(232,1053963823471026382),(236,15827788350436072349710),(238,1085496717980942542),(239,13873086586890558005361),(241,4665404853169548569320792720023566),(242,616566683710343768249656008737),(256,9298239982624977420440),(257,117659959230487),(258,702611573675876394),(259,134156727894237),(260,127556637737062),(262,5111746645579884840904463313723472),(267,6494042137350181625991),(269,96718677764131256539545629),(274,292768063793995808),(275,65288156192370657376477319),(278,5111746645579884876944257462796368),(282,508942496181780497),(283,4132304886632685043728),(288,1499200),(294,7859263322892843270280),(303,11806479192865823432736),(309,133055068422323),(310,927844338716770319),(311,921139219441970303187357958226),(312,8966135553199758074039),(313,936842740469186696),(320,38884584370724171427332375564857499680),(321,132506252222621),(322,113259563843727),(324,1053962173599563979),(325,6493974575108494336139),(330,842266599142613106),(334,37783101309053563839307835),(335,7505070978808051422927532427984912),(336,1414163272303001642),(337,1414163272303001626),(338,111834272426527470155358258),(339,1085470326815842439),(341,1062962773569052753),(343,83572547919905),(345,328071252490251885642381026339415727235227),(347,1135007721679921267),(350,309519165554831899202626740256),(352,1761394),(353,4169432579004432777248),(354,9298239935891034996798),(357,594269251908491981723906867217),(359,1139544862452310198),(360,1080969473349394464),(363,170160293181939749342874843868129730379782),(366,4612167953621134778447),(368,69520835506151446830776454),(369,53332488618016),(371,123314012678913476434067481),(372,108208011521560239842902054),(373,12618117929805699014681),(376,6490650873007659472906575594094644),(378,109417084915129649931706447),(380,8670987641970541060266),(381,74055451198996003905839258),(382,12323366372182095224911),(383,131954281414688),(385,109412398870107956041179215),(386,8965964399368870273158),(393,75264561580639609889235120),(397,626464155262985138447147335705),(398,14020088512500852293692),(399,770207349662416943),(400,1896078669001449494),(401,1035927981665935530),(402,1747449987975569480),(403,4280162584141901553719),(404,85771571437601),(405,74962256293718162516091086),(407,123151208546336),(408,544997683224977470),(411,1008911882198048801),(412,67707963330606158870315041),(415,8560329705974532849870),(416,106113073422369),(418,1135044011537080521),(421,12618608887587232473170),(422,1008912429940408353),(425,27506161805062804009533446),(431,106114617442446),(432,7261672156419722481872720093634607),(433,436884901674221593),(435,1062978718434410635),(436,4243233078742872473638),(437,1058470171944280203),(438,138551351525553),(443,100953792367884799778045966),(446,134700376170642),(458,8707705472689995227281),(466,119860794843279),(470,75264598474125005643235473),(481,111829881506892948957519927),(482,12765664862997775466522),(483,707145415577936006),(484,111225787599529899735916561),(488,1121529914053157089),(492,129207784415407),(498,827014676889565655726065057806),(501,1099011914909302966),(504,34759827421229969580310534),(507,73148535446330700582928529),(509,139103993290929),(510,56831271426894235342291427456484769871),(512,68009751991577410062631048),(514,9187577560622870315190),(518,8523413693231168676015),(519,138548934877277),(522,563009333223759931),(523,129207784317098),(528,131955220553809),(531,133605831155925),(562,8744747586220979339412),(564,1121528814138876080),(568,8855301932278463569979),(569,4464548965584940433470),(570,4482848325663525781442146834940040),(571,37783396483980339681173563),(579,9335174019114981859481),(581,12953297041),(593,131951059410991),(597,1094477526070321287),(609,102816619356307),(615,8301971678659351879825),(616,139103053766856),(617,4169401058206027333664),(624,96768768565387),(625,508942496047685664),(626,76171292793735102547345456),(628,1040428282691068039),(629,133603213631642),(650,41875611032558429487893729508654841882),(666,1085495065357705382),(684,4132543606551738744881),(686,891425031574052344718489616454),(690,123158188458017),(696,108202698242195238399959087),(697,856725236946835943950941651035),(698,102816082436235),(704,130305953980587),(711,842273747377643659),(713,1040455772226838663),(719,105563586428961),(728,36574175444400737622671392),(732,1139547611231699154),(733,827016488875797518287096037440),(740,8966176069101917806726),(757,1040455771018903687),(758,123158188490785),(764,936852637080494216),(777,309521583996834510408291835966),(791,995415378242396298),(796,132506721837198),(801,3473470),(804,216055242899462),(807,224851335921670),(808,27447951400),(809,3449143),(811,108203104088588605979025455),(812,3547451),(813,3383358),(814,9335174029561080512725),(815,1032515441575152628765896966170),(816,11142342363015744405542),(817,3547409),(819,1693419987324903511),(821,3318049),(822,3350817),(823,3539006),(824,3187043),(825,3187015),(827,3186983),(829,8855419057754814152787),(830,12987624843750588809241),(831,12766061192959392145434),(833,2482238),(835,3547439),(836,9187564044322335940742),(837,1441220604597854256),(838,4243021385370123419674),(839,12765664863547799822362),(841,3547447),(843,3416379),(846,108202661326189092844003375),(847,76171182126839190647062684),(849,129207784399023),(851,79171347423311),(852,8929205980172441542718),(853,3547457),(855,195168951697480),(856,222656742391880),(858,224306009833544),(859,1824024375511933004),(861,6774919088359793276237139554197518),(863,35737282224145),(864,11142698173774585741350),(865,3481935),(866,3514703),(867,186372858675272),(868,1396218146784206886),(869,1089977225246589088),(871,3449175),(872,3514711),(875,3416411),(877,8707921672962785812686),(878,3514715),(882,132503769145519),(883,1950094376000938016),(886,32342566113845914806902846),(890,8560329705974331482318),(892,3449191),(893,3481959),(894,65288746488181016082055303),(896,932341339932188806),(898,3416427),(899,12323339334091253866566),(900,53330676506653),(903,6774904233079321851707929249054767),(904,1094443435035156509),(906,1040427732666998930),(907,8670987648019867975723),(909,8080516174183870578843),(910,3416435),(911,3449203),(912,103366643802266),(916,6457081085311338004614),(918,126457662332999),(920,8301998709604642725911),(921,1589839392301080608),(923,129204361502862),(925,126455515504777),(931,1715924790516842576),(934,127558851780647),(935,563013732344234046),(936,3440702),(937,1932092074401251350),(938,2809918),(941,1085496717443973295),(943,1080969473349263407),(948,117657945514073),(949,413),(950,416),(954,1581110),(960,353),(968,563003285641371677),(976,8965964399369407144070),(979,123155772473377),(981,9298276025712023183453),(998,62870636662092568835793031),(999,1080959577744744497),(1000,3984978655114472964138),(1001,911196412064140109638250856502),(1003,12987070831177367224352),(1006,66496823744058005826723980),(1014,12953542831),(1016,1121528813870080175),(1032,4612208498113751007292),(1033,1085463728604979342),(1036,56825417187140972361957516),(1040,131957099831405),(1042,96722736381154319414050848),(1045,106114617442461),(1046,1040445325121503367),(1054,2940990),(1055,67706930240855147390500897),(1056,104581012674759272432328730),(1058,66527433523262),(1060,8523413693231168536710),(1061,1695834),(1064,1837521980254511180),(1068,132504104468637),(1069,544997684231733310),(1070,14026924169),(1073,16309346410),(1075,4612231017211466842174),(1079,3449209),(1083,71333707672649395509747776),(1085,8597218681173656813710),(1086,13355924648408021327914),(1088,13872496542763753201752),(1089,16980517040),(1090,66528238829630),(1091,2891838),(1092,436897547735777312),(1093,8389369885),(1096,1080981022584717456),(1097,1040455772226904243),(1098,563016481593065532),(1101,76472675203001665288912928),(1102,508963937866727472),(1105,1058448728514674830),(1107,7084252354570109820987),(1109,309521583996816496009513918526),(1110,3506238),(1111,12885295136),(1112,129204092354606),(1113,1085497267669303457),(1114,11142315338119512449038),(1116,4464548962835691454496),(1117,1094477525801844870),(1118,14020088512500382261301),(1119,109962371203209),(1121,1062978716488294539),(1122,132506923163787),(1123,16980541611),(1127,11806208973588706598929),(1128,103914385932352),(1129,3514721),(1133,360331405597065230),(1134,517946396431958042),(1136,102814874558598),(1138,15503081578),(1140,15906381984),(1142,1040432131049119914),(1143,1135043460707270770),(1144,139104463233217),(1146,1058449279075877039),(1149,65289410557456870878118033),(1150,139101174358176),(1152,136354474958935),(1153,3416445),(1156,103366643802259),(1158,4612208498113751253054),(1159,1396179110363324438),(1160,65893393987035604089716874),(1166,8855085730906832879664),(1168,94018647244934),(1169,76171182140358783877128334),(1170,3383631),(1171,129206173646989),(1172,53198639705774138227523718),(1173,1139547611231748312),(1174,12550643851),(1175,119854485659731),(1179,1044962120432017583),(1180,1040432130981970062),(1185,1085481871218172070),(1186,132505111224486),(1189,128650578813027),(1190,133056611278947),(1193,1117025214578606256),(1194,111225787599529898595065903),(1195,3481969),(1197,1135030266030686301),(1198,15772238013),(1201,1098993770350174322),(1202,1089974476467519658),(1203,102816082608270),(1204,1080921090542780464),(1207,129756332163184),(1209,8523413692131522830515),(1211,28724166703),(1212,12550815898),(1213,3099395317538511470598),(1214,896306371543924372040243961903),(1216,138555109056627),(1218,96218744406158),(1219,11745411214),(1221,132505379938511),(1222,138553499271261),(1227,3481963),(1228,12685009038),(1229,11585073225236054728730),(1232,139102986403949),(1233,35737819283488),(1235,6493974573458757107851),(1239,32989308600346),(1240,14020088508102268911676),(1243,9150670557827942711496),(1245,129204428857510),(1247,9298280542513307254996),(1248,136904768684149),(1249,139103993299101),(1250,9187577558973267247304),(1252,8486326530506415587462),(1254,132506252378321),(1256,1094477526070509718),(1257,1094477526070542490),(1259,109962371137673),(1260,133605831188693),(1261,138555110105305),(1263,563016481593032766),(1264,436899747295903776),(1265,414381199000584218),(1266,3948017612972844769342),(1268,127007620407462),(1271,1121528813870252208),(1272,123709622419609),(1273,132505110650929),(1278,62871522110311706454532236),(1280,139104395952285),(1283,737358),(1287,3800425643785434152982),(1288,3407934),(1293,9187577559523492823249),(1294,133606435250378),(1295,11585037196439035723823),(1296,32989308665882),(1299,34088551858198),(1301,8486339991271142645818),(1306,355825057190625294),(1307,1794144),(1311,1085494517279613073),(1312,8560329705974331457736),(1314,1121530463808970968),(1319,9298276039463033012434),(1322,1612416766616289350),(1323,73752592536779443454320793),(1324,1139544312226996437),(1327,136349643120727),(1329,100949475365906288218857546),(1330,100949475365900790123339790),(1333,79172421165135),(1336,35737282281489),(1337,4612194984014522073136),(1339,133605831123122),(1340,16980541660),(1341,66497229585940075653529739),(1344,26297235985448724523532298),(1348,9003105606939157643476),(1350,35738289045536),(1351,842273747645841542),(1353,136905372786896),(1354,1040432130444902538),(1356,9187573055923462873301),(1359,35738289143840),(1360,11745452090),(1361,76171182126839190646915119),(1362,792729753094414482),(1363,225331384385924658206408327174),(1365,106115422879904),(1366,132504104689824),(1368,111225787599529900205940815),(1370,75264524642109967228846280),(1373,66498742345056558871937164),(1377,106114617417881),(1379,139103053611165),(1389,132506990485680),(1390,1085495067505336465),(1393,1504253408134668358),(1394,846853145309220565352855535686),(1398,127008761258150),(1401,11806425149670295044143),(1402,846779546028187787),(1403,1058449279075721355),(1405,63475173277808086433841299),(1406,11806479219254303875113),(1407,562985691509030944),(1408,119857236893723),(1409,12618036865563303231567),(1411,129207784521915),(1415,13577366650333038239821),(1416,132506654998729),(1417,1058442681200550027),(1418,121510733349021),(1419,15772434634),(1421,436899746759032864),(1422,1044962122311057582),(1423,8929061901822569136274),(1424,1121528812595183792),(1427,12987070831177098764368),(1428,136903761952921),(1430,76171514204273961841959128),(1434,1441220604597854240),(1438,522480785270915134),(1440,842273746773524627),(1441,105563317608481),(1442,132502963167313),(1443,34760417753075723381891134),(1449,6493974576207536177288),(1454,132506923434129),(1458,1842034374364004401),(1459,16644243545),(1460,1121529913046376658),(1462,56825306493165181198278796),(1464,132505111371936),(1465,76471457997153916479946886),(1469,7140032177226189398194071995605024),(1472,1121523315976560841),(1474,12618090910408166268950),(1475,12618090910408166268998),(1482,136355549880537),(1488,1058448728716075162),(1490,563003285842886688),(1495,1747432393037717551),(1496,123709890822301),(1498,8486466157489234174016),(1500,72846451542859436610936974),(1501,72846377854976078946623630),(1502,132502896590990),(1505,133605830647955),(1509,8117414157133615882380),(1510,70427603630808318149271692),(1516,990879889489084564),(1518,96218677100583),(1522,124258908258418),(1523,3288653839),(1524,623997044361407791259610415304),(1527,1117025214578606255),(1529,8966135548799832473746),(1531,111829918476942290041921591),(1533,279249568330498086),(1534,1396179110363324454),(1539,1121528814205796553),(1540,9335174031210683621558),(1541,38386042742666413368365827767422861486),(1542,79170139185167),(1543,113259361722383),(1544,105560699969583),(1545,12322888959833724805134),(1547,4462669911485913097198725470716042),(1550,138553095626845),(1551,1135009371148263485),(1552,105563586043937),(1557,103366643810479),(1558,824256600088977543),(1560,534850549165912247018506551430),(1561,4464634536726975152160),(1563,109420848037343917704527946),(1569,1139543759182545066),(1570,1139547061341700271),(1571,136353803935833),(1572,139103993348271),(1573,1080977169931051089),(1574,1134992874514653275),(1578,4612231018310575874088),(1586,71032730812578761746538634),(1587,1058470170803527855),(1588,1135028616763613340),(1591,1843278),(1592,75264524642109967430238414),(1593,123709286932626),(1594,1761376),(1595,1085491219280551951),(1596,85770296369245),(1597,134154512908402),(1598,1040455770549117063),(1600,96217066512527),(1601,842269899086774417),(1602,1843290),(1603,360331405865500686),(1604,123709286916241),(1608,8633913964753821999162),(1610,132506923581615),(1612,1396207701423775799),(1613,14020088509751603241019),(1614,15906234534),(1615,12987016787981905813536),(1617,1396214295138066470),(1619,132506655137993),(1621,1121528814205984944),(1622,3948013103325701980174),(1624,134155586912370),(1626,139104932995265),(1628,132505379938449),(1630,5111783787408283668599256194359496),(1632,16108036313),(1634,15772475506),(1635,123154966519841),(1636,123158188392481),(1637,132506923434160),(1638,13208386729564038815782),(1643,68723839295520),(1644,981899631557959818),(1647,1794126),(1648,102815746990234),(1649,105561505357856),(1652,846779546565165170),(1654,106115489947808),(1659,1062952877964779659),(1661,869298093920878737),(1663,1099011913835569335),(1665,130307631538351),(1667,1824026575072108616),(1668,72540161344831921641349179),(1669,1837537373954220104),(1672,931042135330241528719900909616),(1674,797205857883873312),(1677,8523413693231168536719),(1679,824255500577259655),(1680,1121528813869990059),(1682,13577312602188029632529),(1683,8966135553199758000274),(1686,9187573055923462873297),(1687,4612122918723365797928),(1688,4612122911575868964893),(1698,105561505374267),(1703,129758144315567),(1704,15772238001),(1707,7674638256169058181262),(1712,481939041164967978),(1713,4612194960923368480800),(1720,139104933027954),(1721,4243165518152533000218),(1722,522480784197009458),(1723,129206375235754),(1724,4362567712),(1729,136905372631185),(1730,129206375235771),(1734,102816082436238),(1736,132506923581627),(1740,76473745663672971553325268),(1741,4280162589091381624882),(1743,131945757810735),(1762,16980517009),(1764,16711360566),(1766,1090000315057922230),(1769,8892267480221964443790),(1770,3579078220201102409754),(1772,7674566196924947480712),(1775,119857237680263),(1781,119859250946183),(1782,8892262976622337073294),(1785,66498779112442267255906444),(1786,16980222109),(1789,1139547611231772829),(1790,508942496181903392),(1793,517946946456313882),(1794,37783101309056311812931632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c03180d90011 0x2d4c019806f02a6 0xa3c0288d570a1a 0xd64426406382ca) (w 0xfb42a58499017e 0x3224301842f0c4a 0x31bc28683b1029e 0x7f20a7c11f07c2)) (q (w 0x1b5c0a78bcb1242 0x196c386828f0eda 0x1bc28684850016 0x20cc1158a72829f) (w 0x53c3fe88311072 0xcc03181310f5a 0xf84144892316a6 0xa3c0288d570762))) (q (q (w 0x7c27d800b02ca 0x4c04584fa803f 0x27143018c8880c7 0x4c61ee83e1143a) (w 0x154644805f1be5 0x20ca0a9c3d706de 0x53c00f87fd1bfa 0x7e44cc803b0f5a)) (q (w 0x4742938d2d03e2 0x37c1f58bd9007e 0xa3c08181cb125a 0x13c42798603051a) (w 0x144c288850d0016 0x1c001803509de 0x47c025401f8612 0x13c403380df02b6)))) (q (q (q (w 0x144c27984ef0a1a 0x3844aa87c68097 0x152c31285f10f7e 0x196c3e0870d017e) (w 0x13bc28883b10016 0x75410e40e1806a 0xa3c02580e10f5a 0x3820a7cc8907c2)) (q (w 0x8ec3d683e1048a 0x37c0f8816284a3 0x144c28680ab04a2 0x38404187ac84a3) (w 0x944147804b029e 0x8b2025c3e11912 0x31dc3d689991856 0x13c43da81ab00ea))) (q (q (w 0x13bc45686c50762 0x53e01a800b09e6 0x8744cc81ed02c5 0x8c1468102845b) (w 0xa26142885d023a 0x8b416dc70f0f59 0x1b140a780df0512 0x13c42958ab5115a)) (q (w 0xc2428683b10016 0x144c28884f31122 0x1b1416d433d89de 0x37c14488ad045a) (w 0x13bc19e8a990396 0x14341d8800b09e2 0xa3c28884f31122 0x26c1b042db8a26))))) (q (q (q (q (w 0x1d4445686f90d8a 0x26c3dc433d8f6e 0xcf4637434f8d8a 0x32ac607854b051a) (w 0x16643d683130b86 0x13c427782db0eb6 0x13cc44883b10016 0x14a436d828085b7)) (q (w 0x13bc1d884f109e6 0xcb40db85468503 0x14ac6a8836f0006 0x58c2cf8281156a) (w 0x13cc3d681f303e2 0x16f4289850d09de 0xa245de84f10b7e 0xa3c3128603085a))) (q (q (w 0xb6c2df81e9051a 0x13cc184830b1122 0xa06288851309e2 0x9b40cf82770f5d) (w 0x22b432986c50356 0x17bc5f9824f0ea2 0x2c27884f30dea 0x1ec2144c4ef0762)) (q (w 0xb6e3d987c70d16 0xa242ef82b10031 0x3362185cc6f006a 0x31cc1858d5100be) (w 0x7cc0f88bcb02be 0xa3c31281cb03d2 0x13bc279828d137e 0x1444289850d006a)))) (q (q (q (w 0x22b2185c2810446 0x9a4136833d869e 0x2c54485e90a7a 0x13bc27887b718de) (w 0x261a134cc7309e6 0x259400c426d833e 0x30c21a7c03504d2 0xd3c00280c90186)) (q (w 0x15a428985110762 0x167c0bb40c3868e 0x7c4061815f056a 0x1434147861f03d2) (w 0xf9c1c882230a26 0xa044e6830b068e 0x2472061c28d09e6 0x5de3d680c98ebe))) (q (q (w 0x1ce3d681e500e5 0x31f40d989bb0a55 0x30c147800b00e6 0xd428889bf139a) (w 0x5b41cf40738502 0x1d445686c503cb 0x2c0ea8367043a 0x2a82185cc6f09de)) (q (w 0x194c3e9827704b2 0x67c32d87510e1a 0xc2c048821f043a 0x5dc3e1800b09e6) (w 0x31bc1f3838f00e6 0xd144df854b139a 0xec401a800b09e6 0x30c14782810a22)))))) (q (q (q (q (q (w 0x2c0644073851a 0xa1410f40c998de 0x14f406487ad04d2 0x13cc2a5861f1512) (w 0xf441d884f109de 0x5de03a833c8193 0x13c43db800b09de 0xc2e5e5871484d3)) (q (w 0x151c134821d1332 0xec41838391065a 0x13cc0e585130a1a 0x7b4185434f89e2) (w 0x27a4134821d1332 0x14341d8834f061a 0xcb2134c1cb0a26 0x9a40db854713d2))) (q (q (w 0x236a134c4f109e6 0x9c10f87ad181e 0x2c2798547061e 0x303c19e430b98de) (w 0x9a418581b30f5a 0x13cc0398c6f0192 0xa041d8800b09de 0xa343db80c3051e)) (q (w 0x31cc5f9407389e2 0xb84191800503a6 0x1b140d58c0f0f5a 0x2c2778527115a) (w 0x3262798c6f09e2 0x1d7c05e81e301a9 0x32407c87ad181e 0x13c43db84f318de)))) (q (q (q (w 0x32f205ec3b1139a 0xa3403980bd068a 0xd414080c3051e 0x89c0de40738a22) (w 0x87c03a81aa817b 0x30e27884ef01f2 0x1d41d28b170355 0x3261d884f109de)) (q (w 0xec458b83510329 0x60206ac4f318de 0x1ecc3e387c11042 0x94406187ac8303) (w 0xa3c05e80d50302 0x14a463785130762 0xf745f489c5085a 0x1b1432d870d0a22))) (q (q (w 0x2c03983e1115a 0xa3427887b7006a 0x1bd428d86a8817b 0x13cc2f8861f0187) (w 0x1edc05e800b09de 0x304444e40d589e2 0x152c00587ad0f82 0x16cc64887f68303)) (q (w 0x1ecc60f87c1040a 0x72432d870d0f72 0x29c0c08737043a 0x25e408e8bd9015a) (w 0x104413580d1019a 0x354312842f0a96 0x14341d880350016 0x13bc03983e10a26))))) (q (q (q (q (w 0x13c4146828f0a22 0x1eb463e8008814f 0x14ac025825101c2 0x29c06d80df051e) (w 0xf5c1f080bd061a 0x2c4a025c07307ba 0x1b6c66c8c0b03ea 0xf5c1ee84f1162e)) (q (w 0x602056c4f309de 0x12c056853d07ee 0xc34053842d0c4a 0x13c4279828d051e) (w 0xf841eb83dd0762 0x12e28880bd00e6 0xb4c02b801f0281 0x10bc0ad81630806))) (q (q (w 0x4c4644860301be 0xa3c0e5815300de 0x13bc27980730096 0x7e28885130a1a) (w 0x7ac29e82190d3d 0x122c0d0830107d6 0x7c2898291048a 0xf744e28625006a)) (q (w 0x12e28884ef07c2 0xe7c57988770ff9 0x1c6438686ab124a 0xd400584ef017e) (w 0x8ac09f407398de 0x1ecc3e387c11042 0x7c40f588ed0f5a 0xec401a800b0572)))) (q (q (q (w 0x1aac16d40a780b6 0x16c01a80bf0e32 0x1ca411187ad0f82 0x15c0a08deb134e) (w 0x13bc0538bcb02be 0x7c289850d0762 0x152c1f083dd138a 0x72c03785110c4a)) (q (w 0x108c0b140a780b6 0x1bc05382d319fe 0x180c025805b0396 0x12e64485130a1a) (w 0x180c4e2810b1251 0x154186800300c2 0x12c0988cd9074a 0x13cc1f083dd07ae))) (q (q (w 0x7c288851309de 0x1edc19e87b48097 0x1d6c3d68c0f0016 0x12c1d884f31122) (w 0x53202ac4ef09e2 0xd1c02a8a89139a 0x144427884ef0c4a 0x1eb4607839e80ab)) (q (w 0x354411c86c506a2 0x13cc0e58301115a 0x18628983b10016 0x7cc66c805f02bd) (w 0x143427784f31aa2 0x1ac0af40a78a26 0x249a02fccd900be 0x18402f8abb03da))))))) (q (q (q (q (q (q (w 0x144c28684ef09e6 0x1eb46078c8680bf 0x7e41a88cd91186 0x13bc02f81f112ba) (w 0x13cc63783b10016 0xb4c16681ca80bf 0x13cc0ed815100c3 0x7c02f406b89de)) (q (w 0x15602580550c06 0x149c69688911575 0x72c14882710346 0x143427884ef09e6) (w 0x154025801f0a26 0x177c312405f80c2 0x25a2056c5110512 0x31cc05680bd8a96))) (q (q (w 0x31bc44882670446 0x16c55680e30602 0xec4005806100be 0x13cc02a804b0a26) (w 0xc040f98aba80bf 0x5dc1af40ad85b2 0x31bc0568aa30f5a 0x14341d8800b139a)) (q (w 0x1edc01a84ef0a26 0xfaa056c01f09e2 0x22443018a990a4e 0x12c279805b015a) (w 0x5ba056c05f00aa 0x2f6401f811f0572 0x179412782650846 0x180c54c852714ee)))) (q (q (q (w 0x144c28684f31122 0x17c27780550096 0x7c05682910396 0x1ec40b982ca807f) (w 0x1df43d987c70eba 0x2b401f89cd0f7e 0x154025801f0762 0x76201fc05f006a)) (q (w 0x1eb445687b9181e 0x13cc36d840d0f7e 0x13c41d8800b09de 0x75c0c0404b98de) (w 0xe14025852b1aee 0x271414883e7071e 0x13cc4df860d139a 0xd1400f85110762))) (q (q (w 0x502025c03f006a 0x7540f6815f01ba 0x1eb443d8999045a 0x13bc06481ab18ee) (w 0x144c28683b109e2 0x53c36287b50b7e 0x16fc2948313115a 0x2c3128a451436)) (q (w 0x12c448803f0a22 0x31dc3d6405589e6 0x1ed406481ab0c72 0x2c27988ad0d8a) (w 0x14a427884ef0762 0x166436d405f807e 0x13bc279852900be 0x17c430f80c3007e))))) (q (q (q (q (w 0xfc00584ef00aa 0x12c44884f10f6e 0xacc295404b89e6 0x2d044e486890dea) (w 0x984261832d12f2 0x13c427784f3000a 0x1561ea8035068a 0x2ad465585990a55)) (q (w 0x364436283e480bf 0x303c02f8529115a 0x8041698aba80bf 0x13cc44883e70722) (w 0xd1400f85130a1a 0x10b460b40ad806a 0xad4158862500b2 0x7a40f981f10b7e))) (q (q (w 0x2b402a805f139a 0x13c427784f30f5a 0x144c28683b10016 0x15601a83450a22) (w 0x2ef410c858f0121 0x74c27982a7047a 0x24e42958d1a80bf 0x2fa41c28d850362)) (q (w 0x74c02f889107ce 0xd1428884f109e6 0x12c1488055006a 0x1b2a025c03f003e) (w 0x7ac676405580b6 0x1ebc19087b080bf 0x1f0c00580550ea2 0x16c00f82030a26)))) (q (q (q (w 0x12e01f84f10096 0x2b666c83a5134d 0xd4277835f0d3d 0x2fc03a81e4817f) (w 0x22b436280ad0b0e 0x15402f82450916 0xec400584f311d2 0xfc277801f0a26)) (q (w 0x15602583e118de 0x1eb42a580730f81 0x1b1406488ed0dea 0xa4463783b109e2) (w 0xf5c01a85a909e6 0x7ac0f882b907c2 0xb4c100405f80ea 0x1445f801d163e))) (q (q (w 0x17c49480af1332 0x2c0fb81f1115a 0x14ac1488513006a 0x347c394405f87c2) (w 0x7b41588aa280e7 0x22fc13f80af16a6 0x1cc3d683e109de 0x37aa057c0350a26)) (q (w 0x24a400e8287055a 0x1bc5a9815f03fa 0x804289850d09de 0x16a42898073015e) (w 0x1ce1f083d7006a 0x832057c0350401 0x2bc0e987b7081a 0x14ac27784f1006a)))))) (q (q (q (q (q (w 0x17ac4e240af89e6 0x15c156842d0012 0x2aec5e5815f02c6 0x29467b81fd015e) (w 0x14341d884ef00e6 0x14ac14885110a26 0x17c1f083d70b52 0xd41a2804b00aa)) (q (w 0x189202bc01f007e 0x2aec0b1842d017a 0x144428683b10016 0x8ec100801f0a26) (w 0x17c02b82230156 0xf8401a803f068a 0x15e00f80550096 0x29c3d6816700d9))) (q (q (w 0x7c01a823b03e2 0x16cc33d405f87c2 0x196c38e870d0bb6 0xac42c5824f0eda) (w 0x18940ed854b03fa 0x58c145842d0282 0x8040378bcb02be 0xec401a800b09e2)) (q (w 0x25741f087c30a1a 0x2b458b8c890a36 0x7c01f805500be 0x15c27984ef0a26) (w 0x23b2036c04b0a22 0x2c5c294806d03ae 0xa4402b805f015a 0x7c28984ef09e6)))) (q (q (q (w 0x7e02a804b007e 0x2aea01fc58b0db5 0xf9a025c1f303e2 0x45202ac07100de) (w 0x2c3e2810109ca 0x1ecc00587c1107a 0x183c4e68a890a36 0x1edc00f83b109e6)) (q (w 0x15e277803509e2 0x1efc481803f0c61 0x29cc3b682bf0a36 0x1ec43e08101167a) (w 0xfd44c087b30f8e 0xec400584f30f72 0x1f0c27780350f6e 0x15c4e684f1003e))) (q (q (w 0x4541818862807f 0x1f143e387b90f82 0x190c37c899700af 0x13cc544851b0ea2) (w 0x13c427787b70016 0x7c30789cd18de 0xfd4193405f806a 0x26043dc87b10f5e)) (q (w 0xfc02d805f0f86 0x13c43db801f0016 0x20201fc4ef006a 0x51c3de8c77061e) (w 0x1b6c3df894d195a 0x1ecc15f86310b16 0x1aa43d7851b00b6 0xec42e5898117ee))))) (q (q (q (q (w 0x1ee427987b50f8e 0x1c7c32d873d09de 0xd4005801f0ea2 0xafc0428b3480bf) (w 0x26c3ca82830f66 0x1b1402f87c30e22 0x2c32d88ad0d42 0xfc44887b70762)) (q (w 0x1ed43ae80350f8e 0x1ec427787b909e6 0x275c143403f89e2 0x25746e6405f823a) (w 0x1cb4362839c80db 0x2038c863115a 0x124c03c80770976 0x1b7412d839f078a))) (q (q (w 0xfd44568d750d8a 0x13cc03887c31302 0x7c14c83b10016 0x13bc01a87b90f8e) (w 0x146c02b40018ade 0x303c3d68bb918ce 0x1b144cb8c1300ea 0x22b432187bd0df2)) (q (w 0xd4403688630ea2 0x2c279856f0002 0x13c43db803f0762 0x13bc01a875d003e) (w 0x146c37a40018f5e 0x1f0416283030a96 0xec400584f109e6 0x13bc3dc80350f8e)))) (q (q (q (w 0x152c0cf81cc80db 0x1edc27986f50a92 0x2c27887510ca6 0x6cc1824071861e) (w 0x2eec0e5854705a6 0x1b455680710a56 0xe7c03a8c0f0f5a 0x1b144cb87bd061e)) (q (w 0x22b432186ed028e 0x1ebc00087bf02da 0x13bc27987c50f72 0xfc28983b10016) (w 0x1ed400f84f10f6e 0xd2437e400189e6 0x58c09680550012 0xc7a02ac2d302ba))) (q (q (w 0xac414387ad0f9e 0x35d2036c0f7185a 0x364004806d049e 0x143400584f300aa) (w 0xb4c00085130a22 0x104202ac03f125a 0x37c52b815d01a2 0x238453d89d280db)) (q (w 0x17c07b80f30012 0x14341ed89cd01be 0x16c0e585130a22 0x17e000803f04c6) (w 0x4b43078c7319fd 0x72c02f889109d6 0xfc00f803509e6 0x15da02fc00100b6)))))))) (q (q (q (q (q (q (q (w 0xd6428d89970c56 0x9c43218885153e 0x16c3d987b910c6 0x1ce23089de80e3) (w 0x1afc29386a10175 0x1f0c13880710cb6 0x1df4157846100e6 0x1d743e387c50016)) (q (w 0x13c43db84ef006a 0x1562038c05b0f66 0x1eb44128617129a 0x29c422e8235058e) (w 0x1f0c4ef8a8d153e 0x1f1c32d872b0d42 0x1edc354805b0f66 0xd400584ef09e2))) (q (q (w 0x1b44e6805480e7 0x1cc0ab860905a6 0x17c3e1898107ea 0x1ee43db87b300e2) (w 0x16c63787c50eba 0xd4277803f0002 0x144c288850d09e2 0xcac0ef403f803e)) (q (w 0x146c32d872b0f82 0x7c3e189810d52 0x2c279803f07c2 0x13c43db84ef006a) (w 0x162c36d882080ab 0xfc1f084ef09e6 0xba202fc0350f8e 0x16cc5f3854b0dea)))) (q (q (q (w 0x26c28d805f0b6e 0x1b144cb805500ae 0x22b4321870d0df2 0x1edc3e0865b0ea2) (w 0x13c427784f30f72 0x7c1d880350016 0x7e01f83e118de 0xfe1fa85f31679)) (q (w 0x15625c85910e9d 0x1f0a02bc23d1375 0x22ec3e1405f8a4a 0x1c62e5852a80db) (w 0x1f0a039c5df0f85 0x180c3e140818812 0x29613287c2810b 0x26fa053c5cb0a51))) (q (q (w 0x293c3e140ab8b96 0x2be4e887c2815b 0x1f0a05dc9d90f85 0x172c59640bd94b2) (w 0x30e54487c2817f 0x2c7a064c4270f85 0x10143e140cd8b96 0x3565f987c281a3)) (q (w 0x1f0a06dcd270f85 0x30243e140dd8cbe 0x4061f587c281c3 0x1f0a085c5cb11e1) (w 0x1e843e1411d9786 0x4fe6fd87c28263 0x1020a3c7110f85 0x172c4b240418b96))))) (q (q (q (q (w 0x53e2e487c2829b 0x1f0a0a8cd990f85 0x24ac3e141538b72 0x56e2e583f682af) (w 0x2102026c04d0f85 0xeb43e1415d8b96 0x5be10387c282cf 0x1f0a0b9c3d10f85)) (q (w 0x14543e1417789d6 0x65625587c28303 0x1f0a0d1c5cb1885 0x6ec3e141b396d2) (w 0x6f650e87c28377 0x19204dc09b0f85 0x9c43e140658b96 0x14602887c2839b))) (q (q (w 0x1f0a0e5c1cb0f85 0x43c3e141d5859e 0x18603087c2821f 0x1462035c06b0f85) (w 0x11c43f940018002 0x77e00587d083b3 0x57a0f1c00b1159 0x2cf20a0cbcb0282)) (q (w 0x1d545c241e58016 0x8061278c7a83fb 0xa42102c3ed1961 0x17c35142079056) (w 0x89e2598b1a841b 0xc8a116c2df0bd9 0x6b413b423583a6 0x1bc05c41ad84f2)))) (q (q (q (w 0x158c0ab40b98492 0x91622c885a8473 0x8020b5c16b0f75 0xfd400b42018be2) (w 0x2d200bc3250ce6 0x9da05ac7cd078e 0x194c46e81c917ba 0x20da128c2590ea2)) (q (w 0x3b40fe883913be 0x346c0eb807084c3 0x346a131c21f0432 0x86410f81e100e2) (w 0x2ad463881a483c3 0xc242b180aa84cb 0x307c453880a8157 0x9a625d868e84cf))) (q (q (w 0x2a32135c4590b61 0x1d4c45642718016 0x1ffc45c880884ff 0x99c60f87e48503) (w 0x1f046fe87b284cf 0xa2600589e48507 0x32c2145c0ed04f5 0x8ec1ca42b38be2)) (q (w 0x14c42a58208858b 0xbac422819f061e 0x19bc349877d0516 0x297c00588ad0da2) (w 0x1ec2104c6110f6e 0x464663428b8fda 0xb3616988f48597 0x30a167c5991a9d)))))) (q (q (q (q (q (w 0x60c1be42e18192 0x6da175c15f02c2 0x2062181c1e7039a 0x72c175850f051a) (w 0x1c540db805b03d6 0x174029840b015a 0x14e0618003000e 0x1760e681b103cd)) (q (w 0x2c720f3cbb10395 0x331402e80c30c3e 0x35415682a90e42 0x17406d840b015a) (w 0x290206dccc500a6 0x56427642a98c3e 0x1cc413f42ad8a1e 0xab400081610396))) (q (q (w 0x31e00583ed018e 0x72c3988a270f5d 0x314156800102c2 0x2cc0638be5049e) (w 0x158c2a1830f0686 0x183c15483070902 0x84c10a81ed1332 0x36c002811d0606)) (q (w 0x14c00f800b00ba 0x30c3db8cc509e6 0x14e05282908003 0x87202eca9501a9) (w 0xab447d81f3050a 0xc3428584f301b2 0x2940db820709ba 0x2f9402e80050196)))) (q (q (q (w 0x183a02ec2b50a1e 0x13bc1608c690552 0x742063c16f09e6 0x36e2778cc509e6) (w 0x14c4cc88fb0121 0x44158bb100ba 0x29442481b7018e 0x1c08e80c50196)) (q (w 0x13cc27782c1000a 0x2ec06d8be50a1e 0x2bb415440538a16 0x13bc16082b50002) (w 0x377a000c06109e6 0x17657688491762 0x5bc27982c10551 0x150c016806c8123))) (q (q (w 0x2446348563125a 0x13cc27782c100ba 0x5bc5f280d50002 0x14c05d80db015a) (w 0x16c44981e68003 0x606d8be50002 0x2a7a016c00b0cdd 0x2c13387b300a2)) (q (w 0x17665c85c480a7 0x33a2048c2c109f5 0x8ec10b40ad85a6 0x31e33e877c8177) (w 0xbd2065c2af0f65 0x3560058a110e0a 0x1ef43e08a650eb9 0x36e60686430d86))))) (q (q (q (q (w 0x32616080c902a1 0x19420b0c2c105c1 0x6de17282e7044a 0x17120e8c00b0ea1) (w 0x79e11e8bbd03de 0x12640218ae312f5 0x114c1a98a350926 0x10e00583f508ba)) (q (w 0x16ea0a8c65d02a1 0x1b0c13887f9176a 0x8f466483510c86 0x3e4111823b1aa2) (w 0x7b600584f709fa 0x108464f80111a15 0x2cd43d842078f82 0x1f1c103823d046a))) (q (q (w 0x81e22b843501de 0xfb45f2824f144d 0x2c293872d04fe 0x13f400987b7040e) (w 0x19bc35586430d86 0x43c160865b0dc6 0x1ecc50387af0016 0x4c3dc81ed09ee)) (q (w 0x54a103c2c109fa 0x149c10381bb0936 0x13f400987b903da 0x2243d941ed8582) (w 0x161423280528113 0x240eb83d9018a 0xc345f2859300da 0x127425284a9010a)))) (q (q (q (w 0x6f4068836b06ca 0x4c2062c0e100be 0xeac5de40d185a6 0x3860eb875b059e) (w 0x294186808518f5 0x244a98adb014e 0xd9425281b1035e 0x325402b823d01c2)) (q (w 0x15e2cc88c5059e 0x28dc27787a71171 0x2c27a87b70f8a 0x123c5038a370d4e) (w 0x6f611e846881c3 0x81e11e85a30b89 0x1e9c353840f0a0d 0x84e66f8a3709de))) (q (q (w 0x372210ac2550ca1 0xc4007821504fa 0x524327809f001a 0x12b40dd81210246) (w 0x1eca006c00b0f62 0x8cc11787c10216 0x266c3ba400f8ca2 0x284467814b0f66)) (q (w 0x6ec0068191001e 0x35d2006c7b1095a 0x48412e81910bfe 0x1dc03c864f07e2) (w 0x21443588725001a 0x1e5426087b10eba 0x115c22884ad0376 0x13d43db85090a0e))))))) (q (q (q (q (q (q (w 0x184451b84ef0f4e 0x198c3558cdf01c2 0x189c01686590d26 0x312a006c00b0426) (w 0x84c00683b1040e 0x28dc277801309ee 0x1422006c00b110e 0x1df41de800f88b6)) (q (w 0x1f1a018c7bb140e 0x1de27b84211b8a 0x53203cc1830a31 0x18ca04fc2d303b6) (w 0x9d421f40a18be2 0x22d2070c00b06d2 0x2c3d6884d0d06 0x140968b728217))) (q (q (w 0x2c1074121800e 0x4b6005820a8247 0xbda0a4c00b0421 0x2c13c414b8016) (w 0x81e005827a8323 0x9da105c00b05e5 0x2c13e420f8016 0x84e00589e08423)) (q (w 0x289a10ac00b13bd 0x2c44242178016 0x8be0058642844b 0x97a119c00b168d) (w 0x2c444425d8016 0x9d6005836884bf 0x2fea13bc00b1469 0x2c6ea42798016)))) (q (q (q (w 0x9f6005885a84f7 0x22aa142c00b1219 0x2c42242a98016 0xabe00584d2855b) (w 0x112167c00b1135 0x2c4f140458016 0xb96005861285c3 0x11ca173c00b1ae5)) (q (w 0x2c43342eb8016 0xbde0058a0e85e7 0x3582181c00b1021 0x2c41243058016) (w 0xc2e0058d30860f 0x35d2189c00b0dd9 0x2c0c0431f8016 0x49600581248303))) (q (q (w 0xaf20dcc00b0371 0x2c3a742bd8016 0x676005819c8643 0x5d216bc00b05ad) (w 0x2c18d41758016 0xf6005803c8637 0x38120b8c00b02e1 0x2c02a43278016)) (q (w 0xbc600582f080ab 0x1fa01fc00b007d 0x2c198407f8016 0xa0600582808657) (w 0x9aa141c00b0505 0x2c122426b8016 0x9fe005827e848b 0x9420fec00b03f9))))) (q (q (q (q (w 0x2c11342518016 0x6b600581ac844f 0x36a130c00b04c1 0x2c6cd40db8016) (w 0x43c06481508017 0x85a064c5270582 0x320a0a8c2250402 0x6d406642018476)) (q (w 0x1f1c1148afe8583 0xcb63d6875d0f62 0x1ecc3e3821b0f29 0xcc617987c48437) (w 0x1eec3ca830b0f8d 0x333437d822e8617 0x445718850867b 0x23a008c0ef086a))) (q (q (w 0x89410b81e30ba2 0x17440c8408f81da 0x42c3f941918c32 0xafc68887f48217) (w 0x1dac07d870d0e56 0x88c08587b30f8e 0x42e03a84cf010e 0x1f1c3b184770eed)) (q (w 0x1f043b5870d1a4a 0xccc256810b0482 0x31bc660856d0a32 0x151c2a5801f006a) (w 0x72c14b8183004e 0x140118025019a 0x2514049410b80b6 0xa5c0c1810b0172)))) (q (q (q (w 0x72c00d84f3003e 0x140118025019a 0xd6418240b980b6 0x88c53582c28217) (w 0x1ee408581c90432 0x24c3df82410f82 0x2ec428c8165030e 0x157c311856318de)) (q (w 0x149c2a3854b0172 0x13bc279801f0a36 0x9406681cb004e 0x2e602d80050046) (w 0x2062085c0cb05fd 0xb0e03781870bf2 0x9c411189430215 0xb0c04980cb0f66))) (q (q (w 0x5ba085c4f3003e 0x57c21583058c1e 0xd0e03785f916da 0x2fbc63781110249) (w 0xa341a18093193a 0x2e42a4810b0306 0xd427884f3003e 0x9c03a84ef1bd6)) (q (w 0x9406681cb0036 0x9e02d80050046 0x1edc088809b0d75 0x354204dc1e30d8a) (w 0x133c2fc815f0c5e 0x7c277800300de 0x31ba05cc18309e6 0x24e04980570136)))))) (q (q (q (q (q (w 0x13c427982970172 0x72c00d80751bd6 0x33401384ef198a 0x16c0028023004a) (w 0xa3416180928137 0x7c0138cc50136 0x13bc6f584f109e6 0x3340e5801b00ea)) (q (w 0x16c0028023004a 0x2dc11d819a8037 0x7c02d8033031a 0x8ac68f87ac804f) (w 0x6602d80190446 0x1e0c404846104f9 0x16c3e080191002 0x9c08682da8033))) (q (q (w 0x13c43db805b0032 0xd43b586a10036 0x1a8403e87ac8033 0x1f0415f876b130e) (w 0x6d412087c70f62 0x6600d80350032 0x93c0f38a1f0f59 0x3dc160828711ca)) (q (w 0x6d400d801f000a 0xab44f9868a804f 0x1a5c013803394be 0x1f143b5876d0d42) (w 0x6427887b7003e 0xd412087c7057e 0xcc3e240278f62 0x30a019c76b0d42)))) (q (q (q (w 0xc242f885f30a36 0x152c2b586310a66 0x1cf44a985c70b16 0x24e11786fb0ed6) (w 0x1a84049822305b5 0x1f143de82bf0ed6 0x16c3e387b30e5a 0xd427784f3003e)) (q (w 0x9c00c84f10f6e 0x9e14680198f62 0x29c0ae8717135d 0xc0e582671602) (w 0x16c4bb87b10dba 0x13c43db803509de 0x374c065409389e6 0x1f459a87c102ca))) (q (q (w 0x24c03ec7c7057e 0x1eb43b586a10f62 0x6c01a801f00b6 0x6bc4c3409b804e) (w 0x1a8403e87b08173 0x26c16081cb0ed6 0x1402d80b90f5a 0x9c00d8035003e)) (q (w 0x1f0411582da80fb 0x16c3d6876b0d42 0xac2a3855f006a 0x261c00c807d0052) (w 0x6603e80290036 0x6e014801b130d 0x24c16180cb0659 0x7400c801b0f5a))))) (q (q (q (q (w 0x7c002805b00fa 0x9c2778deb006a 0x2a00cc05b0f66 0x93c01a801b9302) (w 0x6d414680f7050e 0x1d740c38dd8804f 0x7401186bf02aa 0x6d400f805b050e)) (q (w 0x1a8401a82410f8e 0x1462011c77d0ed6 0x2ec4311875d030e 0x2bb42a286bf02aa) (w 0x93c00d85db0a36 0x1a8438f877d0046 0x7c02d876b03a2 0x9c3e383f5036a))) (q (q (w 0x13c43db80350482 0x1ee200dc4ef0f72 0x354436e87b70cfe 0xad4038811f03c6) (w 0x259c0f481f11a36 0x13bc00d87ad03c2 0x6d400c84f109e6 0x6d40ca89668037)) (q (w 0x9c2011c01b0032 0xa5c4f787cf0196 0x3dc01181e904e6 0x6540e580ad003a) (w 0x6d4120801b015e 0x6e00c801f00b6 0x78c36880650f6d 0x8e29381cd003b)))) (q (q (q (w 0x2b200ec0e70039 0x8c00e81cb03b6 0x13c4277805b01ce 0x76279801b0032) (w 0x1a1c11186c112dd 0x7242bf802d04f2 0x72c056819f0a4e 0x13bc02d80af039a)) (q (w 0x6c00c84f1003e 0x93c1524023803a 0x74438f801d050e 0x6c277802309e2) (w 0x4ec0c380b0803b 0x7cc09182b5181e 0xc11181e903e2 0x1a1c00c801f000a))) (q (q (w 0x9e27984ef005a 0x2cc20081f71221 0x48c0e48c0f0053 0x7c0028003025a) (w 0x13bc01686870032 0x7ec459402b89e6 0x1ecc05980b71b3e 0x1f6279801f181e)) (q (w 0x13bc00280030051 0x1efa002c019003e 0x1d7c2e3854b067a 0x1f40a481c9000a) (w 0x1cec01280270056 0x16c3de801d033e 0xb434381ff003e 0xc0bc801b0046))))))))) (q (q (q (q (q (q (q (q (w 0x29c00c84f309de 0x1eda002c01b0046 0x6ac12783bf053e 0x2ec03a82870d76) (w 0x31bc3e082210182 0x1eb40d782a703a6 0x1c7c0f186c5000a 0x6429381cd03a2)) (q (w 0x76277801b09e2 0x319445180a70329 0x143d681af003a 0x13bc27980190036) (w 0xddc3da40038006 0x2c0c2f88204800b 0x12415140199102 0x7f43dc401b8542))) (q (q (w 0x1bc16f8162803b 0x380c6e487c48047 0x93c06e4025912a 0x2d0c0128a210eda) (w 0x35143d887c70966 0x2d2012c7c70f62 0x32046108b4302ca 0x9da013c4fd1992)) (q (w 0x19044c64029862e 0x2a4c210402b895a 0x16c45740498762 0x1084171407d8446) (w 0x1f41b187ae8127 0x92c00987b30efa 0xef4210875d0486 0x13e43da87810a0e)))) (q (q (q (w 0x1f611184f10f76 0x1f40f881f50055 0x268203ec4f509e2 0x1c343ca85b711a2) (w 0xb8c3b584ad096a 0x220c31387c10842 0x13d43dc84f904e2 0x26e03e84f10f76)) (q (w 0x1eb41458c991939 0x190418081850946 0x12d4349879511a2 0x1084171802d095a) (w 0x1ecc02d87af1106 0x189c3dd87b90122 0x6b429785d6815b 0x802058c253041e))) (q (q (w 0x124418f40b38242 0x1ec415d82550546 0x2d9405887af0166 0xcec19286b50cee) (w 0x18fc2c585f10b66 0x1c3434986590e3e 0x12b425784b10056 0x1dac01681d10f2a)) (q (w 0x1ee4157817105c6 0x8ac3d682310f76 0x1f04210810d0226 0xbb43dd87b50122) (w 0x13c403e809b015a 0x1ef204dc4f909ea 0x15dc0e4851d11da 0x2b6117899703be))))) (q (q (q (q (w 0x26e03e88830135 0x2c619e8be70371 0x1ed411380cf0159 0x1ee402b87bf02da) (w 0x13d427c80910f6a 0x1f1c03e84f10f76 0xb1c0db40578136 0x1eb4009877d1af2)) (q (w 0x13e43da87b900ae 0x1f1c27887bb09ea 0x24c02d87b30136 0x1eec27a8c1d09f2) (w 0x1ec202bc09b09e2 0x2ff43df80ad98ce 0xc8c0df80b10b02 0x27bc11b87bd014e))) (q (q (w 0xbcc19087c50bee 0x1a4c2e3858b0a96 0xeec1de84210556 0x1ed4113802d0762) (w 0x1ee404887ad0f5e 0x13d460e807d09f2 0x26c3e384f10f76 0x2d743df40b180ae)) (q (w 0x1d742a587bd0cae 0x108437c85c713de 0x74401783b1077a 0x2c40ff8013044e) (w 0x1ee404880570f5e 0x13d403e84f90f6a 0x26c3e384f10f76 0x35c0a687b0805f)))) (q (q (q (w 0x122c0f78b5d03f2 0xaac36e805b0eba 0x78c3d983b1077a 0x1ed43dc8271044e) (w 0x307403e84f90122 0x1f1c27887bb09ea 0x3074049802f0136 0x13c427a87bb0136)) (q (w 0x27bc210402f89f2 0x7c415a40578762 0x67c107407d83d2 0x26e08f89788127) (w 0xb3a058c1c919c1 0x74c02240b3895a 0x13c44848012816b 0x2411d813c816f))) (q (q (w 0x4c0b285ed1992 0x16c676814c8173 0x13e404881650172 0x2dc278802f09ea) (w 0x17b40d087a6816f 0xbc0b280b715ea 0xca205bc4f10026 0xc0405dc23f1586)) (q (w 0x8ec66440c182ca 0xbc27880130182 0x1bc2f640cd98ea 0x31d400980c11992) (w 0x1ee2067c4f1005e 0x2b1c5b6811f004a 0x33407a8475006e 0x33c0a08cc901b2)))))) (q (q (q (q (q (w 0x2e427a8165016e 0x31d400980c10bda 0xc32012c4f1005e 0xce41c6803701be) (w 0x1384013883f02b2 0x9400380670106 0x3042f68cc9019a 0x4c63a802f02ca)) (q (w 0x2c04346400789e2 0x7ac10c819f0f62 0x59415c8aab05b2 0x4c05d805b0f5e) (w 0x332411d8012804b 0x24463a8007004a 0xbc27884f509f2 0x31d4012822c804f))) (q (q (w 0xbc27a84f90122 0xc7201bc00709e2 0x1cf401b87c70966 0x1c3dc82b90ed6) (w 0x13d42788c750122 0x1a4c049403789f2 0x7ac01682590432 0xa343d782d30f62)) (q (w 0x17b401380370f8a 0x2440098007004a 0xbc27884f509f2 0xd042b2400798ea) (w 0x13c40178c75000e 0x9613e87c0800f 0x842011c0d90045 0x17c41424027833e)))) (q (q (q (w 0xde00a8518805f 0x19e12f8b450559 0x2a3a041c0070f6d 0x1c3b4405980b2) (w 0x2de00384fa8127 0x1342049c0930f75 0x2ee0dd81570ac6 0x222066c51b14a9)) (q (w 0x1dac350805b006a 0xb4c15840cf8126 0x57413481db0f2a 0x1f1c02c8979023e) (w 0x13cc01a80cf0f72 0x78c36e800316ce 0x33e04984ef0106 0x1ec43d78259042d))) (q (q (w 0x35e00380cf0406 0x85c18c825b154d 0x1ed41fa83c504fe 0x1b7427987b90f5e) (w 0x1c3db84ef03c6 0x85c127897881b3 0x35c06c811f0f5e 0x33c3db820308aa)) (q (w 0x33e3be8093000e 0x41c03280ab0029 0x59428c84f3006a 0x78c368844f003e) (w 0x13bc00380cf0f6e 0x33e3be8b670126 0xa7429084b90d5d 0x331447287c105ea))))) (q (q (q (q (w 0x1f1c3dc852d1526 0x20ac06d87ac81af 0x1ecc0c4848b10b2 0x1c143ca80d719ae) (w 0x1ed43d8876d028e 0xd400f87b90f8e 0x20c22a845f09e6 0x24c06784ef16ce)) (q (w 0x72c470897881b3 0x36e02d80030132 0x1ac403084b90ae5 0x77c29081c90de6) (w 0x3314472882105ea 0x1ee400f852d1526 0x1ed401a87c709de 0x93c084406189e6))) (q (q (w 0x69c34e821101bb 0x1eb43f6829081bf 0x1ef4396827f01be 0x1c1434986f900c2) (w 0x1db401681d10dba 0x80c3d787b503c6 0x117c22a80d901b6 0x13cc0038b670106)) (q (w 0x3663be80cf0126 0x16b43de872d0145 0x3ec3df88e50b5e 0x1f0414e822f082a) (w 0x1ecc06582bf1b06 0x12b400387b700b6 0x13bc3dc8b67019e 0x13cc3da80350f8e)))) (q (q (q (w 0x146400a83090f62 0x113c00f80d902ca 0xa6c05040a38126 0xd4c1f6849718f6) (w 0x1ef439681a904fe 0x1c1434980d7040e 0x93c12b86dd0e7a 0x78c3b5876d005a)) (q (w 0x1ec405187af042e 0xd43dc87c70f6a 0x59428c84ad09e6 0x117c083844f003e) (w 0x1c06c87b708aa 0x33c04984ef16ce 0x93c07182908143 0x28406d87af042e))) (q (q (w 0x3640b280cf020e 0x31a049c77d0126 0x17cc3e3831b095a 0x24c12087c50c32) (w 0x1dac39581e311a6 0x84a050c0070f6e 0x23c3d740a38166 0x2843db808f8f8a)) (q (w 0x23a050c0070126 0x2843db856500b6 0x1f5a047c0070126 0x18b46bc40a18e66) (w 0x1f1a059c213044a 0x2ce05980a38146 0x16c3e287b30126 0x146c04b40c78f76))))))) (q (q (q (q (q (q (w 0x25e49b85430f5a 0x31e02d8565018d 0x10ec1f681510f5d 0x1c3db80930406) (w 0x31c04781e30da2 0x64c0a8408f8f8a 0x33e3e280c783c6 0xd43e282150f8d)) (q (w 0x200206bc093011e 0x1f6a06cc7f905ee 0x36e27987d505ee 0x10f459a8a2b18dd) (w 0x1dac36886a10f8e 0x37e01a809303c6 0xc06f8113029d 0x331402d80d90396))) (q (q (w 0x24c06d809309e6 0x1fc01240d9998a 0x1ef402d876b0f66 0x33143e280d90406) (w 0x20c00f800701ae 0x982012c093011e 0x20c012803509de 0x3b40678093011e)) (q (w 0x960498083004a 0x1fe3da82f70f79 0xcc067c0d10f61 0x1ef43d9827d0f82) (w 0x16c00180510f8e 0x35c66287c5003e 0xd400380250f6e 0x1fa012c093011e)))) (q (q (q (w 0x80c3db84f30126 0x331401280d9800e 0x1eba012c08f01ae 0x258c3d840c7818e) (w 0x10ec18783ed012e 0x1c142a585f1087a 0x1db415682250da2 0x31c04187bf03c6)) (q (w 0x13cc3dc87b500fe 0x20c3e280d709de 0x25e049808f004a 0x2cd415c81310f61) (w 0x1dac35082031af2 0xcac25c82f0818f 0xcc41087c1082a 0x1efc16e801f057e))) (q (q (w 0x1dac35087b90f6a 0x1f1c3d982250bf6 0x24c04187c509e6 0x23c2778035004a) (w 0x25c1018003019e 0x23c06b80070396 0x1c10487ae804b 0x963e2802500b6)) (q (w 0x194c36781910875 0x943be403390de 0x216042898a804b 0x86403681f10561) (w 0x312047c1d301fa 0x12940d98be512e6 0x25e02f8b1706ca 0x1d744f78d1500ed))))) (q (q (q (q (w 0x97c0ba83b10842 0x1ed401280930f62 0x13a062c4ef0f76 0x1dac27d86a1006a) (w 0x13e00387b1018a 0xb5c02c809b0789 0x3ac3e383110006 0x1b7421c80e90406)) (q (w 0xfd40fe80350da2 0x24c3dc84fb03c6 0x1c3db852d004a 0x12412f40598f6a) (w 0x13bc3dd80250126 0x5a024c04f00b2 0x97c3688b87066a 0x1eec00bc1e30426))) (q (q (w 0xe64279804f9096 0x14b43db87b30092 0x1ee2024c093000e 0x1edc3de87b50466) (w 0x1c04980490137 0x1bfc4a5855c818b 0x1dc1248d071996 0x1d741d88421076e)) (q (w 0x84c12f82af0df2 0x184404981d102ea 0x1eec2478a07004a 0x1edc3de872d09de) (w 0x3160038049018a 0x1c9413789c31295 0x2e1c3ca83150d62 0x12b425784b1096a)))) (q (q (q (w 0x84c3e386d10e3a 0x24c5d281e30eda 0xfd43de80250c22 0x212c3dd80070f6e) (w 0x12602480c509e6 0x1ebc101824f042d 0x7243d88ce90562 0x35e40ef82b9057e)) (q (w 0xd43e381731042 0x1ecc3da87b909f6 0x1240038cc511ca 0x12b410940c5804a) (w 0x33e01280930376 0x88c3d88d210269 0x1e54355814b166a 0xec400787910dde))) (q (q (w 0x13bc3dd80931526 0x1f1c01280070f6e 0x1ec468182c481af 0xafc3ae87ad0f2a) (w 0x82c1e489550592 0x1bbc37486ab12ae 0x35c21087c1001e 0x13bc3dd80cf0f8e)) (q (w 0x3e00387b711ca 0xd8c12f822300ad 0x1eec3d9800f0f5e 0x9404980c509de) (w 0x31c17b400f8092 0xd40e580030f8e 0x1ecc3de87b509f6 0x1c00780930f6e)))))) (q (q (q (q (q (w 0x1b1c57240578092 0x1b0c57184bd076e 0x8bc109825f0d9e 0x33c3e380c583a2) (w 0x281c3dd87b70e5a 0x1c02b848f09de 0x15e00780490126 0x1ef43da820305ed)) (q (w 0x31e00387b70126 0x1f1a007c057001e 0x212c0498ba5019e 0x3c02484f30f76) (w 0x4a402c87b0801f 0x124c25c84b71502 0x2e1c18882d7078a 0x1b5c36787c70f6a))) (q (q (w 0x3a4075803509e6 0x7f42b2876d03a2 0x1c3db809307ea 0x12600787b90a5a) (w 0x120423d804b13f9 0x1ec2025c06f0a32 0xc06888e51a12 0xa4425680350f8e)) (q (w 0x13cc3da8a930096 0x15940b480cb003e 0x12400787b902ca 0x13bc2b24049804a) (w 0x1662b2800e80af 0x12600780570091 0x142c5e689c10c65 0x12c15f8223095a)))) (q (q (q (w 0x1aac3d882db00de 0x1db401680d11206 0x32c00187b30136 0x13cc06c87c702d2) (w 0x24c02c801f006a 0x15c0038165004a 0x212a007c049001e 0x12b401e404983fa)) (q (w 0x2e943e3403d8376 0x13ec024803d1096 0x3c02d87b70406 0x1eec0038093004a) (w 0x157c56e875c807b 0x234c1d884210062 0x9404981e304be 0x123c00780070f6e))) (q (q (w 0xc63dd803d09ee 0x126003804909f5 0x24c02484f700fd 0x16c00382030f6e) (w 0x1eec15787c08093 0x940498cb5140e 0x281c39680c48097 0x1c3db809300af)) (q (w 0x13dc02587c70092 0xf40078031091e 0x24c00e40318f76 0xc410184ef0f6e) (w 0x76007805b000e 0x146c06e80270a91 0x9c06a87b8804f 0xc3c0b98c6f0f5e))))) (q (q (q (q (w 0x1a4c367843d0876 0x24c662802d03a2 0x1c10180350f6e 0x74013c00f00b6) (w 0x31c012803109de 0x3c02d803109e6 0x3c1a6816a803b 0x7f4642401d803a)) (q (w 0x1edc3d780ed0126 0x74003800f00b6 0x9400e84ef004e 0x16c00e84f3018e) (w 0x20a007c77d001e 0x90c033401d9202 0xcbc1de84210eba 0x4c3e287bb0f6a))) (q (q (w 0x13a012c01d001e 0x14b404180250732 0x1bd44f7401d803a 0x96003855f047a) (w 0x3a013c3570925 0xb541854031851a 0x243c3d882cd11ea 0x6f421082710446)) (q (w 0xb434987bb0026 0x67c103403d801e 0x43427488490093 0x1c401282710446) (w 0xb434987b3007a 0x7400380310f5e 0x1d72012c00f0026 0x10841de89ef0486)))) (q (q (q (w 0x9201ec7b50762 0xf428482e30022 0x4c3da80310f5e 0x1edc3dd801d001e) (w 0x78c362876b0dc6 0x31341734011800e 0xac408f82d305aa 0x1edc0ff88b11742)) (q (w 0x1522012c7b1000e 0x96401280710092 0x9fc10b830f049e 0x212c1fa802d0d26) (w 0x9ea012c0070f6e 0x147c37986b1008e 0x1263b6871d0786 0x124025c3070f61))) (q (q (w 0x1a843db852d0ade 0x9b2024c0070ed6 0x291417f86c90116 0x1edc3d88bf70be2) (w 0xb4349876d0e3a 0x1f1a027c84b000e 0x68c15c898d1362 0x1fc43e081d3029a)) (q (w 0x3c402487bf009e 0x115c01887af004a 0x212c00b844f08a2 0x1cf4008839909ee) (w 0x1ecc3dd87b70ed6 0x14b40078013000e 0x6c40ad4011803a 0xae400d4017800e)))))))) (q (q (q (q (q (w 0x135433c863f0c92 0x3c42f88981035a 0x2ff411281c301de 0x1ebc333803304b2) (w 0xb2c22c87b1002e 0x7fc3e287b30f76 0x17b4296800f0026 0x1dac39581d11992)) (q (w 0xb4349876d0d2e 0x1c27d80110f6e 0x6e0cf86c8802f 0xb4349823b04c6) (w 0xb2c01887af000e 0x3c00980170f66 0x24e200bc0111992 0x7604581b1130a))) (q (q (w 0xf0c5fe854b0e99 0x1f1400e87af0cce 0x1ee466480070f6e 0xb2c3d887bb09ee) (w 0x7600780130f66 0x9627f802710a1 0x2e1c187801b0a91 0x193c379851f004a)) (q (w 0x146c10b80f1008e 0xf0c12c81270252 0x7401887af04a2 0x1ecc3dd82cb0f62) (w 0x13dc04587b907ea 0x1b7438e8693002e 0x1db4016872b0da2 0x3c009876b03c6)))) (q (q (q (w 0x443db8cc90a5a 0x105c17c4011800e 0x25741d58998802f 0x440538c948037) (w 0x2a200ec00f0026 0xb8c22884570d8a 0x1cb421082af03c6 0x123c50387bb0f82)) (q (w 0x15bc00387b7016e 0x2e92012c011003a 0x75c00b402788b2 0x440538025002f) (w 0x1f1a012c00f0026 0x1ef2019c98d057a 0x2d1429b40478022 0x326a024c3171826))) (q (q (w 0x1ec402487f90082 0x67c5de8075008e 0x1f1c2c58c9d03de 0x1cf43db8c4517de) (w 0x1be40f186c50ed6 0x8f4008800703a2 0x18e2027c00f0026 0x12429b80750a96)) (q (w 0x13a024c23d062e 0x213a027c00f051a 0x152c19e8831004e 0x2ef41d487c70b8e) (w 0x2fbc64e81ef033e 0x8f427b87b7188a 0x1c008800f0026 0x3c027828d004a))))) (w 0x13c7bb008e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298199468923451842674),(1,15100993671),(2,12323460982407812431886),(3,215),(5,522480784801194034),(6,986390583445758096),(7,152),(8,127008626966643),(9,15033811097),(10,15101305032),(11,129207784562863),(12,62480652945560966867165760774480781391),(13,129206509346991),(14,1085496717846511731),(15,1843409),(16,963884132261617799),(17,76472675378679989813797009),(18,1058469070620221472),(19,72846045637919824973553696),(20,463918595677175822),(21,1062972671993020509),(22,432),(23,1103450635766685788),(24,2039991),(25,623989487689019454008876032032),(26,2072801),(27,1013428677374443680),(28,139102583791803),(30,9187518993482721796177),(31,4612231017210795745367),(32,9298276019114752237646),(33,471006293541859169428238257925715126272006),(34,11806758476523107786784),(36,886466022326388928457342574630),(37,11806974649298175082528),(38,68312463232980814893826162),(40,105563586183201),(41,1135012671697158258),(42,563013732679770189),(43,4665464277919207931685741506781216),(45,1581239),(46,1085497266796888209),(47,129208120270962),(48,7343089006293245856804583244464200),(49,8265123247398658908303),(50,103371644061222677013782550),(52,4787230566592869173743951543910560),(53,1103511116423061618),(54,842271545871089778),(56,15705333875),(57,134705409581170),(59,986368041309446225),(60,8302025743848535466137),(62,12550807706),(64,120410684416114),(65,86),(66,9187582063121241071730),(68,1441290432110084128),(70,8486434621845811880075),(71,842269348726882418),(72,123159933730930),(74,1053962173397303378),(75,75264303281177232946880626),(76,102816619585650),(77,8486484176286730051672),(79,1058448728984363123),(80,37782510941183410327478304),(81,4575337519167100690464),(82,100617327632498),(83,15436898419),(85,9298280536464919437427),(86,1058470170803429434),(87,842273746773524594),(88,102814874550315),(89,544988887131889696),(90,1441254696840339488),(91,15034171598),(92,8265006120272772808737),(93,9335174024612539990130),(94,1139540462795399282),(95,76171514199764863985320051),(96,7121289985399368458273),(97,9003029041347177382002),(98,2535583480105187805648709883576352),(100,616566683747408428915030237217),(102,1612416774937829446),(104,842273746169413746),(105,1058470171877425327),(112,6936868843000473018281953585455155),(113,106115422896288),(114,534854175943384603354314457224),(124,1058472368484516015),(127,129204361502859),(128,1099002566376079474),(135,9298280538107340922913),(138,108207347285591268805853271),(139,6936818041062914310258),(140,102816082436129),(141,563012083009683516),(142,124255217016946),(145,1360113478899384334),(149,108208011521560239305146455),(153,72845861093901949281116299),(155,8265105228604384698515),(156,986391134678147211),(158,53199193144131744341041287),(159,1139547610694262898),(162,114852565094406978030247963),(163,563012631691485213),(165,175926222913568),(169,1139547610090717298),(174,104580717454789895864901658),(176,1099002568523849842),(179,75264524642091273383190642),(182,128657490829387),(183,134155587002482),(187,102816619380850),(192,5111707020012356457651222387884058),(203,886401642377635721902182555727),(206,11806979150154056605728),(210,9298280541962477576307),(217,1121520566325100658),(221,139104932823154),(224,8486511180290295414937),(227,37783175096033157212422223),(229,123707944304754),(230,8338910223695779127410),(231,12766205369170430484562),(232,420),(234,1139544858694172786),(236,8855301948774091194429),(238,1085496717980942542),(241,428),(242,63779392733266),(246,5050889501762491855947771490811993),(261,175926223011872),(262,1058472918575865970),(263,170427993702438),(265,53332488683552),(266,68727597850712),(269,96723363592960381536296992),(274,8121122904),(282,1035930730847666351),(284,9335174024612338540658),(290,544997684231807063),(294,7859263322892843270280),(302,1441220604597805088),(303,53332220182560),(306,623997044324473768516387455091),(307,1135012671697158205),(308,104576695600647841765367834),(309,4464621025927757307936),(312,4362469408),(314,517972787932479526),(320,74961665822190993291083808),(321,131954280620064),(324,481935743771099215),(325,12953444410),(330,842266599142613106),(336,1414163272303001642),(340,37783396483986388673036367),(341,1062962773569052753),(342,8121024600),(345,124258907758706),(347,1135007721679921267),(360,1080969473349394464),(366,4612167953621134778447),(368,50583642456090),(369,53332488618016),(370,37783396483988587696324687),(372,108208011521560239842902054),(373,544988887400505424),(378,109417084915129649931706447),(381,74055451198996003905839258),(382,12323366372182095224911),(383,131954281414688),(385,563013732679901244),(386,9298276030116848631922),(387,11806974655902626881568),(389,1135030261869314080),(393,3948067152569081397327),(398,14020088512500852293692),(399,63779392602162),(401,1035927981665935530),(403,4612194984015663063088),(408,1116961434783023196),(411,1008911882198048801),(414,517972787999858726),(415,8560329705974532849870),(421,12618608887587232473170),(431,106114617442446),(438,138551351525553),(481,111829881506892948957519927),(492,129207784415407),(504,34759827421229969580310534),(509,139103993290929),(510,56831271426894235342291427456484769871),(518,8523413693231168676015),(522,563009333223759931),(528,131955220553809),(579,9335174019114981859481),(625,508942496047685664),(628,1040428282691068039),(666,1085495065357705382),(696,108202698242195238399959087),(698,102816082436235),(758,123158188490785),(791,995415378242396298),(796,132506721837198),(816,11142342363015744405542),(821,3318049),(822,3350817),(824,3187043),(835,3547439),(841,3547447),(843,3416379),(846,108202661326189092844003375),(853,3547457),(858,224306009833544),(859,1824024375511933004),(866,3514703),(872,3514711),(875,3416411),(878,3514715),(882,132503769145519),(883,1950094376000938016),(892,3449191),(896,932341339932188806),(898,3416427),(899,12323339334091253866566),(900,53330676506653),(909,8080516174183870578843),(910,3416435),(918,126457662332999),(923,129204361502862),(931,1715924790516842576),(949,413),(950,416),(960,353),(979,123155772473377),(981,9298276025712023183453),(1006,66496823744058005826723980),(1014,12953542831),(1016,1121528813870080175),(1033,1085463728604979342),(1040,131957099831405),(1046,1040445325121503367),(1060,8523413693231168536710),(1061,1695834),(1086,13355924648408021327914),(1093,8389369885),(1118,14020088512500382261301),(1123,16980541611),(1129,3514721),(1138,15503081578),(1143,1135043460707270770),(1150,139101174358176),(1153,3416445),(1156,103366643802259),(1170,3383631),(1174,12550643851),(1175,119854485659731),(1189,128650578813027),(1193,1117025214578606256),(1197,1135030266030686301),(1212,12550815898),(1214,896306371543924372040243961903),(1216,138555109056627),(1219,11745411214),(1222,138553499271261),(1233,35737819283488),(1243,9150670557827942711496),(1249,139103993299101),(1252,8486326530506415587462),(1261,138555110105305),(1271,1121528813870252208),(1272,123709622419609),(1280,139104395952285),(1283,737358),(1307,1794144),(1311,1085494517279613073),(1312,8560329705974331457736),(1329,100949475365906288218857546),(1340,16980541660),(1351,842273747645841542),(1353,136905372786896),(1362,792729753094414482),(1368,111225787599529900205940815),(1377,106114617417881),(1379,139103053611165),(1403,1058449279075721355),(1405,63475173277808086433841299),(1406,11806479219254303875113),(1408,119857236893723),(1411,129207784521915),(1415,13577366650333038239821),(1416,132506654998729),(1418,121510733349021),(1419,15772434634),(1422,1044962122311057582),(1424,1121528812595183792),(1427,12987070831177098764368),(1428,136903761952921),(1454,132506923434129),(1464,132505111371936),(1469,7140032177226189398194071995605024),(1472,1121523315976560841),(1482,136355549880537),(1495,1747432393037717551),(1523,3288653839),(1527,1117025214578606255),(1531,111829918476942290041921591),(1539,1121528814205796553),(1545,12322888959833724805134),(1557,103366643810479),(1558,824256600088977543),(1561,4464634536726975152160),(1563,109420848037343917704527946),(1571,136353803935833),(1572,139103993348271),(1578,4612231018310575874088),(1591,1843278),(1596,85770296369245),(1598,1040455770549117063),(1610,132506923581615),(1617,1396214295138066470),(1619,132506655137993),(1624,134155586912370),(1634,15772475506),(1636,123158188392481),(1643,68723839295520),(1649,105561505357856),(1652,846779546565165170),(1661,869298093920878737),(1682,13577312602188029632529),(1687,4612122918723365797928),(1713,4612194960923368480800),(1720,139104933027954),(1724,4362567712),(1734,102816082436238),(1769,8892267480221964443790),(1782,8892262976622337073294),(1786,16980222109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b940fc828d17dd 0x11e0078013001e 0x9a027c28d0f89 0x1ed2013c011008e) (w 0x11e0f186c51826 0x1b14024833d1029 0x1260e886f903c6 0x67c10f8075008d)) (q (w 0x152c3db87bd0092 0x7bc2e283b10b86 0x3c009823d0382 0x9c0038011004a) (w 0x11c27b802a808f 0x7ac2e283b105c6 0x4c11e81c103de 0x1eec0138011001e))) (q (q (w 0xae11e8234804f 0x304c1388be704e9 0x1ef421087bf0e5a 0x78c36287b50f66) (w 0x4401280270106 0x3c1468c46808f 0x17c40f24049800e 0x213c53c83f50a3a)) (q (w 0x16625687ab106e 0x162033c2450f81 0x1241098067051a 0x13dc00787b70f7a) (w 0x440128027008e 0x1ec2013c7bb000e 0x212c3d7894b0786 0x11c3de80070f6e)))) (q (q (q (w 0x94008876d0e3a 0x1eca012c7bb004e 0x1a840078013016a 0x2c5a012c0250ed6) (w 0x325418b87c10e0e 0x3c00987bd0f6a 0x1c3db8011014e 0x29c0078013002e)) (q (w 0x90c29a40178022 0x1f040cb804e804f 0x33240078013004e 0x1edc18b8275033e) (w 0x1efc00887bd000e 0xc5c299854b004a 0x443de87b50a3a 0x5c3df80070f6e))) (q (q (w 0x9146f687c0802f 0x3324031828d0f8a 0x5c27b87bd0bda 0x78c0e886c50df2) (w 0x1edc0b28011001e 0x5e3dd8007004a 0x96415082ef0f65 0x162c0e485b7015a)) (q (w 0xeec1a885830b12 0x1ed400e87c114c6 0x1edc053800f0026 0x1dac38680170f5e) (w 0x1db434b81e30d8a 0x9400887bd000e 0x740458736803b 0x9400780131992))))) (q (q (q (q (w 0x204c17e85c6803b 0x3842ed40278486 0x153c1aa835d07e2 0x152c01387c114c6) (w 0x9d4299819f0352 0x1edc0078013062e 0x1b4436280170f5e 0x1be43b6871d03c6)) (q (w 0x1474664800703a2 0x743df80110f7a 0x4643d84027804a 0x1ed427b87b90786) (w 0x1ef4664851d004e 0x1ebc3db800f0026 0x9400e87bf002e 0x1c008876d0e3a))) (q (q (w 0xadc0f240118f76 0x212428d8035001e 0x1c27980030362 0x442778083125e) (w 0x1d7411486e6802f 0x5c3d6802d0f66 0x19c45d78270803b 0x26041fa81e50a3e)) (q (w 0x72012c7b30f72 0xa0c008801f16ba 0x77200bc0170f5a 0x13bc00b80a709e6) (w 0x13bc069401d8022 0x2bdc547402789e6 0x86c15c87b11392 0x1f042718d6301ce)))) (q (q (q (w 0x1ecc3db80650f8e 0x1b4400e80270f5a 0x29c3b581e30d42 0x13cc01a8007002e) (w 0x5e008800309de 0x12ec22780790f29 0x1f141fa82890c2a 0x1f1c3df80151302)) (q (w 0x1cac63787b70f72 0x994520854b0ed6 0x7c0078007194e 0x4427784f3006a) (w 0x10200ec01700e2 0xfd428e85d5051a 0x1c406880f102a 0x13bc2798035001e))) (q (q (w 0x1efc1fa81c6804f 0x1edc4a587b90f8e 0x1db438e80270083 0xd4003801d0f7a) (w 0x7600b801109de 0x47c10d80b10f61 0x1f1c3e08d630cc2 0x1a1c3d987b702ba)) (q (w 0x78c01686a10dba 0x67c0d887ad0ed6 0x13cc01a80071092 0x5c038800309de) (w 0x1ef200ec011003a 0x5c637801d0082 0x442778035000e 0x1a8466b804a802f)))))) (q (q (q (q (q (w 0x7601a87c70ed6 0xb1c11189ef0049 0x743d6820b0296 0x7c2b787b30f8e) (w 0x13bc3b586a1006a 0x14b400387b70022 0x152c4c08616803b 0x329c1328a410f8a)) (q (w 0x13cc01a801d00e2 0x44003876b0e56 0x1e54164820a803b 0x69400a85190306) (w 0x3c422780430f8a 0x26c3da87c701de 0x1ebc39687b900ca 0x7c007801d0f66))) (q (q (w 0x1dac35084f3006a 0x78c36e86d10d8a 0x5c3db801109de 0xc1c3d94017800e) (w 0x7414187ac803b 0x1dac3508cd70f62 0x4401a87c70f66 0x2e5419f401d802e)) (q (w 0x1e540c18519090a 0x10425684bb0f7a 0xfd400e8071012a 0x5c63787b90f8e) (w 0x7c00780070f6e 0x4427784f3006a 0x121405f8518802f 0x960a28268803b)))) (q (q (q (w 0x1eb403d82290245 0xc424819f0362 0x1ec2013c4f3000e 0x9c3d78bf7013e) (w 0x19ac012879502f6 0xfc28d851f0de6 0x14b400e87c51302 0x7c27e800f020a)) (q (w 0x1b743b5873d02ca 0x1a1c3b6871d03c6 0x1c00b87b7005a 0x1ed427787b90f66) (w 0x4401a87c709e6 0x694198401d8ade 0x1a425680150b16 0x29c04d844f0a32))) (q (q (w 0x7c2778007003a 0x1f1c00b816509e6 0xda00ec011006a 0x7c00784850156) (w 0x1adc10a4025806a 0xfc02a851f0de6 0x14b401287c51302 0x1c00b87b702ca)) (q (w 0xd43e384ef0f72 0x4400e87c10ade 0x146425681ce803b 0x74053809b089e) (w 0x1b740b284f3003e 0x13bc3dc83f503c6 0x1c00b87b70022 0x26042a58614803b))))) (q (q (q (q (w 0x94227833f0f8a 0x10425687bd0a32 0xfd400e8071012a 0x1dac39587b90f6a) (w 0x1c00b81650f6e 0x13bc2798035003e 0x2b0c00740118022 0x3c56187a6802f)) (q (w 0x9600f8b70803b 0xb82013c00f031e 0x1e541fa8b01096a 0x2dc42587bb0f62) (w 0x4456180070f6e 0x30ca01bc00f0026 0x26043e384591116 0x62c14788fd0f8a))) (q (q (w 0x1eec5618795001a 0x1c00887b7006e 0x1d1a01fc00f0026 0x1164445831d0556) (w 0xae43e287c703f2 0x30411f828f11fa 0x1eec5618795003a 0xfc0b2803709ee)) (q (w 0x4c00380110f6e 0xa2c0094037801e 0xdc01fc299001e 0xa3c4c040378022) (w 0xdc01a8011001e 0x1edc12c800a8083 0x1ebc27787b9000e 0x10401b801100b6)))) (q (q (q (w 0xc7c12780e28017 0xfd4020800b0f62 0xdc277818f0f72 0x3c00380110f6e) (w 0x157c1d486388017 0x8f42e240119526 0x2b1c5948238806f 0x2c00781bb1bea)) (q (w 0xdc04281008083 0x70407c81ef0a4e 0x2c0078013047a 0x4fc2938100806f) (w 0x46a021c00b1ae2 0x2840514047857e 0x11643d887b90f66 0x1eec00387b70f8a))) (q (q (w 0x1f1c4c680468093 0x872025c7b3008f 0x2394025823b118e 0x91411287bd0be2) (w 0x33240318ded0f82 0x1164024816500a2 0x1edc00780130f8a 0x1eec0058091000e)) (q (w 0x10402340498f62 0x23943e087090f2a 0x24400780130022 0x1243d887bb0f66) (w 0x10c01940118016 0xdc3e087090f2a 0x1ecc04880110062 0x2c02487b10f76))))))) (q (q (q (q (q (q (w 0x37b439b80c88067 0x14466480630022 0x1eec024803302ca 0x2440078013000e) (w 0x18c1af40118016 0x4c0038165003a 0x12d41094033801e 0x2b0c3e2879508b2)) (q (w 0x3c00987bb0f72 0x4401980070f6e 0x460078011051e 0x1c02019c24300b9) (w 0x84057898701e6 0x2c00780070362 0x2c00880910526 0x45a010c00f0026))) (q (q (w 0x35c40ea4037905a 0xae40c040438016 0x1cc4bc82b1023e 0x74c00580510c4a) (w 0x1bbc3558044808f 0x14f4023844f0a0a 0x20b43d98051011e 0x256c005809103a6)) (q (w 0x3c009828d0086 0x6ca021c0110042 0x1c08180e5049a 0xa52023c00b001e) (w 0x582024c00b023a 0x66401d80470c42 0x4c00581d30092 0x363201dc011001e)))) (q (q (q (w 0x10c5c0803b00c6 0x1c04881d3105a 0x3c0088013051a 0x242010c00b0042) (w 0x4c16981d3006e 0x2c0088021001e 0x33a400d85268043 0x74c0058007039a)) (q (w 0x7c4484813a8037 0x6c046832300fa 0x4c005809103a6 0xde0108011001e) (w 0x8ec49680b905fd 0x6c191802b1212 0xdc0e982d30122 0x4400780130042))) (q (q (w 0x4401f87bb0016 0x1ecc0288d788023 0x86133801b8016 0x2c2d180bd0065) (w 0xce008800f0026 0x6c0ec826b0f89 0x1edc00587b300a2 0x340108033000e)) (q (w 0x59a00dc011001e 0x86007828d0016 0x3c05d84870375 0x108418540338016) (w 0x13dc00d80210066 0x2c028800f001a 0x1ec200dc7bb0022 0x332417f402199c6))))) (q (q (q (q (w 0xb435580888067 0x127417d860e806f 0xf6462485850952 0x2c5c0eb840d0202) (w 0x4c005800700be 0xee00884f7001e 0x5fc0118aa502bd 0xcc32081ef001e)) (q (w 0x280432081f503f6 0x3c00984d505be 0xec458840238022 0xce2568b150a0e) (w 0xa0201fccd70f61 0xfc3fc8765077a 0x4bc3ee403f8f6e 0x13a401980090087))) (q (q (w 0x234c0bf806f0266 0x6c27b81e3007e 0x8f400887c7000e 0x10a019c00f0026) (w 0x4cc51f8009162a 0x594664813d00de 0x3c009823d0066 0x34ba019c01b0022)) (q (w 0x16340e28555117a 0x1f041728ab1064e 0x1ec43e287b50f7e 0xcc3b5870d0e7a) (w 0x4427b80230f8e 0x8e3dd801b0076 0xce005810f05a1 0x4c04b810f0041)))) (q (q (q (w 0x2c02087c7001e 0x1eec00880230036 0x1a8449280048037 0x127432081f7033a) (w 0x1cdc2c3807506a2 0x1443d981d70b3a 0x3c009800b001a 0x1c3db801109ee)) (q (w 0x13544e140058036 0x14c002c011000a 0x116402b40218016 0x13dc247800b0f8a) (w 0x6c00387b70022 0x1eec011c7c71992 0x4bc57d4005800a 0x2404080a501e6))) (q (q (w 0x5fc11d80ff027a 0x3c0098021000a 0x3e2002c00b0022 0x44007801307f6) (w 0xee00d80050043 0x15fc65840238046 0xfb42f881c112a6 0x1f041a586190486)) (q (w 0x1dac15486d10e56 0x1ed43de845903c6 0x4c00580230f8a 0x1c3db84f7001e) (w 0xec3e380050036 0xc4002c7bb0022 0x4c12180f88047 0x2c9c1fe403b801e)))))) (q (q (q (q (q (w 0x314664803b0842 0x7b436286d111a6 0x1ef43968a0703c6 0x13dc247800b001e) (w 0x843e380070f6e 0x4400d80050046 0xacc11240058f76 0x13dc005834b07da)) (q (w 0x28da010c1e30da2 0x1edc3e2802108b2 0x440028527000e 0x3c14680218036) (w 0x54c02b87c68047 0x3c0f6834b07da 0x149c3db848f0016 0x1c01181e30da2))) (q (q (w 0x6c00884f7000a 0x402011c7bb0042 0x1eea01dc00b1ae2 0x8c018803b021e) (w 0x6c00285270042 0x4dc0bb40058016 0x26409c8c2d0012 0x3c009800b000e)) (q (w 0x2ca004c01109ee 0x1c3db87c508b2 0x83200dc7bb0f66 0x8600780130016) (w 0x21c38d806d12f1 0x74c2ba8d8d0476 0x4400780130016 0x2ec3f880330047)))) (q (q (q (w 0x1ecc01e825f089e 0x4427b800f0026 0x1400d800b0042 0x1dc3ae40218f76) (w 0x7b412f80c5077a 0x2c007872d140e 0x1edc00884f7091e 0x1400480070042)) (q (w 0x1419b87bb0036 0xc2a002c00f0026 0xc0447e81f90556 0x4c006823f0316) (w 0x1400884f7001e 0x8c3c08b7a8013 0x4c00b80090072 0x1edc00884f7001e))) (q (q (w 0xa3c3dd8005000e 0xbaa004c005001e 0x1eec3e282ab18f2 0x5c47e81f90f8e) (w 0x7411f828f19f6 0x143db800902ca 0x1c009801109ee 0xd401b4005801e)) (q (w 0x25f43e04009800a 0x63c005802511ca 0x1ed427787b9001e 0x1401a87c709e6) (w 0x7c12385c6801b 0xa3c1744011800a 0x69c2a580110027 0x1eb400687bd0ae2))))) (q (q (q (q (w 0x1f1c0a387951586 0x1ee43d887af0f6a 0x1db40e887050df2 0x1c3db800900b6) (w 0xd4277800b001e 0x342004c00509e6 0xe00580050006 0x31f2008c0270009)) (q (w 0x72408b887d0a36 0x268c02282b90446 0x1ebc3d987b51af2 0x1db438281cb0006) (w 0x1ee4004802d0d56 0x2c47284f309de 0x30dc2e24017800a 0x88c5d782830ce2))) (q (q (w 0x5c4d1825d0f5a 0x14b466288e502da 0x1ebc3d987b5003e 0x1db438281cb0006) (w 0x243e3802d0d56 0x13cc00584ef006a 0x88c6154017800a 0x1ecc6bc89a30572)) (q (w 0x140e580030f5e 0x23ba00dc0090016 0x1401a800b1946 0x134127820e803b) (w 0x74242851905a6 0x1eb40d3869d0a36 0x1be400b87bd0036 0xb40e887af0d26)))) (q (q (q (w 0x72c3d981830006 0x2c004801f001e 0x13cc3da80070f6e 0x12145ca4017800a) (w 0x146c0008519163a 0x1ee400f8cc505ea 0x63c00887ed0f6a 0x1db43828009001e)) (q (w 0x13bc01a801700b6 0x6e00284f30016 0x6c3de81a70025 0x1eb40e880110df2) (w 0x5c02d87ed0f5e 0x13cc00780070012 0x165c4db4009800a 0x1424189f1003e))) (q (q (w 0x13641824013801e 0x5e00280350016 0x5c28c89db02c1 0xd400f84ef0016) (w 0x5e0048165000a 0x6e002803506d9 0x6c2e3854b0559 0x5428c844f0f8a)) (q (w 0x594002801f1622 0x3154181401b8012 0x6c3e082f515fa 0x1ee42968cc511ca) (w 0x1db438287c50f6a 0x13cc005802d0d56 0x1f1c3d882bf09de 0x6e00287b3006a)))))))) (q (q (q (q (q (w 0x162c03480cd0b81 0x4c28c84ad082a 0x1ecc3e38165003e 0x13bc01a81d10df2) (w 0x6c39687bd0f62 0x13cc00380090f6e 0x374c3ae4013800a 0xc4c0148075013a)) (q (w 0x7c00987bf02da 0x72c00487b702ca 0x2c00387b50f72 0x6c3de84ef09e6) (w 0x19b435a4013800a 0x640bd845308ba 0x153428d8b0f1a4a 0x1ef400987c10256))) (q (q (w 0x13f400781050036 0x72c0a180090f6e 0x1f143d987c70f6a 0x1cac38681e30da2) (w 0x1c0e886f90ed6 0x1401a84f30016 0x152c22782ac8027 0x162c00a85c10a32)) (q (w 0x5b417a85771622 0x59400f8cc511ca 0xd43dc800b0012 0x1427987b509de) (w 0x1a7401587ac8033 0x146c00c87bd0256 0x4c00180170f5e 0x1db40e887050df2)))) (q (q (q (w 0x72c00387b70f8a 0x1427987b50016 0x2a4c41084148007 0xd43e3800b198a) (w 0x121428c84ad0f66 0x1400f800f0006 0x1892009c00902ca 0x17c40618017819a)) (q (w 0x74448186f90c66 0x4c3de872d0eda 0x13cc00387b7057e 0x1ecc01a87c709de) (w 0x121428c84d9095a 0x59400f800f0006 0x1400581cb0012 0x239416e80608027))) (q (q (w 0x1f1c3da87b90f6e 0x121428c80150666 0x59400f800f0006 0x1db438286d70012) (w 0xd400380130f62 0x14279800b09de 0x2c840fa8c068033 0x5400581cb09b2)) (q (w 0x3c00184850a32 0x140048165003e 0x2c1c0358016802b 0x121428c892d0c5e) (w 0x59400f800f0006 0x4c3d881d10df2 0x1ef4277800b0396 0x243db80190e5a))))) (q (q (q (w 0x4e00284f3000e 0x149c3df802f02dd 0x6400a87c10026 0xc2428519095a) (w 0x7c005800f0f8e 0x240b28005006a 0x25f429181148007 0x1eb433887c1001a)) (q (w 0x5f456186690022 0x1f143d881470f2a 0x1be43dc87b50f8e 0x4143b681d10e0a) (w 0x13bc27e800b001e 0xbb400284f3006a 0x1c00487b70006 0x2c745ca8518801b))) (q (q (w 0x331417a851b0002 0x31bc3f6801f0016 0x1ee40b2800d0022 0x13bc01a876d0e0a) (w 0x24001805b000a 0x1ef40d382e88003 0x440e886f90002 0x13cc00687ed0f5a)) (w 0xc02d87af000a 0x3c001828f000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h64 h79 h86 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088325 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4073,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1131,Z2096,Z2992⟩,⟨(R Z322 u15 15),(R u92 Z1370 92),Z2266,Z3536⟩,⟨(R Z559 u79 79),(R (R Z1656 u95 95) u128 128),Z2450,Z3800⟩,⟨Z815,(R u34 Z1917 34),Z2736,Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),(R u92 Z3113 92)⟩,⟨Z377,(R Z1469 u61 61),Z2309,Z3614⟩,⟨Z624,Z1780,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3839⟩,⟨Z922,(R (R Z1983 u47 47) u55 55),Z2793,Z3952⟩⟩,⟨⟨⟨Z194,Z4139,Z194,Z194⟩,Z1217,(R u111 Z2197 111),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z424 1),Z1506,Z2344,Z3683⟩,⟨(R Z670 u79 79),(R u98 Z1828 98),Z2636,Z3875⟩,⟨(R u18 Z973 18),Z2025,(R (R Z2906 u119 119) u128 128),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1273,Z2233,Z3385⟩,⟨(R (R Z506 u66 66) u90 90),(R u63 Z1557 63),Z2374,Z3756⟩,⟨Z722,(R Z1877 u33 33),Z2679,Z3901⟩,⟨Z1064,Z2057,Z2948,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4077,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1141,Z2109,(R (R Z3013 u90 90) u114 114)⟩,⟨Z333,(R u92 Z1426 92),Z2272,Z3546⟩,⟨(R Z588 u28 28),(R u98 Z1736 98),(R (R Z2460 u47 47) u64 64),Z3808⟩,⟨Z819,(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u98 Z2160 98),Z3194⟩,⟨Z388,Z1478,(R u111 Z2317 111),Z3618⟩,⟨Z638,Z1791,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z937,(R u111 Z1993 111),(R Z2800 u114 114),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u86 Z1224 86),(R u111 Z2209 111),Z3319⟩,⟨(R u65 Z443 65),Z1516,Z2357,Z3706⟩,⟨Z680,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨Z1023,Z2031,(R Z2911 u128 128),Z4018⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1282 u81 81) u90 90),Z2241,Z3469⟩,⟨Z516,(R u63 Z1568 63),Z2378,Z3761⟩,⟨Z789,Z1894,(R (R Z2696 u84 84) u114 114),Z3907⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2061,(R (R Z2961 u123 123) u125 125),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4105,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1155 u55 55),(R Z2116 u97 97),Z3071⟩,⟨(R Z348 u79 79),(R u92 (R (R Z1441 u84 84) u90 90) 92),Z2283,Z3575⟩,⟨(R u92 Z603 92),Z1751,(R u111 Z2466 111),Z3828⟩,⟨Z823,(R u98 Z1944 98),Z2767,Z3938⟩⟩,⟨⟨⟨Z147,Z4128,Z147,Z147⟩,Z1200,Z2170,(R (R Z3199 u61 61) u64 64)⟩,⟨Z401,(R (R Z1495 u95 95) u125 125),Z2331,Z3633⟩,⟨Z652,(R Z1798 u97 97),Z2604,Z3861⟩,⟨Z961,Z2011,Z2878,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4161,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,Z2224,Z3328⟩,⟨(R u65 Z450 65),Z1530,Z2363,Z3722⟩,⟨Z704,Z1852,Z2654,Z3883⟩,⟨(R (R Z1044 u17 17) u22 22),Z2045,Z2922,Z4034⟩⟩,⟨⟨(R u86 Z293 86),(R u18 Z1306 18),Z2254,Z3489⟩,⟨Z532,(R (R Z1628 u28 28) u64 64),(R u127 (R u111 Z2414 111) 127),Z3765⟩,⟨Z793,(R Z1901 u97 97),Z2706,Z3913⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2067,Z2965,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4111,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨Z353,Z1447,(R (R Z2302 u47 47) u61 61),Z3593⟩,⟨(R u92 Z610 92),Z1764,(R Z2487 u128 128),Z3832⟩,⟨(R Z827 u79 79),Z1958,(R u86 Z2783 86),Z3946⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4132,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u86 Z1210 86),(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨Z405,Z1500,Z2337,Z3661⟩,⟨Z664,(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R (R Z965 u81 81) u84 84),Z2017,(R (R Z2884 u55 55) u64 64),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1248,Z2229,Z3339⟩,⟨Z486,(R u86 Z1540 86),Z2368,Z3737⟩,⟨Z718,Z1866,(R Z2670 u50 50),Z3895⟩,⟨(R u86 Z1057 86),Z2053,(R (R Z2935 u59 59) u61 61),Z4041⟩⟩,⟨⟨Z307,(R (R Z1364 u28 28) u59 59),Z2259,Z3500⟩,⟨Z547,(R (R Z1632 u28 28) u64 64),(R u127 (R u111 Z2425 111) 127),Z3787⟩,⟨Z797,(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2083,Z2977,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1134,Z2100,Z2994⟩,⟨Z329,(R u92 Z1375 92),Z2267,Z3540⟩,⟨(R Z564 u79 79),(R u34 Z1719 34),(R (R Z2456 u47 47) u64 64),Z3801⟩,⟨Z816,(R u34 Z1922 34),(R (R Z2747 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R u98 Z2152 98),(R u92 Z3117 92)⟩,⟨Z381,(R Z1470 u61 61),Z2311,Z3615⟩,⟨Z626,Z1781,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3840⟩,⟨Z926,(R (R Z1984 u47 47) u55 55),(R u86 Z2794 86),Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,(R u111 Z2201 111),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z437 65),Z1507,Z2345,Z3684⟩,⟨Z671,(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u18 Z974 18),Z2026,(R (R Z2907 u119 119) u128 128),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z244,Z1274,Z2235,Z3399⟩,⟨(R (R Z509 u66 66) u90 90),(R u63 Z1560 63),Z2375,Z3758⟩,⟨Z723,Z1881,Z2681,Z3902⟩,⟨Z1065,Z2058,Z2958,Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R Z1151 u55 55),(R Z2112 u97 97),(R (R Z3015 u90 90) u114 114)⟩,⟨Z336,(R u92 Z1427 92),Z2274,Z3553⟩,⟨(R Z590 u28 28),(R u98 Z1739 98),(R u111 Z2462 111),Z3816⟩,⟨Z820,(R u98 Z1938 98),Z2753,Z3931⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u98 Z2161 98),Z3195⟩,⟨Z395,Z1479,(R Z2327 u125 125),Z3619⟩,⟨(R Z639 u15 15),Z1792,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨(R Z938 u17 17),(R u111 Z1999 111),Z2859,Z3960⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4157,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1228,(R u111 Z2214 111),Z3321⟩,⟨(R u65 Z446 65),Z1519,Z2358,Z3716⟩,⟨Z691,(R u98 Z1839 98),Z2647,Z3880⟩,⟨Z1037,Z2040,Z2912,Z4019⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1285 u81 81) u90 90),Z2242,Z3473⟩,⟨Z521,(R u63 Z1571 63),Z2379,Z3762⟩,⟨Z790,Z1898,(R (R Z2697 u84 84) u114 114),Z3908⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2062,(R Z2962 u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,Z2117,Z3085⟩,⟨(R Z350 u79 79),(R u92 (R (R Z1442 u84 84) u90 90) 92),(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨(R u92 Z605 92),Z1752,(R u111 Z2470 111),Z3829⟩,⟨(R Z824 u79 79),(R u98 Z1948 98),(R (R Z2776 u22 22) u50 50),Z3939⟩⟩,⟨⟨⟨Z172,Z4129,Z172,Z172⟩,Z1201,Z2174,(R (R Z3200 u61 61) u64 64)⟩,⟨Z402,(R (R Z1496 u95 95) u125 125),Z2332,Z3639⟩,⟨Z653,Z1799,(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨Z962,Z2013,(R (R Z2880 u55 55) u64 64),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4162,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1239,Z2226,Z3333⟩,⟨(R u65 Z452 65),(R u86 Z1534 86),Z2364,Z3724⟩,⟨Z706,Z1854,Z2655,Z3884⟩,⟨(R u86 Z1051 86),Z2047,Z2932,Z4035⟩⟩,⟨⟨(R Z295 u66 66),Z1341,Z2255,Z3495⟩,⟨Z541,(R (R Z1629 u28 28) u64 64),(R u127 (R u111 Z2416 111) 127),Z3773⟩,⟨Z794,(R Z1903 u97 97),Z2710,Z3914⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2070,Z2966,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1178 u119 119),(R u34 Z2134 34),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨Z361,Z1453,(R u111 Z2303 111),Z3595⟩,⟨(R u92 Z611 92),Z1765,Z2488,Z3833⟩,⟨(R Z828 u79 79),Z1959,Z2787,Z3949⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4135,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 Z1211 86),(R (R Z2193 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z406,Z1501,Z2339,Z3668⟩,⟨(R Z666 u79 79),(R u34 Z1813 34),Z2623,Z3868⟩,⟨(R (R Z966 u81 81) u84 84),Z2019,Z2897,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1251,Z2230,Z3341⟩,⟨Z489,(R u86 Z1541 86),Z2369,Z3738⟩,⟨Z719,Z1867,(R Z2671 u50 50),Z3896⟩,⟨(R u86 Z1058 86),Z2054,(R (R Z2938 u59 59) u61 61),Z4044⟩⟩,⟨⟨Z310,(R (R Z1366 u28 28) u59 59),Z2261,Z3517⟩,⟨Z548,(R u92 Z1643 92),(R u111 (R Z2430 u79 79) 111),Z3789⟩,⟨(R Z799 u15 15),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2088 u33 33),Z2978,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,Z2102,Z2997⟩,⟨Z330,Z1381,Z2268,Z3542⟩,⟨Z565,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2458 u47 47) u64 64),Z3803⟩,⟨Z817,(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z383,(R Z1471 u61 61),(R u111 Z2313 111),Z3616⟩,⟨Z628,Z1782,Z2525,Z3848⟩,⟨Z934,Z1988,(R u86 Z2795 86),Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4153,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u86 Z1222 86),(R u111 Z2203 111),Z3317⟩,⟨(R u65 Z440 65),Z1510,Z2355,Z3686⟩,⟨Z674,(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨(R u18 Z983 18),Z2027,(R (R Z2909 u119 119) u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z273 u2 2) u22 22),Z1277,Z2236,Z3439⟩,⟨(R (R Z510 u66 66) u90 90),(R u63 Z1562 63),Z2376,Z3759⟩,⟨Z777,Z1886,Z2690,Z3903⟩,⟨Z1069,Z2059,(R (R Z2959 u123 123) u125 125),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1153 u55 55),(R Z2114 u97 97),(R (R Z3016 u90 90) u114 114)⟩,⟨Z342,(R u92 Z1430 92),Z2275,Z3572⟩,⟨Z593,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u111 Z2463 111),Z3826⟩,⟨Z821,(R u98 Z1942 98),Z2755,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u98 Z2163 98),Z3196⟩,⟨Z398,Z1490,Z2329,Z3620⟩,⟨Z650,(R Z1794 u97 97),Z2594,Z3859⟩,⟨(R Z940 u17 17),(R u111 Z2002 111),Z2872,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z218,Z4158,Z218,Z218⟩,(R Z1233 u84 84),(R Z2220 u123 123),Z3325⟩,⟨(R u65 Z447 65),(R u86 Z1528 86),Z2361,Z3718⟩,⟨Z701,(R u98 Z1841 98),Z2652,Z3881⟩,⟨Z1038,Z2043,Z2920,Z4024⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1286 u81 81) u90 90),Z2252,Z3475⟩,⟨Z522,Z1606,Z2380,Z3763⟩,⟨Z791,(R Z1899 u97 97),(R (R Z2699 u84 84) u114 114),Z3909⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2064,(R Z2963 u125 125),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4109,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,(R u34 Z2119 34),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z351 u79 79),(R u92 (R (R Z1444 u84 84) u90 90) 92),(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨(R u92 Z607 92),Z1754,Z2474,Z3830⟩,⟨(R Z825 u79 79),(R u98 Z1949 98),Z2781,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z4130,Z176,Z176⟩,Z1202,Z2179,(R (R Z3201 u61 61) u64 64)⟩,⟨Z403,(R (R Z1497 u95 95) u125 125),Z2333,Z3641⟩,⟨Z654,(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨Z963,Z2014,(R (R Z2881 u55 55) u64 64),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,Z2227,Z3335⟩,⟨Z455,(R u86 Z1535 86),Z2365,Z3733⟩,⟨Z707,Z1855,Z2664,Z3885⟩,⟨(R u86 Z1052 86),Z2051,(R (R Z2933 u59 59) u61 61),Z4038⟩⟩,⟨⟨Z300,Z1355,Z2257,Z3496⟩,⟨Z542,(R Z1630 u64 64),(R u127 (R u111 Z2420 111) 127),Z3774⟩,⟨Z795,(R Z1904 u97 97),Z2719,Z3915⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2076,Z2971,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4113,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3111⟩,⟨Z362,Z1455,(R u111 Z2304 111),Z3596⟩,⟨Z613,(R Z1769 u33 33),Z2499,Z3835⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R Z1979 u47 47) u55 55),(R u86 Z2788 86),Z3950⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4136,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 Z1212 86),(R (R Z2195 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z421 1),Z1503,Z2341,Z3680⟩,⟨(R Z667 u79 79),(R u98 Z1826 98),Z2624,Z3873⟩,⟨(R (R Z967 u81 81) u84 84),Z2020,Z2901,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,Z2231,Z3368⟩,⟨Z492,Z1542,Z2370,Z3739⟩,⟨Z720,Z1868,(R Z2673 u50 50),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u86 Z1059 86),Z2055,Z2946,Z4045⟩⟩,⟨⟨Z316,(R Z1367 u59 59),Z2262,Z3524⟩,⟨Z554,(R u92 Z1644 92),Z2435,Z3794⟩,⟨(R Z800 u15 15),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u86 Z1126 86),(R Z2089 u33 33),(R Z2989 u50 50),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1137,Z2106,Z3003⟩,⟨Z332,(R (R Z1393 u95 95) u123 123),Z2269,Z3543⟩,⟨Z572,(R u98 Z1735 98),(R (R Z2459 u47 47) u64 64),Z3806⟩,⟨Z818,(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,(R u98 Z2157 98),Z3177⟩,⟨Z386,(R Z1473 u61 61),(R u111 Z2315 111),Z3617⟩,⟨Z637,Z1789,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3849⟩,⟨Z935,Z1991,(R u86 Z2799 86),Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u86 Z1223 86),(R u111 Z2207 111),Z3318⟩,⟨(R u65 Z441 65),Z1513,Z2356,Z3697⟩,⟨Z675,(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨(R u18 Z986 18),Z2028,(R (R Z2910 u119 119) u128 128),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z275,Z1280,Z2240,Z3445⟩,⟨Z512,(R u63 Z1566 63),Z2377,Z3760⟩,⟨Z788,Z1888,(R (R Z2695 u84 84) u114 114),Z3906⟩,⟨(R Z1075 u81 81),Z2060,(R (R Z2960 u123 123) u125 125),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u55 55),(R Z2115 u97 97),(R (R Z3017 u90 90) u114 114)⟩,⟨Z345,(R u92 Z1439 92),Z2276,Z3574⟩,⟨(R u92 Z597 92),Z1746,(R u111 Z2465 111),Z3827⟩,⟨Z822,(R u98 Z1943 98),Z2761,Z3936⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,Z1199,Z2166,(R (R Z3198 u61 61) u64 64)⟩,⟨Z400,(R Z1494 u95 95),Z2330,Z3632⟩,⟨Z651,(R Z1795 u97 97),Z2598,Z3860⟩,⟨Z960,(R Z2007 u119 119),Z2875,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1235,Z2223,Z3327⟩,⟨(R u65 Z449 65),Z1529,Z2362,Z3719⟩,⟨Z703,Z1850,Z2653,Z3882⟩,⟨Z1039,Z2044,Z2921,Z4030⟩⟩,⟨⟨(R u86 Z287 86),(R u18 Z1297 18),Z2253,Z3488⟩,⟨Z528,Z1620,(R u127 (R u111 Z2411 111) 127),Z3764⟩,⟨Z792,(R Z1900 u97 97),Z2700,Z3912⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2065,(R (R Z2964 u123 123) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u34 Z2122 34),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨(R Z352 u79 79),(R u92 (R (R Z1446 u84 84) u90 90) 92),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨(R u92 Z608 92),Z1763,Z2476,Z3831⟩,⟨(R Z826 u79 79),Z1955,Z2782,Z3945⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,(R Z1205 u22 22),Z2185,Z3220⟩,⟨Z404,(R (R Z1499 u95 95) u125 125),Z2335,Z3642⟩,⟨Z663,(R u34 Z1803 34),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R (R Z964 u81 81) u84 84),Z2016,(R (R Z2883 u55 55) u64 64),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4164,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,Z2228,Z3337⟩,⟨Z471,Z1536,Z2367,Z3735⟩,⟨Z713,Z1860,Z2665,Z3886⟩,⟨(R u86 Z1053 86),Z2052,(R (R Z2934 u59 59) u61 61),Z4040⟩⟩,⟨⟨Z304,(R (R Z1363 u28 28) u59 59),Z2258,Z3498⟩,⟨Z546,(R (R Z1631 u28 28) u64 64),(R u127 (R u111 Z2422 111) 127),Z3784⟩,⟨Z796,Z1905,(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2080,Z2972,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),(R u92 Z3112 92)⟩,⟨Z375,Z1464,(R u111 Z2306 111),Z3613⟩,⟨Z618,Z1778,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837⟩,⟨Z917,(R (R Z1982 u47 47) u55 55),(R u86 Z2789 86),Z3951⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4137,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1216,(R (R Z2196 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1504,Z2343,Z3682⟩,⟨(R Z668 u79 79),(R u98 Z1827 98),Z2630,Z3874⟩,⟨(R u18 Z971 18),Z2021,Z2904,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1259 u17 17),Z2232,Z3380⟩,⟨Z498,(R u86 Z1546 86),Z2371,Z3742⟩,⟨Z721,Z1872,Z2678,Z3900⟩,⟨Z1063,Z2056,Z2947,Z4046⟩⟩,⟨⟨Z319,(R u92 Z1369 92),Z2265,Z3525⟩,⟨Z558,(R u92 Z1649 92),Z2448,Z3799⟩,⟨Z814,(R u34 Z1916 34),Z2733,Z3923⟩,⟨Z1129,Z2093,(R Z2991 u50 50),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
