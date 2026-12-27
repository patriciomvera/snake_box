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
private def s1640158 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1080994218401956012) (lf 1138823) (lf 1138823)) (node (lf 15906218155) (lf 3547567) (lf 15906218155) (lf 15906218155)) (node (lf 68723570860061) (lf 123157785346106) (lf 68723570860061) (lf 68723570860061)) (lf 136904298930377)) (node (node (lf 918828891648401546) (lf 133605831098546) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607919) (lf 3457383) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557105825) (lf 128657893703776) (lf 106115557105825) (lf 106115557105825)) (lf 8265136760400524181660)) (node (node (lf 981870491076804746) (lf 139104664527037) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1548469) (lf 1245208) (lf 1548469) (lf 1548469)) (lf 981897982156300426) (lf 16242262243)) (node (node (lf 1035927981128999046) (lf 794689) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16711590041) (lf 1917034) (lf 16711590041) (lf 16711590041)) (lf 132505178546321) (lf 132506789159081))) (node (node (node (lf 9597689991) (lf 132506990739664) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 3408215) (lf 15906349229) (lf 15906349229)) (node (lf 139101174472891) (lf 136351925076026) (lf 139101174472891) (lf 139101174472891)) (lf 1558295504352788506)) (node (node (lf 927837190414786698) (lf 136905641320629) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 132504104607913) (lf 3482023) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745097) (lf 128658296356966) (lf 1745097) (lf 1745097)) (lf 1843407)) (node (node (lf 123708011454621) (lf 139104597409980) (lf 123708011454621) (lf 123708011454621)) (node (lf 1499191) (lf 113260167282716) (lf 1499191) (lf 1499191)) (lf 8707854109071898132620) (lf 1612345298024710182)) (node (node (lf 1450153) (lf 3547567) (lf 1450153) (lf 1450153)) (node (lf 16711491737) (lf 2064508) (lf 16711491737) (lf 16711491737)) (lf 981902380739747986) (lf 129758144315562))) (node (node (node (lf 900812294652502150) (lf 1085497268139327664) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 96768768688294) (lf 3539287) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115557138589) (lf 126456722931776) (lf 106115557138589) (lf 106115557138589)) (lf 139103322218715)) (node (node (lf 12013756563) (lf 139104933028021) (lf 12013756563) (lf 12013756563)) (node (lf 133602945179827) (lf 3539315) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630687948871) (lf 136355146301546) (lf 56630687948871) (lf 56630687948871)) (lf 15101304993)) (node (node (lf 1417385) (lf 1024113) (lf 1417385) (lf 1417385)) (node (lf 1396146124410372118) (lf 1490998) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1504245711217672206) (lf 127008761233574)) (node (node (lf 1400875) (lf 3408183) (lf 1400875) (lf 1400875)) (node (lf 1414163272303001642) (lf 119858981978166) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 16443482325) (lf 132507057873101))) (node (node (node (lf 10403045515) (lf 1666395090623021106) (lf 10403045515) (lf 10403045515)) (node (lf 106114751783085) (lf 3490139) (lf 106114751783085) (lf 106114751783085)) (node (lf 139101174472861) (lf 138552290541646) (lf 139101174472861) (lf 139101174472861)) (lf 139103322218701)) (node (node (lf 963870386017198226) (lf 136905641238745) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1089971177462849682) (lf 100065222246416) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15638012041) (lf 138555109113976) (lf 15638012041) (lf 15638012041)) (lf 1859683)) (node (node (lf 56628540203047) (lf 991329) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711688375) (lf 1753174) (lf 16711688375) (lf 16711688375)) (lf 132505178595473) (lf 136904835915977)) (node (node (lf 1053937981860438154) (lf 3440955) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103366643826858) (lf 136351656640566) (lf 103366643826858) (lf 103366643826858)) (lf 1777753) (lf 139104396091565)))) (node (node (node (node (lf 1204359) (lf 1135037413930401964) (lf 1204359) (lf 1204359)) (node (lf 12685025453) (lf 3440975) (lf 12685025453) (lf 12685025453)) (node (lf 106115557187765) (lf 126456320278586) (lf 106115557187765) (lf 106115557187765)) (lf 136904298930329)) (node (node (lf 1171471) (lf 2007157) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 3506535) (lf 106114751766673) (lf 106114751766673)) (node (lf 12953460897) (lf 131956428636256) (lf 12953460897) (lf 12953460897)) (lf 9298154428528259072156)) (node (node (lf 8117414157133615939732) (lf 139104664395965) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1482901) (lf 102264782405656) (lf 1482901) (lf 1482901)) (lf 14832771277) (lf 1892455)) (node (node (lf 11879653543) (lf 3449251) (lf 11879653543) (lf 11879653543)) (node (lf 12953395353) (lf 1966192) (lf 12953395353) (lf 12953395353)) (lf 132506252353681) (lf 1630362445917274154))) (node (node (node (lf 11208351879) (lf 132506990739632) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 3424599) (lf 1433647) (lf 1433647)) (node (lf 139100906021045) (lf 138550948364346) (lf 139100906021045) (lf 139100906021045)) (lf 121510733439131)) (node (node (lf 927837190414786694) (lf 139104664576213) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132504104607889) (lf 3391859) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745101) (lf 136354877866086) (lf 1745101) (lf 1745101)) (lf 1843297)) (node (node (lf 123708011454617) (lf 139104597278908) (lf 123708011454617) (lf 123708011454617)) (node (lf 170427993702438) (lf 119857237147676) (lf 170427993702438) (lf 170427993702438)) (lf 1695823) (lf 127558852821190)) (node (node (lf 15637815465) (lf 3408175) (lf 15637815465) (lf 15637815465)) (node (lf 864791196094234776) (lf 136351119769646) (lf 864791196094234776) (lf 864791196094234776)) (lf 14832804051) (lf 129207784521898))) (node (node (node (lf 900812294652559497) (lf 1990771) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 96768768688270) (lf 3391835) (lf 96768768688270) (lf 96768768688270)) (node (lf 139101174472885) (lf 138551351017536) (lf 139101174472885) (lf 139101174472885)) (lf 139103053766869)) (node (node (lf 14161240211) (lf 1135043461982863540) (lf 14161240211) (lf 14161240211)) (node (lf 133602810945683) (lf 3449251) (lf 133602810945683) (lf 133602810945683)) (node (lf 1035945575865450695) (lf 138554169589866) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15101272225)) (node (node (lf 1482925) (lf 1024097) (lf 1482925) (lf 1482925)) (node (lf 12953510069) (lf 1523770) (lf 12953510069) (lf 12953510069)) (lf 1712209) (lf 1908841)) (node (node (lf 58827831894059) (lf 3424567) (lf 58827831894059) (lf 58827831894059)) (node (lf 1414163272303001626) (lf 126456051843126) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 1540279456911474758) (lf 132507057873069))) (node (node (node (lf 11476787339) (lf 134156727894226) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 3539291) (lf 132503030849709) (lf 132503030849709)) (node (lf 9298010295745849426076) (lf 138552827412566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139103322218653)) (node (node (lf 963870386017198214) (lf 16712114409) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1482931) (lf 119856431841296) (lf 1482931) (lf 1482931)) (lf 1663051) (lf 63229100089443)) (node (node (lf 127005338443943) (lf 991297) (lf 127005338443943) (lf 127005338443943)) (node (lf 16711606441) (lf 1785946) (lf 16711606441) (lf 16711606441)) (lf 132506252353741) (lf 136904835915945)) (node (node (lf 1053944578930204810) (lf 3473723) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103366643826842) (lf 138550679928886) (lf 103366643826842) (lf 103366643826842)) (lf 66526426882073) (lf 132507057627309)))) (node (node (node (node (lf 1204363) (lf 132507057856721) (lf 1204363) (lf 1204363)) (node (lf 15906250925) (lf 3457359) (lf 15906250925) (lf 15906250925)) (node (lf 106115557187757) (lf 128655343566906) (lf 106115557187757) (lf 106115557187757)) (lf 1558296054712647706)) (node (node (lf 43433863553039) (lf 139104933028083) (lf 43433863553039) (lf 43433863553039)) (node (lf 132504104607917) (lf 3391851) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115489988768) (lf 136354475212896) (lf 106115489988768) (lf 106115489988768)) (lf 1843419)) (node (node (lf 8117414157133615890572) (lf 139104127525053) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2007221) (lf 1277980) (lf 2007221) (lf 2007221)) (lf 15906513101) (lf 1612345848116297798)) (node (node (lf 1384615) (lf 3482023) (lf 1384615) (lf 1384615)) (node (lf 16711688361) (lf 1982578) (lf 16711688361) (lf 16711688361)) (lf 1728595) (lf 129758144512202))) (node (node (node (lf 13356032135) (lf 132506990543024) (lf 13356032135) (lf 13356032135)) (node (lf 1360113478899417102) (lf 3473751) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 139100906021037) (lf 113262583201856) (lf 139100906021037) (lf 139100906021037)) (lf 1810525)) (node (node (lf 7674638256168252850316) (lf 139104664576181) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 63225878470707) (lf 3424627) (lf 63225878470707) (lf 63225878470707)) (node (lf 14228750536) (lf 138553901154406) (lf 14228750536) (lf 14228750536)) (lf 15101305049)) (node (node (lf 123708011454609) (lf 139104060407996) (lf 123708011454609) (lf 123708011454609)) (node (lf 170427993702422) (lf 126454307012636) (lf 170427993702422) (lf 170427993702422)) (lf 1504246261309063182) (lf 127558852821158)) (node (node (lf 1908905) (lf 3506479) (lf 1908905) (lf 1908905)) (node (lf 1116992775226982552) (lf 102266795671606) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 16443416787) (lf 1941613))) (node (node (node (lf 10403029131) (lf 1666395641519816786) (lf 10403029131) (lf 10403029131)) (node (lf 96768768655502) (lf 3440987) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115557073053) (lf 119860592590926) (lf 106115557073053) (lf 106115557073053)) (lf 139103053766861)) (node (node (lf 14161436819) (lf 1117027414004367540) (lf 14161436819) (lf 14161436819)) (node (lf 837769598330101906) (lf 3416479) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564335817) (lf 136355548954736) (lf 14564335817) (lf 14564335817)) (lf 15101206689)) (node (node (lf 12081004712) (lf 1024065) (lf 12081004712) (lf 12081004712)) (node (lf 16711606453) (lf 1572928) (lf 16711606453) (lf 16711606453)) (lf 62127843434513) (lf 136905372803303)) (node (node (lf 96218878664843) (lf 3473719) (lf 96218878664843) (lf 96218878664843)) (node (lf 1414163272302936090) (lf 128655075131446) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1540279456911474710) (lf 139104127639725))) (node (node (node (lf 11476885643) (lf 134156727894194) (lf 11476885643) (lf 11476885643)) (node (lf 106114751783081) (lf 3514795) (lf 106114751783081) (lf 106114751783081)) (node (lf 1581121) (lf 126458467762266) (lf 1581121) (lf 1581121)) (lf 139103053717661)) (node (node (lf 1269787) (lf 136905574121688) (lf 1269787) (lf 1269787)) (node (lf 12685058227) (lf 126453501706256) (lf 12685058227) (lf 12685058227)) (lf 58829979639883) (lf 15705358563)) (node (node (lf 819750800968704134) (lf 925793) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12953493657) (lf 1835104) (lf 12953493657) (lf 12953493657)) (lf 132505178579089) (lf 136905372803273)) (node (node (lf 11879686315) (lf 3506491) (lf 11879686315) (lf 11879686315)) (node (lf 103366643761306) (lf 105565599039546) (lf 103366643761306) (lf 103366643761306)) (lf 136904298930391) (lf 139104127393965)))) (node (node (node (node (lf 9799024774) (lf 132506789224625) (lf 9799024774) (lf 9799024774)) (node (lf 12684992653) (lf 3490127) (lf 12684992653) (lf 12684992653)) (node (lf 106115557187741) (lf 131953878499386) (lf 106115557187741) (lf 106115557187741)) (lf 1558296054712582170)) (node (node (lf 927820697673220230) (lf 136905641320661) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 3457387) (lf 132503030833297) (lf 132503030833297)) (node (lf 1679561) (lf 138553498501216) (lf 1679561) (lf 1679561)) (lf 1843415)) (node (node (lf 106113677893777) (lf 139104597410012) (lf 106113677893777) (lf 106113677893777)) (node (lf 16443220149) (lf 100066027552796) (lf 16443220149) (lf 16443220149)) (lf 15906611405) (lf 1612345848116068390)) (node (node (lf 15637749927) (lf 3514795) (lf 15637749927) (lf 15637749927)) (node (lf 16711688345) (lf 2031736) (lf 16711688345) (lf 16711688345)) (lf 63228026216531) (lf 129758144512170))) (node (node (node (lf 7305658333200028598407) (lf 132506722107568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1360113478899384334) (lf 3490135) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 139100906021021) (lf 117660629778496) (lf 139100906021021) (lf 139100906021021)) (lf 68725718605853)) (node (node (lf 7674638256168252833928) (lf 139104933028053) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816619602099) (lf 3506547) (lf 102816619602099) (lf 102816619602099)) (node (lf 1630279) (lf 131957099724906) (lf 1630279) (lf 1630279)) (lf 15101305041)) (node (node (lf 1008894837687255184) (lf 1024121) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 170427993604118) (lf 1425454) (lf 170427993604118) (lf 170427993604118)) (lf 1504246261309030414) (lf 127558852591782)) (node (node (lf 15637749897) (lf 3522863) (lf 15637749897) (lf 15637749897)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (lf 14832836821) (lf 139104396091627))) (node (node (node (lf 11476770955) (lf 1666395641519685682) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 3473755) (lf 1450033) (lf 1450033)) (node (lf 139101174472877) (lf 126457662455886) (lf 139101174472877) (lf 139101174472877)) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 1135043461982617780) (lf 47832447000599) (lf 47832447000599)) (node (lf 1089973376620331187) (lf 1179664) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 15638077641) (lf 138554572243056) (lf 15638077641) (lf 15638077641)) (lf 1013430876934635680)) (node (node (lf 1368103) (lf 991345) (lf 1368103) (lf 1368103)) (node (lf 12953510057) (lf 1687630) (lf 12953510057) (lf 12953510057)) (lf 132506252353743) (lf 132506789404841)) (node (node (lf 129204361732267) (lf 3522871) (lf 129204361732267) (lf 129204361732267)) (node (lf 1414162721943142426) (lf 131953610063926) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1540278906820018198) (lf 139104396091597))) (node (node (node (lf 13624500363) (lf 134156727763122) (lf 13624500363) (lf 13624500363)) (node (lf 106114751783057) (lf 3424615) (lf 106114751783057) (lf 106114751783057)) (node (lf 12953559201) (lf 131956025983066) (lf 12953559201) (lf 12953559201)) (lf 139103053652125)) (node (node (lf 50031738724379) (lf 139104664527069) (lf 50031738724379) (lf 50031738724379)) (node (lf 16443154611) (lf 85772107743256) (lf 16443154611) (lf 16443154611)) (lf 129206375243915) (lf 16242229475)) (node (node (lf 1035927981531660455) (lf 925761) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16711688373) (lf 1884262) (lf 16711688373) (lf 16711688373)) (lf 132506252353737) (lf 136905372803241)) (node (node (lf 12684992683) (lf 3522875) (lf 12684992683) (lf 12684992683)) (node (lf 1548349) (lf 113262180548666) (lf 1548349) (lf 1548349)) (lf 136904298930389) (lf 1135039063399416012)))))
set_option maxRecDepth 65536 in
private def p1640158 : Prog := (q (q (q (q (q (q (q (q (w 0xa8209ac1350259 0x1cc046433b84ca 0x8de0628236867b 0xc2a19fc0bb0169) (w 0x152189c313020e 0x43c17e434181ba 0x8f2087c3130232 0xaa414242fd83ba)) (q (w 0xc4e13082d4850b 0xa74143434385ba 0x98c139426d84da 0xa64133827c84c7) (w 0x6640cb812c84cf 0x934042812484e7 0x38c1a0427d822e 0xd0605682d0850f))) (q (q (w 0x9ba145c2b30515 0x1d4049426f84d2 0x6560ca812c80eb 0x1521a2c09900a9) (w 0x2741a2434781c6 0x3ec00e80f8868b 0xd2e15a82928693 0x96c173434d8512)) (q (w 0xc921a8c2d5069f 0xb9a1a9c253049e 0xd5e16e835584b2 0xc9612b825d0649) (w 0x4921acc33b0519 0xd7608b835b814a 0xcd2141c2b30505 0xc8e192832304b2)))) (q (q (q (w 0xc9608180af01f1 0xd7e03f808903d1 0xd86028805301d9 0x3e407e80310171) (w 0xab615982ac86c7 0x51410142b384f2 0x1b4101c20f0416 0x9c615a827086cb)) (q (w 0x1a402a42ab8556 0xaae15580cc86cf 0xbaa135c2b504d5 0x9fa15ac30900e6) (w 0x1640e4426984d2 0x99613282748393 0x65213fc1ef048d 0xaa415341938326))) (q (q (w 0xa82153c27b032b 0x31c11a426584ca 0x3ca150c24d048e 0x1cc0f142a9815a) (w 0x78c15380f485d7 0x9ae13582a4854f 0x92a152c1710499 0x55c10643698212)) (q (w 0xdb60c0812c86d7 0x33a138c2710525 0x3aa0e3c1c704ca 0x30409242658176) (w 0x49403480ec8527 0xdc60af812c86df 0x8f21b9c1710435 0x9c4066437580da))))) (q (q (q (q (w 0x9c60b380ad030a 0xdb21bbc0a90415 0x56c1b8436d82fe 0x2fc06380f886e3) (w 0xb4004801086f3 0x39402a4009805e 0xb6102823c8023 0x9da147c29d051d)) (q (w 0x4ec0f542778502 0x76c03281cc83d7 0xdee0ea823c8503 0x1521bec225048d) (w 0xa7414c437f83be 0x79400f81408533 0xa0c14f401f83ce 0x8ac0cb824683cb))) (q (q (w 0xa7605280548507 0x82201ec03d0309 0xd640e2429f83aa 0xe06114805486b3) (w 0x1e21c1c1470419 0x2a402a401d803a 0x5ac1b94385814a 0x8740b6822086e7)) (q (w 0x886113837a82db 0x9321c3c03502d1 0x5fc11043898212 0xd361a681748443) (w 0x1521c5c0df0021 0x41409241118222 0x8bc123438d814a 0x31e063824c871f)))) (q (q (q (w 0x4b21c8c2ad0529 0x82a0cec19d033e 0x17209bc20d026e 0x360e681cb001a) (w 0x4d202ec1dd0259 0x82209ac16f0286 0xd7c126416f83e2 0x434126419f83ea)) (q (w 0x42c12541cb83ea 0x1a4105410b8462 0xdc40b741f583be 0xd7e1ba805482df) (w 0x1521c9c0890495 0x454088439583f6 0xe5e0fc82488223 0xe6609681f706f9))) (q (q (w 0xe1e10d83870439 0xe521c7c38f0259 0x1a4107439580d2 0x83404481248737) (w 0x75c1bb439d814a 0xe7e14782ae86ef 0xa8609581f70541 0x3d21d0c16702e9)) (q (w 0x8b412540f584ce 0xe8e13b80ce84cf 0x8221d2c1f90715 0xe9e0fb82470472) (w 0x1521d4c0850491 0xfc0c243ab8206 0xebe082838a875b 0x92a1d8c1970499)))))) (q (q (q (q (q (w 0x5bc1b643b3817a 0x4e4004416f82fe 0x932004c02f00de 0x182017c083010a) (w 0x16c048406780ce 0x4e608283aa80df 0xc607e803101f1 0x2e21d5c0830419)) (q (w 0x1cc19040b9817e 0x9ac0f143b58602 0x85e056821683c7 0x3aa065c0ad0195) (w 0x9ae1ba80c1023e 0x8220fec1fd0499 0x9415b43b783ba 0x4c40a743b985ae))) (q (q (w 0xeee12982e8829f 0xc400343bd85ba 0x24c048800b0032 0x4c416f401981fa) (w 0x8740b682368063 0xc44098830e81fb 0x8de06080f882db 0xd8a0e8c12f03a1)) (q (w 0xa9411a43bf821a 0xa961c98246846b 0x8ca11bc0bb046d 0xdc41074233846a) (w 0x53609e814c846b 0x1521c9c0df00a9 0x9221e0c0d701a6 0x51c10043c3844a)))) (q (q (q (w 0xf160328094828f 0x49e09381290345 0x92a0d1c1a705b1 0xb5a0a3c249028e) (w 0x20402a43c78352 0xba41d883708793 0xec6130825505ba 0x50c13981930341)) (q (w 0xb720b8c171033a 0x6c03d419384c2 0x31c13f401b812a 0x5c4126407b83de) (w 0x75410540958492 0xb740528312818f 0x4de0fc813702be 0x4dc04a81170685))) (q (q (w 0x8bc1a8417183f2 0x5c41398371048e 0x7e409b8095022e 0xb541d88210812b) (w 0x8fc12180e500d2 0xe6a09bc1df06ea 0x4d609b813503be 0xe9a09bc0e50625)) (q (w 0xb740b8c36d02b6 0x64a0cec135026e 0x39403482d5046a 0x77c0ce8375045e) (w 0x8bc1ba419d80aa 0xb740ef8069046a 0x8c411e4137826e 0x64c139824a8343))))) (q (q (q (q (w 0x8c406080df05aa 0x4dc02a81a103ba 0x7dc1b68192826f 0x30412480df05aa) (w 0x4d402a41938462 0x92a09ac1370326 0x67409bc2310182 0x5840964135826a)) (q (w 0x64e0f281c482c3 0x23a0cec25705c5 0x94417141a184da 0x6760ce82e683cb) (w 0xba2121c0950419 0x76409641e583ca 0xc9c12c833884c3 0x58c1dc426d86a6))) (q (q (w 0x77c101427f82ae 0x6f402d80548627 0xc4e028831280b7 0x601480010055) (w 0xa601c80030075 0xf02015c0810401 0x4c4196403983e6 0x13415b403b8632)) (q (w 0x6d410642b785ba 0x90e0fc8242864f 0x13e0ac8157009d 0xc9400ec01d01f5) (w 0xe220abc10300a6 0x35c02a415983de 0xc960fc824c81af 0x8ce0fc8233072d)))) (q (q (q (w 0x79a1a8c1bb05bd 0x35402a41e7837e 0x4c416b40d581b6 0xc5c02c82ee86a7) (w 0x1cc0f1833c8713 0xcf60ea800c83c7 0x842153c073054d 0x45c124823b012a)) (q (w 0x2561d2838b014a 0xbd20e3c059038d 0x82176c2ed00e6 0x560228043002a) (w 0x85a010c03f0589 0x27c092404382ce 0x61a04fc04d008b 0x58c10640f581ea))) (q (q (w 0x6e00d806e830f 0x19a00ac0c30029 0x77411a40678016 0x30e112824a80df) (w 0x83205ac0350169 0x38c14e421783de 0x7a214ec0dd024a 0x17217ac07d010a)) (q (w 0x176106820f03f6 0x57602e815d02c1 0x58606280c10491 0xbaa0f0c1e10259) (w 0x4c40e44249827a 0x22404180c68393 0x29e053815c85d7 0xd7a0aec0370581))))))) (q (q (q (q (q (q (w 0x7407c435f844a 0x3e60868324803b 0x68602c81a1029d 0x86215ac2b50661) (w 0xcfa192c0ad02ce 0xd610d821d006a 0x2d610d80b50439 0x3da02bc05703a1)) (q (w 0x82a0e8c2190566 0x97417142198112 0x8ce08b8232843b 0xace12e8253066d) (w 0xcbe1838073065d 0xcc6174824f05cd 0xd0c19fc09506ad 0x3ec1a48040872f))) (q (q (w 0x13e027820c8083 0xd2618a80250575 0xcca119c0530465 0x55a199c30b00e6) (w 0xea40a340af815e 0x2a40eb820282af 0x86409241d780a2 0x4541ad4203814a)) (q (w 0x8ce04a82328433 0x1e2037c12900dd 0xd4c16f407980fa 0x53e0aa814e8253) (w 0xc3205fc0bf0765 0x1d402a416d82da 0x57416c4075868a 0x734031831282bb)))) (q (q (q (w 0x30a031c33d03aa 0xcda0e6c22504d6 0xcd2135c257049e 0x1d219ac24f04a2) (w 0x9fc16780a10526 0x40407a40238046 0xdea03ac13d007e 0x50c1c140f58452)) (q (w 0x9ae13583388287 0xc8210ec21d05b9 0xb3c03982b504b2 0x11c022427f81de) (w 0x11e08b838a808b 0xb52135c33504d5 0xc22190c2e904aa 0xb72185c30b049e))) (q (q (w 0x2a41c942b38566 0x5860b08054866b 0x99219bc23700a9 0x83c1c580d500d2) (w 0x7ec0f881bd03aa 0x6041cc832084cb 0x52400b81e88673 0xa40078007027e)) (q (w 0x2c4059805f0002 0x284052801300aa 0x6a409983390156 0xa7c10481bd03be) (w 0xdc41b68265041a 0x6040be821f0436 0x57416840018306 0x4ec0188150800f))))) (q (q (q (q (w 0x23c038838903d2 0xa341378285011a 0xb641dc81750522 0x28406c82cf000e) (w 0x60c0be81790156 0x954187400f812e 0xd640b940138636 0xa601d832d002f)) (q (w 0x9540b680170621 0x83400780130052 0x5bc0d481f103a6 0x6e40be8179037a) (w 0xc82007c36d06e2 0x3c14f81fb0716 0x6041cc837106da 0xc42000c00102ca))) (q (q (w 0xe1a007c32d04aa 0x60be8001034a 0x7ec02a80a90641 0xdc41b682350412) (w 0x8e411481810732 0xdc40db40018002 0xa6091806e802f 0x4b40f881230419)) (q (w 0x5e00b83710052 0xe1a014c0a500b9 0x3d402a40318702 0x6940148031037a) (w 0x80a014c371034e 0xa2018c1b50476 0x5e000801701ca 0xa611282fd0731)))) (q (q (q (w 0x21411e822906cd 0xee03783b703ba 0x4b411a83950411 0xdc4114823b0076) (w 0x64c0a8405d8002 0x954186405f8262 0x5940bb406f8632 0x2ec070821f000e)) (q (w 0x17a046c05501aa 0xbd4167813b0772 0xa3c04680a70136 0x83409881c50546) (w 0x74c0dc81bd03e2 0x8f41ba8387001e 0xec096805d06f6 0xdc40d38013034a))) (q (q (w 0x6a400b802900de 0x3041af40018002 0x3e1be80c303f2 0xb7c09481c705a1) (w 0xd400c82cf05b2 0xf2402a81f3037a 0x48c08f8007041a 0xc8406f80e701b2)) (q (w 0xdd411081b7001e 0x69c113823d03a6 0x3e000817f0352 0x8c16f805f05ad) (w 0x6f40f4813b0282 0x2d416c807f0372 0x6d402a838d024a 0x3640d4812b034a)))))) (q (q (q (q (q (w 0x74c1ba822101be 0xb411e8207034e 0x40bf8227001e 0x3c016837d0642) (w 0xb94000817f044e 0x9cc1b6803a8003 0x3e0cb819906e2 0x4e11e81dd04e5)) (q (w 0x5dc02c83a30521 0x5e16f812905a2 0x15400cc0490431 0x8a407281a5024e) (w 0x3c19081dd047a 0x832011c2e50002 0xdcc0de81f3035e 0x37c02a80a50442))) (q (q (w 0xb94007832101ca 0x2940a1812d0002 0x37c01180e500aa 0xb94000800f0642) (w 0x182000c001035a 0xc402a400f8016 0x5141b680df06f6 0x75407280c7041e)) (q (w 0x20419381248047 0x24c1c5802980fe 0xc4c01180610016 0xa41c9400b812a) (w 0x254189800b0122 0x56c102801e8017 0x2440338092803f 0xe2c0f980770416)))) (q (q (q (w 0x7a005c0230016 0x59c00b401f837e 0xb4200bc2d905b6 0xa6c13482a901b2) (w 0x840c78101075a 0xb1417482d302ce 0x4024809505b6 0x8e0d382d9034a)) (q (w 0xf24063804f002d 0x47c1b180070002 0xb3c07280df0246 0x69c06c81a50092) (w 0x12c00082130046 0x5c050800a802f 0x1a411a400b81b2 0x31404a822f01d6))) (q (q (w 0x8e03e8366802f 0x5da014c1f90755 0x98c14580d100ae 0x82c00f820c805b) (w 0x7e0d481a5018e 0x77c06d80170479 0x5c0d68170802f 0x8541cf8176802f)) (q (w 0xa040e781b9025e 0x4d4173403180ca 0x5e0748016806b 0xd201dc13700a9) (w 0xd616a825b0112 0x6bc0ad815f071d 0xd3c0fa81610052 0xa601a834305aa))))) (q (q (q (q (w 0x9340d783b704e5 0xec11f8012806b 0x7dc0fc801706da 0xd0c1a78029006a) (w 0xb5412f82e305aa 0x4e16a825505d2 0x5e07d834b0079 0xb3a014c23706c5)) (q (w 0xe440c24035854e 0x66c024827c8077 0x4c06c819c807b 0x24c0078090809f) (w 0x2141e18028801f 0x8c40a3402980fa 0xddc02a405780a6 0x6400a836e80bb))) (q (q (w 0xe2a00ac1070092 0xcc0b44019871a 0x622019c16b0316 0xb841728167027a) (w 0x49202fc2d705b6 0xde41b140238046 0x3e402740618496 0x66408681fc809f)) (q (w 0xb7406c835480cb 0x9fc12c830080cf 0x2541dd406f856a 0x8940ab407785ba) (w 0x19e1e380668103 0x8d2046c053077d 0x234100408f83c2 0x3141b7402b8056)))) (q (q (q (w 0x2e00580128123 0xa203ac18f00e9 0xac0ff40298106 0xc60ed80308057) (w 0x87a049c1390025 0x42407d83690066 0x26e0d283568067 0x832053c385042d)) (q (w 0xd5c0da81230072 0x34c12180d68073 0x940f182d28157 0x93416780af03da) (w 0x25c09080a1070a 0xb8409e83310156 0x26c16d80670072 0x6c41ab81ab056e))) (q (q (w 0x99a01cc19d06ae 0xd7419840678226 0xe60ce83c10072 0xe204dc07103d5) (w 0x2ae009803981b2 0xd92057c0bf00a9 0x1401340b180d2 0x1ac10440038006)) (q (w 0x1b41074027841a 0x6f402d801a80d7 0x68200dc09d00a2 0x84138405b82aa) (w 0x2ce025829c813b 0xbc0cc819704c1 0x1cc1a081d0818f 0xb3c04682d30042)))))))) (q (q (q (q (q (q (w 0x1f400980390132 0xbc0cd835102ce 0x20c04283c3018e 0xbc0c882db05c2) (w 0x2141e182e4811b 0x68c04680c78106 0xfc01d8042811b 0xbfc16482ef02ce)) (q (w 0x7640f3403b862a 0xf0c03e808d04e6 0xfe0178083010a 0xab410a81b90019) (w 0xb6c0b383ad052a 0x2b41558042801b 0xafc16582c7006e 0xae4012814e80fb))) (q (q (w 0xab402182f305ee 0xeb414b8295050a 0x16c15d404382ce 0xc7c18e82f10692) (w 0xec006814b0086 0x8f4111807d0352 0x25c07380ef059e 0x6440cd818d00a2)) (q (w 0x25401c803f005e 0x4c06380990146 0x2ac01482d2801b 0x360d382d9001a) (w 0x672014c04b04f9 0x1541ae802f81ce 0x6c400980dd01c6 0x494006836e8077)))) (q (q (q (w 0x3601c8053022e 0xdbc12280270339 0xfe01c805501ca 0x594169834d0759) (w 0xce16c821f0066 0xe8416980170511 0xcc1728167013a 0x2ec06282e702f6)) (q (w 0xb4401f811301be 0x63416d82c50582 0x3401c800705b2 0x6bc0cd81a5034e) (w 0x4c01d81ad0362 0x7bc03d805c801b 0x3cc07f80b2802f 0xa540168269000e))) (q (q (w 0x5c02f81c10536 0x59c00681a90466 0x69c16c81a505b6 0xb4416982e5015a) (w 0xbc00340178072 0x17c0e08295005a 0x69416d81670352 0xb9405681a705b2)) (q (w 0xbe01c82d105a6 0xce06e8029068d 0x26c0c4403b801a 0xb413c829501ee) (w 0x59c01c803b000e 0xb605681a705b2 0x88c118803100a9 0x39c125819f000e))))) (q (q (q (q (w 0x6240ce80ff0276 0xabc134829901e6 0xb40dc83250562 0x59c0068017005e) (w 0x69c16c81a505b6 0xb4416982e5015a 0x9dc06640178072 0x59c00381770522)) (q (w 0x69c16c81a505b6 0xcc16882d3015a 0x4a41728039001a 0xb6c1698021002e) (w 0x69c16c8013034a 0xdc405340078352 0x340f7807b0506 0x154072819c802f))) (q (q (w 0x6d4017c27d005b 0x95c1734031801a 0x3402581b70306 0xba019c01705c6) (w 0xbe00b800d0366 0xbc0db81cd0339 0xe400680310066 0x6c01a4017802e)) (q (w 0x2d40f6805501fe 0xe412382a50496 0x6e170806705a6 0x1540ce8371004d) (w 0x23a013c1170482 0x9340ce838503ee 0xa41b0402f801a 0x9c01780550053)))) (q (q (q (w 0x4f400d82250456 0x1c033801705c2 0xb6c16b82d30042 0xe400681a50352) (w 0xe401440078026 0x2ac1684017801a 0x124048824a8037 0x1c00680130232)) (q (w 0xe2a00dc01b0192 0x1c00d8013007a 0x6c01e82868037 0x4a003c013000e) (w 0x34085805501ca 0x424030401b800e 0x6c0ce40218072 0x3141e280ec804f))) (q (q (w 0x10404f80a10006 0xe40d281a9003a 0x8c0da806a8007 0x3405780bf0152) (w 0xc02280148047 0x8c143801d0072 0x9c15080070042 0x4c006824b0036)) (q (w 0x5608480128007 0x4a001c0070006 0x34013800302b2 0x540034003800e) (w 0x1b411a819c802b 0x154115801b00d2 0xc00a824b045a 0x1c0278003801a)))))) (q (q (q (q (q (w 0x5c0094015801a 0x3e4032802b0186 0x34086824d0396 0xe00a80070006) (w 0x1e18281bb0605 0x22404380090421 0x39c00183568013 0x3b404a821c801b)) (q (w 0x34001805100a6 0xc1ab838b0072 0xcbc12e83b4801b 0x56167806f012a) (w 0x5418082530665 0xb84039808b0026 0x5e0068012802b 0xe3402a80a906c9))) (q (q (w 0xcda00dc01304d6 0x1c40588013071a 0x794009838d002e 0x6a417f401d802e) (w 0x33c13a833b0392 0x8602c8073006e 0x4c01080e70585 0x68c03983030616)) (q (w 0x84c0e08063000e 0xc2c12883070002 0x5c00e82ed0666 0x1cc04580130072) (w 0x64009400785c2 0x49411b83668033 0xe3400c826d0212 0x2041b140198026)))) (q (q (q (w 0xc8c0848057024a 0x1c00a80190566 0x1e03880130072 0x87400ac00303c9) (w 0x2c00683308033 0x1e00380190026 0x1c1de400d86ae 0x4c00c800d012a)) (q (w 0x4c05d8384800f 0xbec12782f8801b 0x860058330803b 0xc011c00d03c9) (w 0x2e40028078804f 0xe40ab805706c6 0x2da002c0810026 0xc8c040800501be))) (q (q (w 0x22c0098039004e 0x792002c023001a 0x4941de83310016 0x1600b80050026) (w 0x4c0f281170059 0x2da006c005017a 0xe40008213075e 0x3400280bd0026)) (q (w 0xe400e400d8662 0xc006401d8026 0x341de8397001b 0xc8c02382b28047) (w 0x1400680230026 0x9e413180ca800b 0x3602c80ad01e2 0x7400680fd05c9))))) (q (q (q (q (w 0x70c0de8005000e 0x1d41b582ee800b 0x69404482c705e2 0x3402a82fb0222) (w 0x1400080e505c2 0x3fc1de80070072 0xb4c002c0c10026 0x361988013075e)) (q (w 0x75c196824f0655 0x40c00880130126 0x4a008c013020a 0x84200ec00b0526) (w 0x7b40a9811506fe 0x1d4124814d059a 0x740d48317004a 0x3c413d8285032a))) (q (q (w 0xca40d280ad063a 0xcb415e830305e6 0x410981c100c6 0x3fc00380130072) (w 0x22c1de800d0022 0x1419640078662 0x454087805503ae 0x1c0268293023a)) (q (w 0x46a006c013077a 0x152008c0510036 0x6e0098011073a 0x39c072800900a9) (w 0x134149800d0036 0xef400381630026 0x4c02682928013 0x1540448186801b)))) (q (q (q (w 0x6e1de8007001a 0x4c02680e50021 0x6c1de8007001a 0xcac0028308800f) (w 0x75c004824f01ca 0x4c00381070036 0x4c0108124800b 0xcd2002c005077a)) (q (w 0xcc40098005014a 0x12003c003000b 0x160038013067e 0x79400280030439) (w 0x7cc00f4005800a 0x3940028393014a 0x5400082130026 0x400183308003))) (q (q (w 0x403b821d0003 0x600083570026 0x792001c0170661 0x4c00082cf0142) (w 0xbac0074005802e 0xe409280e50716 0x6400280030026 0xef2002c001059e)) (q (w 0x6400280078016 0xe2a002c003002e 0x14001812500fe 0x416780130142) (w 0xc00b8019000e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640158 : (runProg 5 (evenMask 217) (s1640158,get4 s1640158 0) p1640158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h64 h79 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u66 := Z3894
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s1640158 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z2802 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1109 82),Z3620,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1510,Z4056,Z1510,Z1510⟩,Z2266⟩,⟨⟨(R Z296 u66 66),(R (R Z2964 u123 123) u125 125),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1217,Z3789,Z1217,Z1217⟩,⟨Z1646,Z4136,Z1646,Z1646⟩,Z2377⟩,⟨⟨(R Z666 u79 79),Z3221,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R Z3919 u15 15) u79 79),(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,(R Z1900 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨(R Z967 u81 81),(R u64 (R u63 Z3274 63) 64),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u92 Z1436 92),(R (R Z3976 u15 15) u79 79),(R u92 Z1436 92),(R u92 Z1436 92)⟩,Z2056,Z2692⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2906 u119 119) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1120 82),Z3718,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1530,Z4063,Z1530,Z1530⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R Z350 u79 79),Z2995,(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1226,Z3830,Z1226,Z1226⟩,⟨(R u98 Z1736 98),Z4153,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z819,(R (R Z3225 u125 125) u128 128),Z819,Z819⟩,⟨Z1341,Z3949,Z1341,Z1341⟩,Z1955,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u92 (R u82 Z1007 82) 92),Z3339,(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u92 Z1440 92),(R (R Z3980 u15 15) u79 79),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R Z2112 u97 97),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z2911 u128 128),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3724,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1538,Z4073,Z1538,Z1538⟩,Z2358⟩,⟨⟨(R u65 Z449 65),Z3004,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1265,Z3841,Z1265,Z1265⟩,⟨Z1763,Z4160,Z1763,Z1763⟩,(R u111 Z2465 111)⟩,⟨⟨(R u82 Z906 82),(R u64 (R u63 Z3266 63) 64),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3964 u15 15) u79 79),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R (R Z1984 u47 47) u55 55),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z1023,Z3574,Z1023,Z1023⟩,⟨(R (R Z1469 u31 31) u61 61),Z4040,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u98 Z2160 98),Z2782⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2938 u59 59) u61 61),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1210,Z3739,Z1210,Z1210⟩,⟨Z1542,Z4113,Z1542,Z1542⟩,Z2369⟩,⟨⟨(R Z561 u79 79),Z3111,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1285 u81 81),Z3901,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1841 98),Z4167,(R u98 Z1841 98),(R u98 Z1841 98)⟩,Z2488⟩,⟨⟨Z935,(R u64 (R u63 Z3270 63) 64),Z935,Z935⟩,⟨(R u92 Z1427 92),(R (R Z3970 u15 15) u79 79),(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2047,Z2681⟩,⟨⟨(R Z1072 u81 81),Z3593,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4048,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2223,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2804 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1113 82),Z3683,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1527,Z4059,Z1527,Z1527⟩,Z2268⟩,⟨⟨Z300,Z2965,Z300,Z300⟩,⟨Z1222,Z3791,Z1222,Z1222⟩,⟨(R u92 Z1649 92),Z4137,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2380⟩,⟨⟨Z720,Z3222,Z720,Z720⟩,⟨(R u92 (R u82 Z1328 82) 92),Z3924,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩,(R u98 Z1942 98),Z2594⟩,⟨⟨(R u82 Z997 82),Z3333,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u92 Z1437 92),(R (R Z3977 u15 15) u79 79),(R u92 Z1437 92),(R u92 Z1437 92)⟩,Z2057,(R (R Z2724 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2907 u119 119) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z3719,Z1129,Z1129⟩,⟨Z1533,Z4064,Z1533,Z1533⟩,Z2309⟩,⟨⟨(R Z351 u79 79),Z2997,(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1228,Z3835,Z1228,Z1228⟩,⟨(R u98 Z1739 98),Z4156,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2435⟩,⟨⟨Z822,(R (R Z3226 u125 125) u128 128),Z822,Z822⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3951,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,Z1958,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u82 Z1009 82),Z3538,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u92 Z1441 92),Z4032,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u98 Z2148 98),(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z2912,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3735,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1539,Z4078,Z1539,Z1539⟩,Z2361⟩,⟨⟨(R u65 Z450 65),(R Z3013 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1271,Z3861,Z1271,Z1271⟩,⟨(R Z1793 u97 97),Z4161,(R Z1793 u97 97),(R Z1793 u97 97)⟩,(R u111 Z2468 111)⟩,⟨⟨(R u82 Z910 82),(R u64 (R u63 Z3267 63) 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u92 Z1421 92),(R (R Z3965 u15 15) u79 79),(R u92 Z1421 92),(R u92 Z1421 92)⟩,Z2011,Z2647⟩,⟨⟨Z1038,Z3575,Z1038,Z1038⟩,⟨(R (R Z1470 u31 31) u61 61),Z4044,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R (R Z2191 u47 47) u59 59),Z2783⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2959 u123 123) u125 125),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,Z3741,Z1212,Z1212⟩,⟨Z1551,Z4123,Z1551,Z1551⟩,Z2371⟩,⟨⟨(R Z563 u79 79),(R u92 Z3112 92),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z3908,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,Z1852,Z2499⟩,⟨⟨Z950,(R u64 (R u63 Z3271 63) 64),Z950,Z950⟩,⟨(R u92 Z1429 92),(R (R Z3971 u15 15) u79 79),(R u92 Z1429 92),(R u92 Z1429 92)⟩,Z2051,Z2682⟩,⟨⟨(R Z1074 u81 81),Z3594,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4049,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2233,Z2795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2897,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1115 82),Z3684,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1528,Z4060,Z1528,Z1528⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z310,Z2992,Z310,Z310⟩,⟨Z1223,Z3803,Z1223,Z1223⟩,⟨(R (R Z1656 u95 95) u128 128),Z4139,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨Z723,Z3223,Z723,Z723⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R Z3940 u15 15) u79 79),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,(R u98 Z1943 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u92 (R u82 Z998 82) 92),Z3335,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 Z1438 92),(R (R Z3978 u15 15) u79 79),(R u92 Z1438 92),(R u92 Z1438 92)⟩,Z2064,(R (R Z2747 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2909 u119 119) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3721,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1535,Z4067,Z1535,Z1535⟩,Z2329⟩,⟨⟨Z403,Z2998,Z403,Z403⟩,⟨Z1248,Z3837,Z1248,Z1248⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4157,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u111 Z2462 111)⟩,⟨⟨Z823,(R (R Z3227 u125 125) u128 128),Z823,Z823⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3955,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,(R (R Z1982 u47 47) u55 55),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u92 (R u82 Z1011 82) 92),Z3542,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1444 92),Z4034,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u98 Z2151 98),Z2753⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z2933 u59 59) u61 61),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3737,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1540,Z4104,Z1540,Z1540⟩,Z2363⟩,⟨⟨(R u65 Z452 65),(R Z3015 u114 114),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1282 u81 81),Z3875,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1836 98),Z4163,(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R u111 Z2470 111)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u64 (R u63 Z3268 63) 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u92 Z1424 92),(R (R Z3966 u15 15) u79 79),(R u92 Z1424 92),(R u92 Z1424 92)⟩,Z2021,Z2678⟩,⟨⟨Z1052,Z3577,Z1052,Z1052⟩,⟨(R (R Z1471 u31 31) u61 61),Z4045,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R Z2193 u47 47) u59 59),Z2788⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z2960 u123 123) u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1213,Z3763,Z1213,Z1213⟩,⟨Z1606,Z4127,Z1606,Z1606⟩,Z2374⟩,⟨⟨Z618,(R (R Z3118 u123 123) u128 128),Z618,Z618⟩,⟨(R u82 Z1319 82),Z3912,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z1866,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨(R Z964 u81 81),(R u64 (R u63 Z3272 63) 64),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u92 Z1432 92),(R (R Z3972 u15 15) u79 79),(R u92 Z1432 92),(R u92 Z1432 92)⟩,Z2053,Z2690⟩,⟨⟨(R u82 Z1103 82),Z3595,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4050,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2255,Z2799⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2904,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u82 Z1119 82),Z3686,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1529,Z4061,Z1529,Z1529⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R Z348 u79 79),Z2994,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1224,Z3806,Z1224,Z1224⟩,⟨(R u98 Z1735 98),Z4140,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨Z817,(R (R Z3224 u125 125) u128 128),Z817,Z817⟩,⟨(R u82 Z1332 82),Z3944,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u98 Z1948 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u82 Z1000 82),Z3337,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u92 Z1439 92),(R (R Z3979 u15 15) u79 79),(R u92 Z1439 92),(R u92 Z1439 92)⟩,Z2076,(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨Z139,(R (R Z2910 u119 119) u128 128),Z139,Z139⟩,⟨(R (R Z1154 u31 31) u55 55),Z3722,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1536,Z4068,Z1536,Z1536⟩,Z2339⟩,⟨⟨Z405,Z3003,Z405,Z405⟩,⟨Z1262,Z3840,Z1262,Z1262⟩,⟨Z1746,Z4158,Z1746,Z1746⟩,(R u111 Z2463 111)⟩,⟨⟨(R Z825 u79 79),(R u64 (R u63 Z3265 63) 64),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z3963 u15 15) u79 79),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,(R (R Z1983 u47 47) u55 55),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u82 Z1012 82),Z3543,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1447,Z4038,Z1447,Z1447⟩,(R u98 Z2154 98),Z2781⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z2935 u59 59) u61 61),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1182,Z3738,Z1182,Z1182⟩,⟨Z1541,Z4108,Z1541,Z1541⟩,Z2367⟩,⟨⟨Z522,(R Z3017 u114 114),Z522,Z522⟩,⟨(R Z1283 u81 81),(R (R Z3897 u15 15) u79 79),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u98 Z1837 98),Z4164,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R Z2487 u128 128)⟩,⟨⟨Z917,(R u64 (R u63 Z3269 63) 64),Z917,Z917⟩,⟨(R u92 Z1425 92),(R (R Z3969 u15 15) u79 79),(R u92 Z1425 92),(R u92 Z1425 92)⟩,Z2045,Z2680⟩,⟨⟨Z1053,Z3579,Z1053,Z1053⟩,⟨(R (R Z1473 u31 31) u61 61),Z4046,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R (R Z2196 u47 47) u59 59),Z2793⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z2961 u123 123) u125 125),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,Z3787,Z1216,Z1216⟩,⟨(R u92 Z1644 92),Z4129,(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2375⟩,⟨⟨Z628,Z3220,Z628,Z628⟩,⟨(R u82 Z1323 82),Z3918,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z1888,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨(R Z965 u81 81),(R u64 (R u63 Z3273 63) 64),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u92 Z1433 92),(R (R Z3975 u15 15) u79 79),(R u92 Z1433 92),(R u92 Z1433 92)⟩,Z2054,Z2691⟩,⟨⟨(R u82 Z1107 82),Z3596,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1500,Z4053,Z1500,Z1500⟩,Z2261,(R Z2800 u114 114)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640158 ok1640158)
