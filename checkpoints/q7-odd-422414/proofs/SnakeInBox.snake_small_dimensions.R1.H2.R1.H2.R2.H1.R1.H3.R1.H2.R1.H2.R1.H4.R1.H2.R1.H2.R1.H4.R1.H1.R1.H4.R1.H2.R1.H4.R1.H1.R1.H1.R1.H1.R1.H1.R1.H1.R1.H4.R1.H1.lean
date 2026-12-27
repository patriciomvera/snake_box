import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2573021 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695688721) (lf 12617996332616565440534) (lf 3350935)) (node (lf 113809185431687) (lf 66524279136297) (lf 1135028616763703500) (lf 3490135)) (node (lf 972865490711134344) (lf 56630687948871) (lf 1630362445917274154) (lf 3359103)) (node (lf 127005875364007) (lf 44535523106831) (lf 2007157) (lf 128655343566906))) (node (node (lf 11208417415) (lf 32439284441139) (lf 8120901717) (lf 3309861)) (node (lf 5570256915) (lf 846779546229620890) (lf 12987084340327049003088) (lf 3162467)) (node (lf 837755303000948874) (lf 1646665) (lf 68726792233005) (lf 131951059927056)) (node (lf 1044931881915957384) (lf 62127843434513) (lf 139104933028053) (lf 138552827412566))) (node (node (lf 5033287691) (lf 133603213631667) (lf 12765570287955625001034) (lf 3211577)) (node (lf 954862087519248530) (lf 12685107357) (lf 1612345848116297798) (lf 3244397)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 1925351) (lf 119857237147676)) (node (lf 1053944579064430763) (lf 12470512453668838203410) (lf 16712007896) (lf 136355683172466))) (node (node (lf 86321394720907) (lf 12685058197) (lf 8389369947) (lf 3342661)) (node (lf 963870386017198214) (lf 1432179320012849198) (lf 66528037642313) (lf 3277173)) (node (lf 1417385) (lf 1679437) (lf 16175177905) (lf 2031736)) (node (lf 34637904994343) (lf 7852466261) (lf 1056863) (lf 34637904994343)))) (node (node (node (lf 9799024774) (lf 11879702697) (lf 118211661586583) (lf 3547567)) (node (lf 927837190414786698) (lf 11511025036863824265240) (lf 1135028616360984732) (lf 3440987)) (node (lf 50029725442067) (lf 12027664488512367419398) (lf 130307900137643) (lf 3473791)) (node (lf 1035923583082487942) (lf 12322848423588720590862) (lf 68727329415253) (lf 138550948364346))) (node (node (lf 13745036271623) (lf 32439284424723) (lf 8120901657) (lf 3408175)) (node (lf 10403111059) (lf 102816283967642) (lf 12987084340326780502048) (lf 3408231)) (node (lf 981886983751221386) (lf 5973352521) (lf 139104127639757) (lf 1245208)) (node (lf 58827831877675) (lf 132505178595533) (lf 1135041812513849524) (lf 128658296356966))) (node (node (lf 11476770955) (lf 1089971177462849682) (lf 121510733439179) (lf 3473723)) (node (lf 47832446984199) (lf 103916399599773) (lf 15638257891) (lf 3408241)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 1892527) (lf 136349911810076)) (node (lf 7315234859) (lf 133605361377491) (lf 68727329366077) (lf 7315234859))) (node (node (lf 112710479093899) (lf 34638441930803) (lf 6241820701) (lf 3162443)) (node (lf 48932092846103) (lf 12617908384) (lf 136905372803303) (lf 3375481)) (node (lf 1368103) (lf 6241787981) (lf 63228563054643) (lf 136351119769646)) (node (lf 11142112670088899641358) (lf 16443416787) (lf 8658067577) (lf 11142112670088899641358)))) (node (node (node (lf 4764917767) (lf 16174686381) (lf 118761685827734) (lf 3522833)) (node (lf 82209907429036952849072136) (lf 11584834534455804051498) (lf 6376087639) (lf 3318163)) (node (lf 10404224881745549475850) (lf 127008023060679) (lf 1941613) (lf 1179664)) (node (lf 7046897705) (lf 14027448463) (lf 13724918087124272185396) (lf 131955220676686))) (node (node (lf 92919001325703) (lf 11289668611578937106450) (lf 119311441666201) (lf 3522863)) (node (lf 14161240211) (lf 33539064438813) (lf 194620672491619) (lf 3539303)) (node (lf 51131384602653) (lf 15638012103) (lf 139104127393965) (lf 126454038577176)) (node (lf 58827831861259) (lf 132505178546321) (lf 13872528070710125199448) (lf 138553901154406))) (node (node (lf 13624270987) (lf 4094074931) (lf 120960977617098) (lf 3244351)) (node (lf 100615582834823) (lf 16980091061) (lf 15504007335) (lf 3506545)) (node (lf 2214830097) (lf 120410416455883) (lf 62129722695729) (lf 1523770)) (node (lf 12684992683) (lf 981902380739747986) (lf 14020102025498287898684) (lf 12684992683))) (node (node (lf 1171471) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3440975)) (node (lf 88520954929289) (lf 178126521466952) (lf 136905372803241) (lf 3187075)) (node (lf 30239724199943) (lf 15906480331) (lf 1666395090623021106) (lf 119858981978166)) (node (lf 11879702695) (lf 14564368533) (lf 1056889) (lf 11879702695)))) (node (node (node (lf 13355786375) (lf 132503030800529) (lf 5973401673) (lf 3522845)) (node (lf 7674638256168252850312) (lf 103916399648939) (lf 6241853521) (lf 3473761)) (node (lf 120407060603019) (lf 1035945575865450695) (lf 68726792478797) (lf 117657408552976)) (node (lf 15637749927) (lf 5436465229) (lf 136905641320661) (lf 128657222615126))) (node (node (lf 900812294652502150) (lf 133602945179827) (lf 1117012018962530504) (lf 3359031)) (node (lf 86321931657363) (lf 68723570745373) (lf 15705358563) (lf 3441003)) (node (lf 121506572230805) (lf 14027399305) (lf 1974507) (lf 1277980)) (node (lf 129205167038635) (lf 63227757764691) (lf 136905641238745) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 120410617757850) (lf 3195205)) (node (lf 118209782145159) (lf 9298010295745849426076) (lf 62129454243913) (lf 3424627)) (node (lf 10805813393) (lf 129207314800843) (lf 13577380161132188991536) (lf 1884262)) (node (lf 15906349229) (lf 5973385299) (lf 139104597409980) (lf 15906349229))) (node (node (lf 43433863536651) (lf 12282380438) (lf 121510733389981) (lf 3359063)) (node (lf 720660063086346376) (lf 14228750536) (lf 1925227) (lf 3416479)) (node (lf 100617059377319) (lf 15906611405) (lf 134156727894226) (lf 113262180548666)) (node (lf 792729753094504590) (lf 48934106587207) (lf 3195139) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 62125695639569) (lf 119311441748167) (lf 3449251)) (node (lf 113811198697611) (lf 66524279136281) (lf 995415378645057692) (lf 3539287)) (node (lf 972865490711117960) (lf 47834057990151) (lf 1630361895557480490) (lf 3383707)) (node (lf 127005875298439) (lf 43435743043599) (lf 68727597867123) (lf 131953878499386))) (node (node (lf 13355901063) (lf 63225610018867) (lf 5973385241) (lf 3326245)) (node (lf 82814444134824463330082835) (lf 103366643826858) (lf 12986931216839938277408) (lf 3309923)) (node (lf 981870491076804746) (lf 5973286983) (lf 13429788191944845393964) (lf 133050571571216)) (node (lf 1400875) (lf 7583965261) (lf 139104933028021) (lf 131956025983066))) (node (node (lf 5033385995) (lf 133602945163411) (lf 12765570287955625000986) (lf 3277113)) (node (lf 1237015) (lf 16980091067) (lf 1612345848116297766) (lf 3342701)) (node (lf 8117288054694580748428) (lf 1663051) (lf 1925327) (lf 126454307012636)) (node (lf 1053937981860438154) (lf 120410953392339) (lf 136905574121688) (lf 138554706460786))) (node (node (lf 95117487743115) (lf 16443220149) (lf 6241869853) (lf 3162439)) (node (lf 963870385950048390) (lf 12685025441) (lf 66528037642281) (lf 3309941)) (node (lf 1482921) (lf 6241755211) (lf 16174948529) (lf 2064508)) (node (lf 25841409253391) (lf 7852499029) (lf 1056831) (lf 25841409253391)))) (node (node (node (lf 1543626759) (lf 11879702673) (lf 118761685926086) (lf 3383707)) (node (lf 927837190414786694) (lf 11511308765289616048152) (lf 778331) (lf 3490139)) (node (lf 32437539397643) (lf 12027736550504451858438) (lf 15772442827) (lf 3506559)) (node (lf 1384489) (lf 12322848423038629232654) (lf 68727329415221) (lf 119860592590926))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 136903762043093) (lf 3440943)) (node (lf 12013723795) (lf 1548349) (lf 12987084339227268874272) (lf 3424615)) (node (lf 1286173) (lf 7047159881) (lf 139104127639725) (lf 102264782405656)) (node (lf 32438747488267) (lf 114912858316945) (lf 1135043461982617780) (lf 131956831289446))) (node (node (lf 13624254603) (lf 1089973376486105234) (lf 121510733439131) (lf 3506491)) (node (lf 10256632912558071889926) (lf 139100906021037) (lf 15638257863) (lf 3441009)) (node (lf 8117414157133615890572) (lf 58829174300683) (lf 1695919) (lf 138548935098396)) (node (lf 4094042157) (lf 120410953375891) (lf 14020102025498824900700) (lf 4094042157))) (node (node (lf 112711552966797) (lf 11437260579666835947558) (lf 8389369933) (lf 3195211)) (node (lf 48932092846089) (lf 1441952) (lf 136904835915977) (lf 3424633)) (node (lf 30239724216359) (lf 7315628109) (lf 1666395641519816786) (lf 102266795671606)) (node (lf 11142112669538808283150) (lf 14295916693) (lf 8658067569) (lf 11142112669538808283150)))) (node (node (node (lf 4765048839) (lf 132503030833297) (lf 118211594469526) (lf 3490067)) (node (lf 6493974569610265067656) (lf 11584834534455804051482) (lf 6376087631) (lf 3375457)) (node (lf 10404368996933625331722) (lf 127008023109831) (lf 68727060930667) (lf 100065222246416)) (node (lf 7046766601) (lf 13893198023) (lf 13724936101522781667380) (lf 136353267253326))) (node (node (lf 110511187370119) (lf 11289920813158069854226) (lf 136903762043033) (lf 3211569)) (node (lf 14161436819) (lf 68723570860077) (lf 194621209362531) (lf 3342697)) (node (lf 85837127663781805736230924) (lf 13490512009) (lf 1135039063399415980) (lf 128653061865496)) (node (lf 102816082665643) (lf 1080978823360118928) (lf 13872528070710125199416) (lf 131957099724906))) (node (node (lf 11476885643) (lf 7852171315) (lf 120960977617050) (lf 3350935)) (node (lf 118207768879239) (lf 12684992669) (lf 1044962122311188646) (lf 3539313)) (node (lf 2214797329) (lf 129207314784459) (lf 62129722499121) (lf 1687630)) (node (lf 12685025453) (lf 1089988771796639890) (lf 139104664527069) (lf 12685025453))) (node (node (lf 25839664226311) (lf 100617327796375) (lf 139103053766869) (lf 3457359)) (node (lf 119307817394327) (lf 1679561) (lf 136904835670185) (lf 3219847)) (node (lf 56628540203047) (lf 13758980237) (lf 134706483716307) (lf 128655075131446)) (node (lf 11745452199) (lf 16443482325) (lf 1056881) (lf 11745452199)))) (node (node (node (lf 10134610055) (lf 16174686353) (lf 8120901719) (lf 3178789)) (node (lf 7674638256168252833928) (lf 103916399648923) (lf 6241853473) (lf 3490145)) (node (lf 120409073885339) (lf 963883583378350214) (lf 68726792478765) (lf 119856431841296)) (node (lf 11879653513) (lf 5436465225) (lf 136905641320629) (lf 131955757547606))) (node (node (lf 900812294652559497) (lf 102816485367955) (lf 977398781112287384) (lf 3424567)) (node (lf 99516339658901) (lf 11658617006051033448476) (lf 16242229475) (lf 3457387)) (node (lf 121508719730843) (lf 15638143177) (lf 1974503) (lf 102265050841116)) (node (lf 102816082649227) (lf 63227623530515) (lf 136905574121688) (lf 133057014022256))) (node (node (lf 1155085) (lf 12685058227) (lf 1810525) (lf 3227973)) (node (lf 819738705199775878) (lf 4228341815) (lf 62129454243881) (lf 3473779)) (node (lf 10805780625) (lf 120410416439435) (lf 13577380161132188794928) (lf 1917034)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 139104597278908) (lf 8707709976289488486540))) (node (node (lf 43433863536647) (lf 12282282134) (lf 139103053766813) (lf 3408215)) (node (lf 7969714099905612644488) (lf 1630279) (lf 59930565173291) (lf 3473789)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 134156727894194) (lf 117660227125306)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3227907) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 11215841098488869093392) (lf 119311441748119) (lf 3482023)) (node (lf 783705509597364358) (lf 66524279119897) (lf 1135028616763703452) (lf 3359067)) (node (lf 1269787) (lf 56630151012359) (lf 15906726115) (lf 3408255)) (node (lf 819750800968704134) (lf 12322848423588720623686) (lf 66528306159701) (lf 133053390143546))) (node (node (lf 13356032135) (lf 63225878454323) (lf 8120901705) (lf 3309863)) (node (lf 10403094675) (lf 103366643826842) (lf 12987084340327049003040) (lf 3342691)) (node (lf 981886983818403986) (lf 7047028807) (lf 13429788193594314162220) (lf 136349106503696)) (node (lf 32438747504683) (lf 7583965257) (lf 1135043461982863540) (lf 136354072559706))) (node (node (lf 5033517067) (lf 133603213598867) (lf 12765570287955624935450) (lf 3359035)) (node (lf 47832447000599) (lf 103916399665309) (lf 1612345848116068390) (lf 3285391)) (node (lf 8117414157133615939732) (lf 50033081294923) (lf 1925295) (lf 131951865233436)) (node (lf 1053944578930204810) (lf 133605092925651) (lf 2072701) (lf 138555109113976))) (node (node (lf 112709673787531) (lf 1098981675319574676) (lf 68725718605853) (lf 3211591)) (node (lf 1253401) (lf 1540272) (lf 13282196222757367775272) (lf 3342709)) (node (lf 1482925) (lf 7315497035) (lf 1085497268139327664) (lf 102266258800686)) (node (lf 11142112670088899674150) (lf 14564368595) (lf 778303) (lf 11142112670088899674150)))) (node (node (node (lf 2617368583) (lf 16174686383) (lf 972895731106496662) (lf 3326221)) (node (lf 1187857) (lf 1531963) (lf 778327) (lf 3539291)) (node (lf 50031738724379) (lf 118211393167559) (lf 15772442795) (lf 3539327)) (node (lf 3825606697) (lf 114912858300615) (lf 68727597867093) (lf 126457662455886))) (node (node (lf 92918464454791) (lf 63225610002451) (lf 119311441764505) (lf 3457327)) (node (lf 14161207443) (lf 33539064504349) (lf 1859683) (lf 3457383)) (node (lf 33537319477275) (lf 14027399367) (lf 139104396091597) (lf 113259898847256)) (node (lf 58827831894059) (lf 114912858284177) (lf 2039929) (lf 133056342933606))) (node (node (lf 10403045515) (lf 1482805) (lf 121510733373595) (lf 3522875)) (node (lf 100615582834835) (lf 139100906021021) (lf 15638257831) (lf 3457393)) (node (lf 1318945) (lf 12175256455500821782538) (lf 1080992568866095278) (lf 1425454)) (node (lf 7315267629) (lf 133605092909203) (lf 14020102025498824900668) (lf 7315267629))) (node (node (lf 918828891648401546) (lf 11437260579666835947542) (lf 6241755165) (lf 3244363)) (node (lf 88520954929301) (lf 12617908384) (lf 136904835915945) (lf 3449251)) (node (lf 56628003282983) (lf 14027432139) (lf 1666395641519816754) (lf 113261912113206)) (node (lf 97318524510375) (lf 14832836821) (lf 1056893) (lf 97318524510375)))) (node (node (node (lf 10134560903) (lf 11879653521) (lf 1777753) (lf 3211543)) (node (lf 7674566190327676371080) (lf 11584834534455803985946) (lf 6376054863) (lf 3408225)) (node (lf 120407060603027) (lf 118211393151111) (lf 62129722712141) (lf 102264245534736)) (node (lf 11879653543) (lf 936862535504150670) (lf 13724936103172250435636) (lf 138552290541646))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 136903762026649) (lf 3309873)) (node (lf 46731190509587) (lf 68723570860061) (lf 194621209395299) (lf 3359083)) (node (lf 121506840682651) (lf 14564335817) (lf 1080994218401956012) (lf 131951596797976)) (node (lf 96218878664843) (lf 1080978823360086160) (lf 13872528070710125068344) (lf 133056611369066))) (node (node (lf 13624369291) (lf 4094107701) (lf 120960977551514) (lf 3547567)) (node (lf 118209782161559) (lf 16980091053) (lf 1908841) (lf 3359091)) (node (lf 88521223381137) (lf 120410282221707) (lf 62129454063665) (lf 1753174)) (node (lf 11879686285) (lf 1089990970819895442) (lf 139104664395965) (lf 11879686285))) (node (node (lf 43431850270727) (lf 100617260679318) (lf 121510733455517) (lf 3490127)) (node (lf 119307280507017) (lf 1745097) (lf 1080992019110232232) (lf 3375485)) (node (lf 56628540137479) (lf 14832771277) (lf 134706483716275) (lf 131953610063926)) (node (lf 11745452175) (lf 14832803989) (lf 3162371) (lf 11745452175)))) (node (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 5973401625) (lf 3195173)) (node (lf 5570224147) (lf 103916399583387) (lf 6241787937) (lf 3514795)) (node (lf 120409073868947) (lf 1035941177416278150) (lf 68727060930637) (lf 126453501706256)) (node (lf 15637815465) (lf 7583965263) (lf 139104664576213) (lf 133055269191766))) (node (node (lf 1138699) (lf 133603213615283) (lf 1117012018828214424) (lf 3473719)) (node (lf 117108525703317) (lf 12685107381) (lf 16242262243) (lf 3506539)) (node (lf 121508719763613) (lf 14564270217) (lf 1974479) (lf 113260167282716)) (node (lf 129205167055019) (lf 63228026216531) (lf 16712106216) (lf 136355548954736))) (node (node (lf 24740957921293) (lf 12148170901) (lf 6241869909) (lf 3260741)) (node (lf 963853893275631750) (lf 4228341807) (lf 66527500755017) (lf 3506547)) (node (lf 88521156264080) (lf 129207314768011) (lf 13577380161131920359472) (lf 1966192)) (node (lf 1433647) (lf 7852433491) (lf 139104060407996) (lf 1433647))) (node (node (lf 96216999387275) (lf 100617260679318) (lf 139103053717661) (lf 3424599)) (node (lf 972865490711134356) (lf 47834058006599) (lf 1630362445917470794) (lf 3506557)) (node (lf 127005875314855) (lf 1695823) (lf 134156727763122) (lf 119859250413626)) (node (lf 62125695688749) (lf 12617996333166656897046) (lf 3293443) (lf 62125695688749))))) (node (node (node (node (lf 1204363) (lf 11879702701) (lf 119311441649815) (lf 3514795)) (node (lf 927820697673220230) (lf 66524279021593) (lf 1135028616763637916) (lf 3391835)) (node (lf 32437539397651) (lf 56630687883271) (lf 15906726059) (lf 3441023)) (node (lf 1035927981531660455) (lf 12322848423588720623630) (lf 66528306159669) (lf 136351925076026))) (node (node (lf 7305658333200028598407) (lf 63225475784723) (lf 5973286937) (lf 3359023)) (node (lf 12013707411) (lf 103366643761306) (lf 12987084340327048937504) (lf 3359079)) (node (lf 981886983818403978) (lf 4899528713) (lf 139104396091627) (lf 138548129792016)) (node (lf 58827026571307) (lf 7583965201) (lf 1117027414004367540) (lf 138553095848026))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 12765570287405265141786) (lf 3391803)) (node (lf 47832446984211) (lf 139100906021045) (lf 1612345298024710182) (lf 3375473)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 1892559) (lf 133051376877596)) (node (lf 1417261) (lf 133605361361107) (lf 68727329366109) (lf 1417261))) (node (node (lf 95118293049483) (lf 1499191) (lf 8389369941) (lf 3342663)) (node (lf 31338296188951) (lf 1540256) (lf 13282196226605859799080) (lf 3252619)) (node (lf 12081004712) (lf 5167996941) (lf 1990771) (lf 119858445107246)) (node (lf 11142112670088899674126) (lf 14832804051) (lf 210015311609918) (lf 11142112670088899674126)))) (node (node (node (lf 4764852231) (lf 11879686289) (lf 118761685926038) (lf 3490065)) (node (lf 82209907429036952849072140) (lf 33539064422427) (lf 778319) (lf 3244381)) (node (lf 50031738707987) (lf 113812943986823) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 7046832169) (lf 14027448519) (lf 68727597867061) (lf 128656685744206))) (node (node (lf 110510650499207) (lf 63225878437907) (lf 136903762043081) (lf 3506479)) (node (lf 12013756563) (lf 68723570860085) (lf 63229100089443) (lf 3506535)) (node (lf 51129505521691) (lf 14564270279) (lf 139104396091565) (lf 117657945423896)) (node (lf 58827026554891) (lf 132505178579089) (lf 66528306077785) (lf 136354877866086))) (node (node (lf 11476787339) (lf 3825639475) (lf 120410684874907) (lf 3244349)) (node (lf 118207768879251) (lf 12685058205) (lf 15504007367) (lf 3482023)) (node (lf 2214830105) (lf 12175328519691929477130) (lf 1974385) (lf 1490998)) (node (lf 11879686315) (lf 133605361344659) (lf 14020102025498824769596) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 11437260579666835849238) (lf 8389369885) (lf 3359055)) (node (lf 119307280507029) (lf 696393) (lf 136905372803273) (lf 3539321)) (node (lf 56628540153895) (lf 14832738507) (lf 1666395641519685682) (lf 117659958689846)) (node (lf 11879702699) (lf 16443449557) (lf 8658034801) (lf 11879702699)))) (node (node (node (lf 11208302727) (lf 16174686377) (lf 5973401685) (lf 3244315)) (node (lf 7674638247921714299016) (lf 11584834533905444192282) (lf 6376071249) (lf 3440993)) (node (lf 102814874558603) (lf 127008023044231) (lf 62129722712109) (lf 113259361976336)) (node (lf 11342766217) (lf 1712209) (lf 139104933028083) (lf 126458199326806))) (node (node (lf 900812294115631238) (lf 100617462112403) (lf 136903761928345) (lf 3162419)) (node (lf 29139004497941) (lf 68723570810909) (lf 133606435250403) (lf 3391851)) (node (lf 103914386186389) (lf 15638077641) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 102815948431499) (lf 1728595) (lf 13872528070709319761976) (lf 136355146301546))) (node (node (lf 13624500363) (lf 7852204085) (lf 990912328639266970) (lf 3178821)) (node (lf 118209782145171) (lf 16980091037) (lf 66528037642343) (lf 3391859)) (node (lf 10805813401) (lf 129206375243915) (lf 13577380161132188991568) (lf 1785946)) (node (lf 15906250925) (lf 1089990970954113170) (lf 139104597410012) (lf 15906250925))) (node (node (lf 43433863553039) (lf 12282380454) (lf 139103053766861) (lf 3162451)) (node (lf 119307817394325) (lf 1745101) (lf 1117024664621220008) (lf 3391869)) (node (lf 10846928735012546469894) (lf 15906513101) (lf 134706483585203) (lf 136351656640566)) (node (lf 11745419407) (lf 16443416725) (lf 3187075) (lf 11745419407)))) (node (node (node (lf 13355835527) (lf 1466419) (lf 66526426882073) (lf 3227941)) (node (lf 3422773267) (lf 102816351084699) (lf 5973352481) (lf 3539297)) (node (lf 120409073868939) (lf 1035945575462789254) (lf 68727060930605) (lf 128652524994576)) (node (lf 15637749897) (lf 5436465169) (lf 139104664576181) (lf 136353804124246))) (node (node (lf 1812062219) (lf 102816619585683) (lf 1794139) (lf 3522871)) (node (lf 954862087250813074) (lf 12685107373) (lf 1892455) (lf 3178861)) (node (lf 103914386137229) (lf 15638012041) (lf 1974447) (lf 117658213859356)) (node (lf 129205167022219) (lf 63227757748243) (lf 16712106200) (lf 138554572243056))) (node (node (lf 9887797121270329483274) (lf 16443154611) (lf 6241869901) (lf 3293509)) (node (lf 963870386017198226) (lf 4228309039) (lf 66527500754985) (lf 3539315)) (node (lf 160532187676712) (lf 1053955576194228362) (lf 16175177937) (lf 1982578)) (node (lf 26941189349391) (lf 6241853525) (lf 1139544861982818492) (lf 26941189349391))) (node (node (lf 113809185431691) (lf 66524279136309) (lf 139103053652125) (lf 3473751)) (node (lf 972861642219094152) (lf 56630687899719) (lf 1630362445917470762) (lf 3539325)) (node (lf 100617059360903) (lf 44535523139655) (lf 133605831098546) (lf 126456320278586)) (node (lf 62125695688745) (lf 12617996333166656798742) (lf 3326211) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe123e3c3c90815 0x1f2e1ce87c9891e 0x223e6c33505f1 0x1c0c35347cf81a6) (w 0x1cc621487308fa3 0x1cd63de84290e69 0x223e9c04f0109 0x10a439447d5837e)) (q (w 0x1cc43d747d78ec2 0x1f6637686ea8e63 0x1f6e37586ed0d95 0xcd421e47dd8aba) (w 0x1f8621882f88fbf 0x1a5a313c7030c4d 0x12a4375c6eb0dda 0x1f9626b85b08fc7))) (q (q (w 0x179a3f3c01b0011 0x1ba23f4c60b0e02 0x1c0c34947eb8e06 0x1fbe38187008fdb) (w 0x12a43f8c5e70d26 0x13043e886e88fe7 0x19123fac4d70fca 0xe9c38e46458e06)) (q (w 0xe9c38847f78f56 0x1a4431047f98eba 0x1fee178815f0cbe 0x131c3fec6050d59) (w 0x1fbe3f786e88fff 0x18e2400c7e50bce 0xdb43e647eb8fd6 0x200e38186c686db)))) (q (q (q (w 0xeb417c48058e02 0xdec17c48078756 0x196c37386c09013 0x183a291c2f10a46) (w 0x5cc0f2460f8d3a 0x203631386c69017 0x1e8e3d184630e89 0x12a2385c70b0bcd)) (q (w 0x1042407c3a702a6 0x122c3ab481181a6 0x20560d681e69027 0x2240bc74d0ea2) (w 0x1bc431b4819848a 0x57c119861b0c6f 0x163c15785cc8467 0x138c2ac481b8bd2))) (q (q (w 0xcd4208481d83fe 0x200c353481f865a 0xc741d482f88d4f 0x10cc2e0432d865a) (w 0x1bdc37c86948753 0x1bd2411c4a71043 0xb5c3b148258c16 0x20a634e869a904f)) (q (w 0x1c24339c6cf0ce5 0x20b610b82ea9057 0x18bc33ac69d0ce9 0x20c6301863a905f) (w 0x22419c2db0ea1 0x20de08a88358232 0x1a4c342c7030d09 0x192e303864a9073))))) (q (q (q (q (w 0x1a2a323c6f90c8d 0x1a1437a464b8c96 0xbc430086609077 0x1c1c2f3483d8c46) (w 0x11dc1a884548e0f 0x1f8621687e0907f 0x492420c6050c59 0x9ba092c127000e)) (q (w 0x87c14941278fd6 0x19f6376867c9087 0x1c2233cc7030cf1 0x18b62f3862d0d9e) (w 0x1824318484583d2 0x19c633e86708c63 0xba2423c38907fe 0x212e16a8849840e))) (q (q (w 0x1dda426c47705f1 0x1a4a3b7c76f0836 0x1be437b484f8cf2 0x214e21985be90a3) (w 0x187242ac19902cd 0x215e0af86410de6 0x181e303869b094d 0xbc242cc20702cd)) (q (w 0xb7c3a7485b8cae 0x1804311485d8e9a 0x165c2df460182be 0x216610488588c47) (w 0xafc17281cf0545 0x17042cd885490bf 0xb0c15248558b7e 0x218e10682e490c3)))) (q (q (q (w 0x15ea432c8210955 0x209433748678b2e 0x21ae029800890d3 0x1a4c436c7030cdd) (w 0x1a1e37c868690df 0x1d82438c5970b75 0x1ff433f48738be2 0x9da43ac3ff098a)) (q (w 0x21640f8887784b6 0x21ee092805890f3 0x21f63a682dd0ea1 0x131243fc35b08a1) (w 0x1d643ae888189ae 0x2216353855c9107 0x1d643ae84d71106 0xfd409c80c09107))) (q (q (w 0x12343aa40a5814a 0xfd6257875a8273 0x97406048878ebe 0x220e44187608183) (w 0x22262f985f10f79 0xaf4445c2350545 0x33411f8278911b 0x1b3630286cc911f)) (q (w 0x1ba435ac7030d69 0x155c3ed85b69123 0xad40d682948fb7 0xa9c05782489127) (w 0x1bb436c48958546 0x1c0e38186d4912f 0x9a44cc3c30819 0x1fc004489b862a)))))) (q (q (q (q (q (w 0x1c0c363489d8102 0x209641286d4913f 0x1f6a450c6e90b6d 0x1f6e2f0851309ae) (w 0x70a451c1cf02cd 0x229615282a903a2 0x186c453c6f10be9 0x6bc454c15f0002)) (q (w 0x10a42da41af834e 0x22b62c187609157 0x1ba236bc6f90dad 0x15b2457c56d0e06) (w 0xda36ac60b0daa 0x22b43b148b1867a 0x17dc2fa8000915b 0x17de42886c88beb))) (q (q (w 0x16da459c5830add 0x12223f5c26f0fd6 0xce401d48b587ce 0x1da201dc1871136) (w 0x1d7219cc787035a 0x2a400447698a26 0x17941158296916f 0x1826304864c9173)) (q (w 0x131a326c2831155 0x191437a48ab82e6 0x22ee23785ca8c8b 0x157245ec6050c79) (w 0x178445fc3a70402 0x230e26b85b69183 0x1d4a337c8030cdd 0x204c1ac8803891e)))) (q (q (q (w 0x23162c085d686b3 0x176a463c19b0201 0x1572464c5810556 0x175a465c4d7074e) (w 0x8540b348cd8a4e 0x2132468c2d1119f 0x2136228847388e6 0x10363f080cf0819)) (q (w 0x2312469c20d0eb9 0x176a46ac56b0a22 0x1aea46bc45b0b02 0x192632486bb8d9e) (w 0x169a367c8bd0d59 0x22f62ee85d704c6 0x1ada46cc1ad0a01 0x192427f46b78df2))) (q (q (w 0x96c1234649852a 0x23761f483d291b7 0x1ae246fc5110bb9 0x15ac28186d90dda) (w 0x238630482908db3 0x79a471c6cd1181 0xfcc2ee480d901a 0x19de378867691cb)) (q (w 0x1bc433448e78cae 0xbc41a686570cd3 0x23ae16185da91d3 0x230a476c1fb0ab5) (w 0x144c2e848c38bc2 0x23c61e4845891df 0x1aaa479c5130ab5 0x9420946ab8dda))))) (q (q (q (q (w 0xfb417c46ed8042 0xdd440f840f11eb 0x74012839491ef 0x130c27d855891f3) (w 0xcf417c48fb83ca 0xc5420948fd87de 0x240610f827c91ff 0x7e2324c5e50c91)) (q (w 0x87c154490383a2 0x235646a84fc920b 0x23ea483c4d50b81 0x1814363862b0d5a) (w 0x18ec31e860b0c06 0xa0c26b826f0c72 0x180e0b985e50bc2 0x180a302c19d0b81))) (q (q (w 0x1aec28046038402 0x18ae1c7840a8c17 0xbc400088a70cad 0x18ee12d82e68c73) (w 0x18f62a485450971 0x1ab611082291151 0x135c0b988850985 0x229e13185aa910b)) (q (w 0x178444248fb8baa 0x24260d68648910b 0xa9a485c2410551 0x74c173490d857e) (w 0xaac2ee490f85d6 0x244e1f785d69223 0x121a48ac32f0635 0x12a2242c48505ee)))) (q (q (q (w 0x1a743684487874e 0x24661e4840e922f 0x15e2408c7e11021 0xf1c229891b87e6) (w 0x104c197840e923b 0x35c06c8008923f 0x11641b784529243 0x2496120857e9247)) (q (w 0x16d2493c23704f1 0x160c3f7c5e70fde 0x24ae3f884a49253 0x179c22086870e09) (w 0x122c2f68461125b 0xd141a48638925f 0x114402a835e868b 0x15dc2d3434988a6))) (q (q (w 0x144c27e493184be 0xffc42784a89267 0x24de0ab82e6926b 0x24e612f82630545) (w 0x135c21487e30b6d 0x24ee23084448fc7 0x24f622188390949 0x15ea34dc9170d35)) (q (w 0xe942ab49178482 0xf8441e493f89b2 0xe742ab483d82be 0x250e1cd84a89283) (w 0x6224a2c21505d5 0xb5c1734947832a 0x252e38285e69293 0x9ea4a6c46f1255))))))) (q (q (q (q (q (q (w 0x1184495494f82f6 0x254e160893692a3 0x1bde37b86f90e09 0x1c162e586f98bce) (w 0x24da330c66105e1 0x1fb4250495585ae 0x1a9c26047018e02 0x1a7434047ed8aae)) (q (w 0x179c37b85d08d03 0x255e304870c8def 0x18fa4acc5e7052e 0x8c207463f8caa) (w 0x1a6c250495b8816 0xc74205495d8aae 0x840c4495f92b6 0x258e13b827912c3))) (q (q (w 0x9dc13c816312c1 0x259635584c092c3 0x179a2c9c2570b25 0x1bc432b4805900a) (w 0x21f232bc2f10d42 0x135c26046a18586 0x1a5c33e83fc92cf 0x25ae056827892d3)) (q (w 0x172a32dc65b05e1 0x91a4b6c5570bee 0x165c2eb496f8532 0x25ce0cc84f492e3) (w 0x213e1ff884f0941 0x114232fc65f05e1 0x97c2d5497586a6 0x148a4bbc5790afe)))) (q (q (q (w 0x1bac2d84979839a 0x25864b085aa8dd7 0xbc2380c7010bcd 0x1a7434548e791ce) (w 0x25ee08f84588d17 0x1d924abc9570bcd 0x255c149476585b6 0x25f616082a492af)) (q (w 0x1f2a4bfc3010709 0xc4c20547cb8602 0x26060b484c28627 0x302415c82b0bcd) (w 0xfcc47d40c1814e 0x1f962f787e491f7 0x253a326c5f10c99 0x122c49d494f81a2))) (q (q (w 0x203e2f9880e9277 0x1fd240ec5ef1039 0x17cc24347f58bde 0x205e43e8816890f) (w 0x254249ac48d1269 0x123442749518916 0x25762f9895c909f 0x1f8a49ec48b1279)) (q (w 0x17f400047e38be2 0x17fe2ff80008bfb 0x22fcc5f90001 0x184c05140018bf6) (w 0x17ee30d815e8147 0x57a309c61d02bd 0x18840af461b8c3e 0xb8632882e082bf))))) (q (q (q (q (w 0xbc230ec65905e1 0x1c342f342f18cba 0x179e38485e68c3f 0x1842051c69d0145) (w 0x195430c46118caa 0x188637886628c33 0x17e2328c6f30cd5 0x1bcc30945f98de6)) (q (w 0x1876379861c8c27 0x186a000c6e70001 0x1b9c32d461b8dce 0xbc636282f08cab) (w 0x197a2fec6910bf9 0x194c30646598d22 0x17fe32985fe8c1b 0x224a329c3e91261))) (q (q (w 0x17b44a8465b85ba 0x197e1a3897e8cbb 0x1fea331c3290ff5 0x70a26ec4dd09be) (w 0x14c091466b80a6 0x2c44524691854a 0x20142ad469d800e 0x84410b81668d8b)) (q (w 0x1bc631f826c8dcf 0x246a1c5c6710715 0xfa42bf467187ce 0x76429a46f38af6) (w 0x20ec22247098bb6 0x119408685d10e1b 0x2b41e8483b856a 0x229605983d09127)))) (q (q (q (w 0x173248dc5ff0d49 0xedc2be45f78bee 0x59a4a8c21f1263 0x144c37b497f89da) (w 0x260e16185dc8def 0x212362c5130d89 0xedc2294985809a 0xc5c2094987820a)) (q (w 0x1d41828388862f 0x262e42886a89313 0x15aa476c51111d9 0x1aec33f498d8b02) (w 0xc0425783fb09fa 0x24ca4c7c3bd068e 0x160c25787e51122 0x264606880089123))) (q (q (w 0x1fea4c9c2cf02cd 0x8724cac51f0a3a 0x265e17582e703a6 0x155a4ccc51b0ff5) (w 0x144c2ab499b900a 0x1c2638485d6933b 0x110a4cfc3010981 0x2cc4b549a188ca)) (q (w 0x269613185dc9347 0x104a4d3c2c110f9 0x7c20949a985f6 0xedc1a38440803f) (w 0x26b62cf81669357 0xc2a496c3471259 0xe7438049af801e 0x11f423f82f88e03)))))) (q (q (q (q (q (w 0x1b0e30086c29363 0x59a489c3ed1225 0x22f2109c2190426 0x6342d942199226) (w 0x172a45ec4e30aba 0x2b41ea49b38a26 0xba24dac4110816 0x26bc1c249b78436)) (q (w 0x164c2db49af870e 0x16741e285788b27 0x164e2c985b09373 0xe124ddc59f0af5) (w 0xf024dec36906c6 0x2761fd83ff013a 0x59a4dfc37106bd 0x1a3c23849c18472))) (q (q (w 0x1041a744718caa 0x25e2347c389070a 0x135c2ab855d06d6 0x271617d84109387) (w 0x271e1b5836309f9 0x1222359c6010d65 0xc4420549c98232 0x273641084a49397)) (q (w 0x160c4d949cf8b9e 0x47c1ae845493a3 0x47c1ae845693a7 0x275606080fe88af) (w 0x12924ebc2c3054d 0x46c152496992d2 0x276e12d824893b3 0xa9a4eec2a9054e)))) (q (q (q (w 0x27860df89df822e 0x278e06980cf0011 0x279622a80b107a5 0x114c2be81051085) (w 0x279e1db89769087 0xfea4f4c30107f5 0x2cc34e49eb876e 0x27b615585ce8d3b)) (q (w 0x27be15f81b9054d 0x11524f8c51d0aad 0xf4c00380b106be 0x90413b49f38692) (w 0x27de165816693eb 0xbe24fcc46f094d 0xbaa23ac47908ea 0x16042de49fb8436))) (q (q (w 0x1a3c334885a93fb 0x2806303870a93ff 0x20842e84a03873a 0x11bc15a84a71043) (w 0xedc1a188d4940b 0x16fa46ac45308aa 0x10ac17c4a07882a 0x105c2504a09885e)) (q (w 0x10d417c4a0b88ce 0xdd43e64a0d886e 0x13bc2e047cd87da 0x28462d485be941f) (w 0x114a4f2c9e508a1 0xb5c2ee4115822a 0x16f250ac5111427 0xb2c2ee4a178b46))))) (q (q (q (q (w 0xb1c2ed4a198a56 0x150425d4a1b8b46 0x287e19b85c0943b 0x288638388970ad5) (w 0x1702511c2630b51 0x58c2d44a2589da 0x13cc0b34a2789ea 0x1bf41cb86069453)) (q (w 0x28ae11a81668c0f 0x248413d827902fa 0x1112516c1bf0372 0x27a2517c4a51072) (w 0x166c2df49e9877a 0x28ce23989709463 0x129a0ecc1d90bb5 0xdc42284a358d36))) (q (q (w 0x11dc4b84a3786f2 0x195e32b84b29473 0x1af251dc2d31325 0x28dc50446bd9052) (w 0xe744ce4a3d8792 0x27ae4f58578933b 0x28fe2cd823d0af9 0x28e65048a3d1471)) (q (w 0x15ea51ec52f0bb1 0xb92452c579114a 0x9044b14a41857e 0x291600180da9487) (w 0x2792523c19d09e9 0x13a40c44a4986a2 0x5442534a4b89e2 0x1a6c2ad4a4d874e)))) (q (q (q (w 0x162c111856c949f 0xbd418689b494a3 0x177e32985de936b 0x173a529c15d05d5) (w 0xe342284a558b06 0x2966168816694af 0xbac173820f11a1 0x296e17a848291a3)) (q (w 0x130a468c15b11a1 0x8ca0b7c4df02de 0x7ec2ac4233849e 0x93e2de82e509aa) (w 0x164226fc15905cd 0x23d252ec6590dc6 0xb0c1734a5f86de 0x9641f08a5c94c3))) (q (q (w 0xf3406b840e94bb 0x174452e85ca94c7 0x27b62c089ec94bb 0x10e617982f70871) (w 0x27b615289ed0af9 0x12a2371c6590dc5 0x12a2532c5570d36 0x6c42814a678836)) (q (w 0x4561e781148363 0x12a2534c3e507a9 0x1a0436e46eb8dd6 0x29b617b853494d7) (w 0x121c537c69b0ab9 0xef41fe4a71874e 0x192e325829494e7 0x16fa53ac21f04ed)))))))) (q (q (q (q (q (q (q (w 0x1f342dd4a778b46 0x167c2ed4a798bae 0x29f6304829494f7 0xb9253fc1d70bb1) (w 0x20842524a8183f6 0xaf40b3482188de 0x2a161f785a89507 0x293c2434a878b7a)) (q (w 0x83c0b34a4f874e 0x11bc4e74a89842a 0x11bc0a889ce9517 0xeec1348230939f) (w 0x18dc258856b0ada 0x265430085fb0d4a 0x9a60ca821c8463 0x13de19d819d09ed))) (q (q (w 0x18de2c7858d1329 0x8c2036c37300d9 0xadc15a84e309c2 0x16d42d887e50572) (w 0x160c2e789d10b96 0x214434987030bc6 0x8c634b87d90d2a 0x178c1d284e10ab9)) (q (w 0x16d6086844286e7 0x1742546c4290cb9 0x138c4ca4a8f856a 0x96c1544a9189c2) (w 0x46c1534a93854e 0x24f6231893c952b 0x2a5e1f783e50af1 0x224a54cc3e507a1)))) (q (q (q (w 0xe2c4f4489387ca 0x8f4151438b8602 0x164e37185929537 0xa92371c2cf05cd) (w 0x166c2bd4a9d848a 0x16bc2e54a9f847a 0x2a8e15f8a829543 0x2a9615380af0545)) (q (w 0x2a9e054804d0011 0x1d72554c54b0e99 0x1d8c4488aab8a7a 0x230c5554aad8ec2) (w 0x144427e86b90fb2 0x159c2578aad0432 0x1d6c2268343082a 0x28243b0828306b2))) (q (q (w 0x200c1a887e10e52 0x1bc210cc1391026 0x193447f86ef0186 0x87c05785810012) (w 0x8643af857f0af2 0xd642f284bf0972 0x1d84141844f06b6 0xd443f087291412)) (q (w 0x86609c88131006 0x864377c5470eb1 0x151c40142199006 0x2406480874e8de3) (w 0x17940d688b9052e 0x150c3ad854b0e9a 0x66c17548b99006 0x10cc0ae803b155b))))) (q (q (q (q (w 0x9ec3a788850ec2 0x226c45c87510236 0x221c3af83150822 0x204c47f83c90a86) (w 0xe5c2a387590272 0x1c4410081050722 0x14f43ae854b0e9a 0x16a201dc6091006)) (q (w 0x9242de82a30586 0x61c44281630ec2 0x1d3429e875d0e9e 0x1d642a188870a96) (w 0x23ca1c8c8030a8e 0x177436d87630d9a 0x178410f829b0ae2 0x6b43a8839104f2))) (q (q (w 0x5a44b981e50346 0x142f286310076 0x1d6c3af83c3076e 0x23fc1e48543110e) (w 0xe5c2a387591026 0x4e418a84110f9a 0x152c3a687110402 0xee401853d0eba)) (q (w 0x23cc2b588c50ec5 0xec1c8c6d30dbe 0xddc22a87110402 0x17841cb87cd0756) (w 0x1d7c1db83150822 0x152c3a6853d0eba 0xf242a188870eb6 0x1d6409c881311fe)))) (q (q (q (w 0xee17988030a8e 0x1ce21c8c5e10721 0x23c08d86df82a2 0xe443188611102e) (w 0x16e1d3837b00b6 0x7a42b881731201 0x1b4c36386310e06 0x16c41f48858bca)) (q (w 0x156c3b1851108e6 0xe9c100888511e6 0x23e403880810e22 0x1784179803b072a) (w 0x1d743af83b7062a 0x1d6c2a5874d0a7a 0x23fc1e48543110e 0x151c3ac81391026))) (q (q (w 0x2214460403b9006 0x1c404087110402 0x1f7c26b839511f2 0xec50487e10ec2) (w 0x1d743ac874d110e 0x14f42a3854b0a86 0xf0c1db83150822 0x200c47f83c90ebe)) (q (w 0xa5201dc1391026 0xe442ee86090556 0x23dc52b405b8bca 0xfb431543918826) (w 0x204c17c83c308a2 0x1d3a315c1391006 0x2a410c800901b2 0xe3420587cd08a6)))))) (q (q (q (q (q (w 0x200c1c8862b06b6 0x204c09c82f90786 0xe3640183ab075a 0x1fb21c8c3f30b7d) (w 0x12bc45687f5092e 0xeae3b084d70bc2 0xeb622c807f116d 0x204a24bc5430eb5)) (q (w 0xad4484462b88a2 0x23fc00d83948fbf 0x221c3ef47f5862a 0x47405787510afe) (w 0x22e627c81051026 0xad432d864511dd 0x22e4004811f0ea2 0x178427c85130972))) (q (q (w 0x191608287591026 0x11d439c8459092e 0x152c3a6862b08b6 0x151c409884d0ec6) (w 0x200c1c687f50eba 0xeb41ca462b8272 0x1fd4315830d0826 0xe3440988030272)) (q (w 0x176c44b898c875b 0x13fc3b182ab0d72 0x14440d687df0c92 0x4641bd87510e72) (w 0xedc082844b023e 0x1ae426a89648c57 0x144c1d584ff0b82 0x16441f81a30ec6)))) (q (q (q (w 0x1d6c44380650c56 0x152c2a182f90e9a 0xe5417d830d0806 0x200c2a3875900fe) (w 0x1d7c1e1875d071a 0x4e440983ad0792 0xc54040839480cb 0xf2c29e83ac8757)) (q (w 0xeb609c88031026 0xeb4004853d00c9 0xe3440181390756 0xeae29e880280cb) (w 0x1d7a1d6c16903d1 0x49c46146498afe 0x152c3ac874d02e6 0xa0c40185e50a8e))) (q (q (w 0x30c20a83ab0eba 0x102c50487610826 0x200c03283510272 0x248409c41279026) (w 0x196c093874e8cb7 0x102c20984310e52 0xc34409806506b6 0x2352093c1391006)) (q (w 0x1d823efc6b70dae 0x135426b83411412 0x22e632d874e907f 0x130c0b481731136) (w 0x221c3ef86a9107e 0x151c2a587590e9a 0x243af8081005e 0xf2c22783c90892))))) (q (q (q (q (w 0xe3409c830d024e 0x200c409835b06a2 0x1d7403283590eb6 0x86445c402f8756) (w 0xd6c09c840b0826 0x1d3a040c8031026 0x2bc207821904f2 0x20418a80090152)) (q (w 0x11cc1e1812788a6 0xd4409c802f05f2 0x200c409806506b6 0x1941c98802805f) (w 0x1d8444886488433 0x104c20a8a090156 0x25da354c3cb0816 0x22443af83c9123a))) (q (q (w 0x22463b187610852 0x5cc35c86ab0985 0xbe43a7883f1266 0xf0c32d8015110e) (w 0x282420584110f8e 0x1ca42a5874d1122 0x12e435480091022 0xd0c1c68139097e)) (q (w 0x200c409835b06a2 0x1d7403283590eb6 0x86401787630756 0xbc2278080805f) (w 0x19410c86f10eb2 0xe9c3ed402f9026 0x196c3a782831556 0x1d8c01787111006)))) (q (q (q (w 0x1d8420984150eb6 0x102c3f087291412 0xfb44e440658272 0x1941ad845108b2) (w 0x4e420588131006 0xe543fa898480cb 0x152c22884590f9a 0x4e403283510816)) (q (w 0x19601788131006 0x2061d3886511dd 0x116c23a86450e71 0x114422c875d0e9a) (w 0x12fc409853d0a96 0xc3418a875b0ec6 0xe4c09c880300ca 0x16fa032c80300ca))) (q (q (w 0x155a10cc5c1144e 0x22b426b856b113e 0x287a1acc5e10ec2 0x2021c6c2f91412) (w 0x1d4439c82b508de 0x240a9811f0232 0x1014219803b0e52 0xdd422a8219082a)) (q (w 0x17841c682f306a2 0x1d8c01787111006 0x204c1e483c30796 0xeb2040c75d0272) (w 0x23cc36988850c62 0x8643a684050402 0xd441ca854b00e2 0x200c2f285e105e6))))))) (q (q (q (q (q (q (w 0xf0c1e483b7097e 0x18021c6c8130272 0x152c3a6816d034e 0x4c2c583090cce) (w 0x1c0c26184ff0ad6 0x155c36387d10d6a 0xdf424685e10fda 0xbc38883a71006)) (q (w 0x282419089070a26 0x12fc040838d05f2 0x1c441d383590786 0x1d6c3b18513005e) (w 0x1d7c44383ab0eba 0xedc09c88130792 0x100c10c401380ca 0x144c1ac8013061a))) (q (q (w 0x221c1d5875d074e 0xedc1e483c30ebe 0x200c09c875b00ca 0x12fc01787111026) (w 0x4e40185430ec6 0x922032c5431005 0x64c41e408184be 0x230428a851704a6)) (q (w 0x15ac2b880910956 0x183c41486c709fe 0x18bc31386b70dae 0xe9c2f088170c52) (w 0x64e3a881ad0402 0x2d4083822f0145 0xd3433680010caa 0x16042b586d90dba)))) (q (q (q (w 0x135c28a876114f2 0xe9c2f088c10ab6 0x19b2051c1ad0402 0x145c1a682530c36) (w 0x15ac2b8816d0a2a 0x1c0c0f284ff0a06 0x1b4c36386310d6a 0x30c40f40b58bca)) (q (w 0xe5405a83370146 0x6b40c9807100e6 0xc84100837d0ea2 0x28242e0407382a2) (w 0x28e26a84d70ec2 0x1c0c0d189050ae1 0x28c46086c7016a 0x156a051c2010ebe))) (q (q (w 0x6b405ac511016a 0x1ce4051875100e6 0x112c239847708f6 0x10fc1be85e108b6) (w 0xe9c1e4875f076e 0x14442ad40738402 0x6b405a805a8147 0x1154082811f0ea2)) (q (w 0xdf42f0803d00e6 0xf243af83b7087e 0x130a039c201074e 0x170426a88c10d4e) (w 0x1d3c0b986030ec2 0x36406184050e52 0x1cc004803b01a6 0x14f42a5875d0e9a))))) (q (q (q (q (w 0x1d6c01787111006 0x204c1e488870796 0xee00980650272 0xddc3ae820100b5) (w 0xedc3158397065a 0x1d440d68047020a 0xbc3888455023e 0xf24443875f0eb6)) (q (w 0xc5400484bf00ca 0xbe400984730796 0xf0c401803b061a 0x200c55488130272) (w 0x16e2a588028077 0x1b640d682c30ea1 0x14442eb85dd0b02 0x17841d382010ab6))) (q (q (w 0x1d343ef86c91556 0xd0c227844900b6 0xf243af88870076 0x1c444018139076e) (w 0x1943ad8813005e 0x22dc207403b8026 0x21fc093845080b7 0xec40988030272)) (q (w 0x20fc471869880cb 0x10543e6833d0956 0xc3439c840b02a2 0x116c239847708f6) (w 0xeac3ae83a700ca 0x204c40181390bc2 0xec009802f0e22 0x200c37788031552)))) (q (q (q (w 0xbe31881e68027 0xee47981ad1019 0x15fc2bc825f048d 0x1ce28d85cc80cb) (w 0x104c207832f0639 0x49e1e4857e816b 0xf242bc825f0afd 0x4e4123857e8273)) (q (w 0x60413d416d8792 0x58c12582788327 0x12aa117c27b0312 0x120a129c8f30d36) (w 0xc262ed85d906f2 0x15ba18ec2010e29 0x17dc2ac432d8456 0x17042df84d50b02))) (q (q (w 0xd6636b856e869b 0x9aa1c6c63103c9 0x84452043938456 0xeb62ea8a228757) (w 0xd4c22a83790a1d 0x113e20a89c486a7 0xa9428386530bb1 0xf9c22a44ab854e)) (q (w 0x29d22f0c97b07a6 0x18240f2829102d2 0xf9c1e945f78c62 0x88415782908c07) (w 0xcc418f422185b6 0x191628985cc8c57 0x15b232dc32f063d 0x25bc2874667895e)))))) (q (q (q (q (q (w 0x175c2ec836f04b6 0xcec2de466d8a52 0x15e4059866d05f2 0x16fc54b85970af6) (w 0x1dc388466d8b2e 0xe22354c7530d4f 0xe7438b46c98602 0x1bc61d0855c8db3)) (q (w 0x29923edc29905c9 0x1d8a3efc5f3073a 0x12923f6c75708c2 0x17ac2ab47f588de) (w 0x20361ce83869007 0x187a408c5f31281 0x116c4c1481391c2 0x7440e2481f8a22))) (q (q (w 0x20ce419874e907b 0xd223b2c2df0ec9 0x2a8c174483f8a96 0x112c1f383d490cb) (w 0x23cc3378386910b 0x169a448c3a1068e 0x177444dc5d907e6 0xd1c38688ee9173)) (q (w 0x16ca386c5e50bc6 0x15ec3af48af915e 0x17942f188909183 0x230e230870c9123) (w 0xb2c295889b1431 0x226e16588948a57 0x3ea462c8e50b4d 0x7642eb48d58066)))) (q (q (q (w 0x231646285a483b3 0x238e1cf83a70f21 0x1d2e23084630e95 0x12a2472ca350ab9) (w 0x17942f184870db2 0x178c1008a4e8db3 0x178c49e48f78bca 0x54c1d387e291f3)) (q (w 0x20261da880891ff 0x1a9630086a50965 0x2d21c2c3470709 0x248c1af4901879a) (w 0xb7c3b8435f88b2 0x11bc3d347718ece 0x1c8a3a0c74b0e82 0x15ba391c7270b06))) (q (q (w 0x12e2344c689112e 0x17623a5c5390a76 0x1dc42349058b2e 0x211e2f283010742) (w 0x24262f285e312d1 0x14d248ec2bd05cd 0x247442c492186f2 0x59a49ec85d05d6)) (q (w 0x21a41c34941923a 0x24c62c0893090d3 0x24862ec89210bb5 0x25962148153149d) (w 0x25be207895b01b5 0x1d6a4c2c07d0011 0x25c43af498d8a82 0xdd42398482938b))))) (q (q (q (q (w 0x25ca4e4c3f31362 0x16f42df8a1f8676 0xbd44b985c0944f 0x25ce51385a907de) (w 0x63412a83690cc5 0x17342e585570396 0x11520c6c5eb0ab2 0x1d62331c35d0232)) (q (w 0x1f442a08a358986 0x1d5c23085cf0dea 0x17ac2b383c9096a 0x274c3ab4a578eb6) (w 0x1bd42e7845b08c2 0x1d7c125856f0e06 0xedc3ad85eb14ae 0x55c06049d38166))) (q (q (w 0x5c07f810107d6 0x2cc0b489d30012 0x1d5406a827904f6 0x19643518729082a) (w 0xecc17983b493a7 0x24e402982a48767 0x129a1dac25f04c6 0x135c2ac4a57873a)) (q (w 0x29e61668a9494cb 0x2332555c2c305c9 0x1772466c527134a 0x1d324d2c5d91392) (w 0x15409049c98a7e 0x168c16385d88243 0x2ac61f685be955f 0x13bc23989b10906)))) (q (q (q (w 0x286c1bc85a30b7a 0x13c42e04ab3955e 0x174c10b8564956b 0x13c455a87cd0b7a) (w 0x27cc4c78756956f 0x14ec29e87590ea6 0x1d543ad875f082a 0x2aaa4c7c52d1412)) (q (w 0x102c3aa49f3842e 0x2acc4f981669573 0x149e29385d89567 0x2ad655a8a7702cd) (w 0x2aee2dc82d10bb5 0xbe429682d10bb1 0x16e40b38abb07da 0x2aee55a84f109de))) (q (q (w 0x2aec50b8ab702cd 0x1594288898e956f 0x1d3a4c7c0130a72 0xa4410f822b04ee) (w 0xaac0f386290c8e 0x84c0ca85dd0d52 0x6b44c781fb0ac2 0x14fc29e874d10fa)) (q (w 0x16843a885390eb6 0x18a62de85970ebe 0x27943ab83470715 0x294a1c5c75f0eaa) (w 0x1aa41c58433104e 0x25c41b682f9075e 0x1d4c009875b0eb2 0x158c4d289130e9a))))))))) (q (q (q (q (q (q (q (q (w 0x14f429c853b0abe 0x59c31483350a7e 0x2ad420a8ab30b8a 0x2aec50b8ab71576) (w 0x8d4431885c8717 0x158e1a387568abf 0x1112314c8870eb1 0xec417c4647868e)) (q (w 0x244e2a187528763 0x1d324b8c11b08a5 0x144c4cd498f8a8a 0x282454c499b8bd6) (w 0x27960d684fe934b 0x1d82417c82f03d1 0x1054559c41b0b82 0x11bc41185ce956b))) (q (q (w 0x17b42f887c49047 0x14f42a384f4956f 0x12bc3ff85e69577 0x5de0bb84c28fff) (w 0xb9a55ec28d1065 0x107439b487990f2 0x10a439747378836 0x2afe10482ea8e5f)) (q (w 0x97c2bb80b30495 0xcdc29f84f49583 0x1cdc397879e9587 0x2b1612f82768e5f) (w 0x2b1e2078ac104f1 0x130a564c51312d9 0x1b1c2ab4acb910e 0x209641285cc959b)))) (q (q (q (w 0x372567c5490eb1 0x9e413b80ad02fe 0x152c3a94ad19582 0x102c198895e95a7) (w 0x1b6c3fe84c295ab 0x9dc2b5816915af 0xf24560875f110e 0x15243ac8ad5076e)) (q (w 0x13542c0854b0a8a 0x16fc2e0841d0eaa 0xa3420a87290fae 0x262c2614ad9957a) (w 0x2b6e20e87329317 0x240e171890305b1 0x165c481885905c9 0x240e139825f0496))) (q (q (w 0x2b7610382d505c9 0x2b8612f8adf82ce 0x82c38883a711c9 0x218c172875d03f6) (w 0x1d8c2308ac890c7 0xfa41ce83d510ce 0x1d6c3ae80d71582 0x18f4563875315aa)) (q (w 0x152c2a2853f0a92 0x16fc2e0858109aa 0x10a420e87610eaa 0x23963ab8729082a) (w 0x1d4c3ad870d0eb9 0x1c362a585450a7e 0x9ec13b80ab0495 0x2b260bc8166958f))))) (q (q (q (q (w 0x7c413b4ae3958e 0x178c4728abc95cb 0xa3443e8ad9051a 0x1d5419f8ab291cb) (w 0x40c06880d5006e 0x82c0b3826101fa 0xb9c1758209040e 0x10443aa4261882a)) (q (w 0xccc2e087610836 0x9840788415067e 0x2394146883310fa 0x5e40bf80369567) (w 0x56c0788ab304f6 0x20cc472887d04c2 0x103c3aa40f1851a 0xfdc2df87610836))) (q (q (w 0x9e407f80c107d6 0x208c3b14ab3882a 0xaac131816715ba 0x168c3b148238b02) (w 0x218c103846f02ce 0xb62411c82305ca 0x82457182e50b2e 0xe9c411816302c2)) (q (w 0x13542df853f0eba 0x1d5420d8ab50ec2 0x1ce40788ab301aa 0x5340ad81570e22) (w 0x17942f1841504c2 0xa3443e883311ca 0x1ce41d389f881e3 0x5340ad81570e22)))) (q (q (q (w 0x208e06a875484c3 0x218e20583310b81 0x1cba472c3011269 0x20aa4fcc4150b82) (w 0x1140f34ab38be6 0x19a42f3834f1082 0x282c250885b08c2 0x17cc2ad851d0fe2)) (q (w 0xe1c1c482fd100a 0xe742f9848f1566 0x19a616082e6869f 0x156a3f8c333006d) (w 0x1c04363845b11be 0x224a559c39d0fd2 0xfcc1d64893880a 0x22160588884875b))) (q (q (w 0x1b8a025c04b00d9 0x56c4a2406d82ae 0x23ce2f588f295b3 0x23ba52ac5e914a9) (w 0x124453948ef8bd6 0x197e249865e8923 0x27a2505c48d1415 0x123c3ef49e98926)) (q (w 0x295e2f98a568fbf 0x218a295c1650a55 0x17cc4ce4863885e 0x20fe2a2883e933b) (w 0x24a2400c5ef1001 0x17ac4b649298bd2 0x1c062f9870092db 0x293a45ec5ef1179)))))) (q (q (q (q (q (w 0x17b44e74a4f8be6 0x94e2f58252939f 0x2592375c5f10dd5 0x17cc13049658be2) (w 0xd362f5834c84c3 0x2aca2fbc2dd0bed 0xc0454a73891e 0x1407040898112)) (q (w 0x17cc49f408b81be 0x3862f68a0a81bf 0x203249fc42f1369 0x123c52b480d891e) (w 0x27462f789d0936b 0x1c022afc25b0abd 0x124c4964701891e 0x28162f68a04925b))) (q (q (w 0x270a01dc5eb0075 0x17cc53949c38bde 0x295e0ad808a9417 0xc041cf80770711) (w 0x16ac2bd4a73891a 0x6c00f4ab38de6 0x20f641e81f8803f 0x2082571c4af0985)) (q (w 0xb92410c5e50bc6 0xe7c3934ae785a2 0xe7c39e4ae98f2a 0xd1c41d4aeb8e1e) (w 0xa3429f887c9077 0x2bbe18084c495db 0x1ec2578c3bf0c71 0x9ea579c7950602)))) (q (q (q (w 0x178c5454af58036 0x21444774a8b8bca 0x6045134af78d2a 0x2bee146887c95f3) (w 0x21a257ec2d502cd 0x144c3ab85cd068e 0x165c560876308b2 0xa342f285e30b02)) (q (w 0x2bfe20280dc90d3 0x21a42df857901e6 0x13402887110742 0x1d4c125800900fa) (w 0x2ac12d875d0eb6 0x7dc13d827715ea 0xa342a2854b0c7a 0x21f403882ab157a))) (q (q (w 0x238c39041f7851a 0x17942f184a90db2 0xc57f85788db3 0x96c0e881c50496) (w 0x3cc13b81f90156 0xbac17285bf15f2 0x218c2998808838b 0x165c2cc8159027a)) (q (w 0x2b040e8804900ae 0x9dc0fc8ac71206 0x35c172826305d6 0x49c41d8756827b) (w 0x2b743b189730a26 0x9cc51d81670e72 0x364004813d02f2 0x1d742f285e301ae))))) (q (q (q (q (w 0x152c3a9875b0a92 0x151431e81c504c6 0x2bb417581f710fa 0x4f655e82e5051a) (w 0x17042bf80f315a1 0x131426384d5110e 0x21f455e816904e6 0xffc33f87fd051a)) (q (w 0x3c42f287550186 0x240c3228826898f 0x214426382770156 0x1d5418083ff0cf6) (w 0x30c0e28581027a 0xaac07885e50bc6 0x1d6431e875d03ee 0x1d4c2a2875b0a92))) (q (q (w 0xbac146887d0a96 0x4f65768abd05ca 0x2b8439c8a8b0ec5 0x2be40bc85811476) (w 0x21f409e827b04f2 0xb9417582ab029a 0x2af457680f1051a 0x7162f28874827b)) (q (w 0x209a0fbc5e311c9 0x5340ae87df0a26 0x18cc102855c898f 0x145c34c86130d9a) (w 0x1f7c2548287050a 0x1c440ad87290fc6 0x3c416e85e50bc6 0xb761ce814d09ae)))) (q (q (q (w 0x39430986410511 0x16dc263820304ae 0x1f643b185d90de2 0x145c28985810d9a) (w 0x1bac34c86970a22 0x17942f186d90fbe 0x1d4c3ae82db01e2 0xe7416e808d029a)) (q (w 0x1d643ae84d70ea6 0x1d842a2875b0a92 0xbac576854b027a 0xa262a2875a827b) (w 0x135c3e242db8a26 0x296417242dd8f62 0x4f443e44c795ba 0x1d4048413d851a))) (q (q (w 0x139635984e48b6f 0x2b4a309c463145d 0x4f410587110742 0x152c57d463395f6) (w 0x97c51388828c83 0x178c13d827902d2 0x64c319854f03f6 0x4f4104820702ce)) (q (w 0xb9a33dcabd15f6 0x118c0a687391476 0x17942f184a10952 0x4f457d820901e2) (w 0x1a5e1808ace8cff 0x1a5c1ff80c30cf5 0x179433f86930cf2 0x1b663198afb01e2))))))) (q (q (q (q (q (q (w 0x64c3ac83010cf5 0x20d233dcabd15f6 0x2ec0a280cd01a2 0x116c39c87291476) (w 0x213c0a6815102a6 0x2af407885e3126a 0x81c0b3820b0e22 0x30c09e8afb0412)) (q (w 0x1b643ab867b0d2e 0x2b9233dcafb0c66 0x135c3b085bd04be 0x157426a85490eb2) (w 0x1ca440786990d9a 0x3c42f285e301aa 0x82c388863303f6 0x2bec104820702ce))) (q (q (w 0x1d8234bcabd027a 0x1b6626a84d70b7a 0x3f43f0811906a5 0x54439487570e72) (w 0x203c33f8887029a 0x1f4441484c30952 0x1b642ae86c70da2 0x5fc0f684bb0012)) (q (w 0x97c11b825d02d2 0x9e413d87590472 0x3c42f285e30326 0x82c388863303f6) (w 0x2bec104820702ce 0x1d5434b8abd027a 0x8e457240f18cf6 0x190407887528327)))) (q (q (q (w 0x8de2898a4e81e3 0xd4e3ce85830f41 0x184e2f285e30c25 0x4f457d80f111a5) (w 0x4f6559875e81e3 0xe2319c0a901b5 0xfbc5114641867e 0x13c417285c10b7a)) (q (w 0x9040b382171556 0x21f442e83ab0abe 0x1a7457f467b8a7e 0x16a43a58539124a) (w 0x17042de83ef01e6 0xb9415e8aab05d6 0x1a5e05482a48cff 0x19fc10b853b0311))) (q (q (w 0x9e413b80211496 0x14fc42e887d0cf6 0x21f4516888c8cf7 0x19ac152467f90ba) (w 0xaf40b2888d0cd7 0x62406e867f0f3b 0x1a5c13b802102c6 0x157c15e885d04f2)) (q (w 0x99233fc53f10fa 0x2433f80ed076a 0x9e413b86970042 0x21f415e82e70abe) (w 0xb92076c53f10ba 0x35413c42658dce 0x157e07686e6876b 0x10a420d88230e51))))) (q (q (q (q (w 0x1ce43af88ad1516 0xbaa33fc7630ec2 0x14f43a948098abe 0x2acc0be84b8901f) (w 0x15b2411c24113ea 0x217437a870314ea 0x173a41ac75f115a 0x221c41a883b88de)) (q (w 0x1ce43af8759115a 0x2aac33d85e30ec6 0xb944d382ab10fa 0x20d629d853f0abe) (w 0x20ee2f186f51075 0x15b410f867f04f1 0x22b4443883b0e06 0x1d8c39c875f0eb2))) (q (q (w 0x19ec42e883502fa 0xaac43e8aab029a 0x20242af82e5134e 0x208a404c5390a7e) (w 0x19ec42e88090a72 0x157c43e8aab01da 0x21f452081670a7e 0x3b62af80ed0a7e)) (q (w 0x28f22afc1590e71 0x173233dc52f118a 0x178c28984af1316 0x107c18081c49013) (w 0x23cc3378388838b 0x7cc44681668cdf 0x290241aca2b04ee 0x160c3dd483b840e)))) (q (q (q (w 0x7b4172484f8f7e 0x21a615e888d03db 0x135c2b6889f0ab1 0xaea43ac5e3095e) (w 0x1d5a15dc61b0c9e 0x59c230825f13b2 0x20a410484a70b7e 0x156c20a86d105ca)) (q (w 0x25941d38a4f0ec2 0x17942f187290e22 0x3b43ae814d10ba 0x20cc49e815702b2) (w 0x147c15c87390c9f 0x3b43ae81c70396 0x96415d41c78556 0x144c47985cb0406))) (q (q (w 0x214414480f10bc6 0x129c34c86950d9a 0x53442e85e50bc6 0x56438883a7038e) (w 0x1d74419893d0e72 0xfac41f41c781da 0x97405380bf05ee 0x6cc22a804b0292)) (q (w 0x1d5c08d82a7054a 0x55c0e3845b08c2 0x24f442e873902b2 0x170a025c2ab1066) (w 0x12a0e3c76109aa 0x151442e404b88de 0x9662a5885c8407 0x48a15dc20905c9)))))) (q (q (q (q (q (w 0x170e55282a700aa 0x1d72368c3f30431 0x221c4cf483f873a 0x16ca43ec7550eb2) (w 0xb6c42e488389ae 0x156a16dc0ed0eba 0x1a6436682db1502 0x5342f1839d136a)) (q (w 0x3b43ae8833127a 0x1d4a025c04b0556 0x15fa025c04b04b2 0xb6c327489f8162) (w 0xb8c42e820703f6 0x1d5a327c833127a 0xa9c082811b1186 0x3b43ae88330582))) (q (q (w 0x1d4c101875b0096 0x20a44da48c384b2 0x534462c8ef0dfa 0x3b43ae8833127a) (w 0x1d4c101875b0096 0xf242bc420384b2 0x234e1e4895a84b3 0x230c39c846f0405)) (q (w 0x230e08d84548407 0x11bc39c84610eae 0x26d4569490388b6 0x20cc49e814d10ba) (w 0xb9249ec0ed0eba 0x193e41982c10c9e 0x193c39c846f1279 0x23bc1a189028c9f)))) (q (q (q (w 0x1a5435a88510a02 0x3b43ae864f0d26 0x1d6c0d182db0096 0x21744198203037a) (w 0x80430d82e08097 0xe9c2ab855b031e 0x1e72101c0f10bc6 0x85410781671456)) (q (w 0x56c17342db8416 0xadc15c82030e22 0x1b3442888ef0556 0x12c13386990d2a) (w 0x178c52642038a26 0x83c4a042b98bca 0x984170c2eb042a 0x1c4407887510bca))) (q (q (w 0x274a101c2030572 0x25b4155840f0a3a 0x109426b82e50eaa 0x22b40ca841b0842) (w 0x1d644b981890ec2 0x171400185450a82 0x1d7c11a821f082a 0x9cc07887510482)) (q (w 0x193e2a7875b0096 0x9840fd84d714dd 0x25cc0808a410ec2 0x60c00b8a2b0eb2) (w 0x9cc3278009129e 0x153c2e285e50bc6 0x904394888f082a 0x3c43a8804b046a))))) (q (q (q (q (w 0xc043408400802f 0x15042b787590dba 0xfcc22b8757077a 0x16fc2c085a911ba) (w 0x1d4c07887510bca 0x106c3b087550ebe 0x34406a80090eaa 0x8d400b827b0186)) (q (w 0x10542e2821f0482 0x3c43a8804b111e 0x1d6c2a18753073a 0x25ca00bc7290406) (w 0x66413185451486 0xa8c55a85bf0a82 0x2420d81bf0ec2 0x9dc1da80d10eaa))) (q (q (w 0x1054447801704f2 0x1d6c2a7804b0b8a 0x3c43a887290406 0x115e1708710802f) (w 0x179454589cf029a 0x115a327c0f10ea2 0x1d7a0a8c14d02a2 0xedc1de84578afa)) (q (w 0x17e430a80ca9067 0x110402181090022 0x19e447c890907f6 0x179425286930d0a) (w 0x6fc15140118bc6 0x223c4f682ab0246 0x20cc3af85811516 0x10fc00883b7077a)))) (q (q (q (w 0x3c43a8812b04ce 0x12c39483b50eaa 0x1794252869510a2 0x5ec13a40118bc6) (w 0x240ad80d1043a 0x14c08e82e705ca 0xa8c15281bd0372 0x3c43a8804b0556)) (q (w 0x15f4578875e8087 0x24242c083b707ba 0x2417e8303007a 0x30c068875307fe) (w 0x147444782790a86 0x1d5c021864f1042 0x129434986790022 0x153c2f285e302a2))) (q (q (w 0x3c43a882030eb6 0x12c39483b50eaa 0x10e1ae897a8023 0x34413d818312e5) (w 0x17142a089728197 0x3c43a882350482 0xedc02141098096 0x1d5424889090eae)) (q (w 0x42413d80c301aa 0x19e43b080cb0012 0x54425286930462 0x90411a823f0ebe) (w 0x80c3ad80170022 0x17142f285e30a9e 0x1ca407887510096 0x5e076875c8023)))))))) (q (q (q (q (q (q (q (w 0xb2415340118022 0x254c3a840cb9456 0x32c154410981e2 0x1ce408487288197) (w 0x287428740118022 0x1d5c49d83430213 0x144415381050236 0x1b34479855b0eb6)) (q (w 0x129c34986990d0a 0x178c10083a702a6 0x3b43ae874d0bca 0x80e07887510582) (w 0xbf610782151455 0x80c388815905da 0x1d4402582410582 0xbfc1ff430381e2))) (q (q (w 0x162c34989950cf2 0x193c25288210772 0x1d543ac841d1212 0x30c06c867f09da) (w 0x5ec016827b0342 0xaac15f8a2b0316 0x17942f182fd05ca 0x1d7c076875d0b8a)) (q (w 0x3c43a8804b0482 0xb60088739029e 0x29542e789fd0ec1 0xb9c0d0c5e30556) (w 0x1b34428855d09aa 0x8041d386990d2a 0xb4388815d0572 0x3942f183030e72)))) (q (q (q (w 0x3b43ae874d0022 0x1d4402582410ebe 0x564388402d81e2 0xa8a101c2e90406) (w 0xbfe07887510582 0xafc0b3817b04ed 0x1d4402582a3057a 0x24016800901e2)) (q (w 0xc0e16089de805b 0x4221eec0f10ea2 0x1d6c28882a700aa 0x1a6436688f30ab6) (w 0xbf438882b9074e 0x1d4402585e30482 0x7ec076875d01e2 0x1ce407887510546))) (q (q (w 0x6822fcc02d07ba 0xae43af869510a2 0x6540ce871113ea 0xafc171816705c2) (w 0xf7439c85f9057a 0x1d7407887510096 0x294a0d0c02d01da 0x28d2171c01101ca)) (q (w 0x15ec2a081e1095a 0x1d7c27083730482 0x160431b87d10d9a 0x2a2c34986990462) (w 0x17942f18429094a 0x53c155874d0096 0xafc15e81670316 0x3b43ae85130eb6))))) (q (q (q (q (w 0x2822118c0f10ea2 0x12ec06e850f06ae 0x66427689f504f6 0xd5e00185bf0b7a) (w 0x2dc306805f0265 0x1bfc4ca86610c32 0x193c2e784270846 0x8c43b083570b02)) (q (w 0x144c28e851f0eb6 0x3b43ae85e30a22 0xaf40b3818b007a 0x12c0788751057e) (w 0x17e072814f0556 0x1d644fa85431595 0x1d4c26a819903c2 0x26d42e0834d144a))) (q (q (w 0x10a43e888290ec2 0x208437a86fd082a 0xb8c046805f0ba2 0xaac15e82bf02ce) (w 0x3c43a8804b0bc6 0xb4076875d0e9a 0x4439c814f0342 0x17e12082a2805b)) (q (w 0xb60d0802d05c9 0xb0417f82410405 0x1d4402581a1005a 0xaa2016c01101e2) (w 0x23611f82790152 0x3c43a8804b005a 0x1d842be8972805b 0x208454582310b02)))) (q (q (q (w 0x2b40be8755083a 0x53c13c827701ae 0xaf415f873902ce 0x3b42e282ab0582) (w 0x3c43a8804b047e 0x2a413c804a816f 0x1d44025823f054a 0x2de00880b701e2)) (q (w 0x178c21489cd13a1 0x19a439c41338bca 0x3c43a8814d029e 0x23bc30380968343) (w 0xb9415582c105c6 0x6540cb804f0092 0x1e7442f81670386 0x12c2f285e304ee))) (q (q (w 0x3b43ae80f10ea2 0x1d6c008802d0342 0x78620a85c0809f 0x28ac388819d11ee) (w 0x4cc0e782db0ec2 0x90414c875f05ca 0x144c07887510096 0x13c076875d0eb6)) (q (w 0x4401681a10e9a 0x27d40108278809f 0x28ac13c41338482 0x244a101c02102f6) (w 0x15041d3875903ee 0x1d5410a841d0e22 0x28ac06180d905ca 0x80c13b827b0532)))))) (q (q (q (q (q (w 0x13c0df81b90012 0x68407887510096 0x1d74008802d016e 0x1a6c479401181da) (w 0x244bd8756805b 0x3642028343068e 0x1f4435a887d09fa 0x13e27c80f10ea2)) (q (w 0x1d5a05bca2b04ed 0x133451341a19122 0x1d6a0fbc5bd01da 0x153c27a8541046e) (w 0x7ec19d84150bca 0xb9c388814d033a 0x1d8c076875d05fa 0x2dc0e981d70bb2))) (q (q (w 0x16fc0788751033a 0x1d4415f82e504ee 0x6c55340b781e2 0x3c43a8827d0552) (w 0x15ac1ec818c8463 0x1b1c37a85b10b66 0x1ae435a87d9112e 0x178c44384d709fe)) (q (w 0x8de3af875b0a26 0x23d213ec5e3115d 0xb6e2078413065e 0x7e2171c5470ea5) (w 0x26843ab42318462 0x8c40bf8009023e 0x173439c86f50d0a 0x74c08283b70162)))) (q (q (q (w 0x242c49282ab0592 0x17942f1824100be 0x144c31e80f10ea2 0x14fc3ae85450eb6) (w 0x22e453685a68463 0x7bc55542c99242 0x1d44025876305ff 0x170a1a6c85d01e2)) (q (w 0x15144904357889a 0x14fc1a6893906e7 0x82456e81670586 0x1d4402587631556) (w 0x2ac2025c85d01e2 0xfe455c434d8b42 0x130422184a505f6 0x1b743fe868b1052))) (q (q (w 0x178c443856d0db6 0xae21eec75f0bca 0x83c38883a714de 0x28ac3ae82e503f6) (w 0x1d442f18a2509d2 0x12c2e084d501e2 0x108c1ee87588847 0x12c02f85c109aa)) (q (w 0x3c43a88151043e 0x151c314856c87bb 0xd1c34987530e06 0xf7420a8613094a) (w 0x17642c081090eb6 0xd5c3ab837902a2 0x26c423982f90e72 0x87c3af85e50bc6))))) (q (q (q (q (w 0x221422d81050546 0x3c43a882a700be 0x1b521eec04b069a 0x12940848693110e) (w 0x178c095815106ae 0x17c3af82a70bca 0x1d44151821f0096 0xb9a1abc45b01e2)) (q (w 0xd5c39c8423826a 0xcec2de85810ba6 0x3c43a882a7082a 0x34407f444d87ba) (w 0x102c3aa841d0e52 0x120c1ab811f0012 0x16042e984230e72 0x17042df8331067e))) (q (q (w 0x22145528759089a 0xa8c11a80a500be 0xd340788751054e 0x2961ee82f30096) (w 0x4d4198c2fd02b9 0x170421b82e705ca 0x12c1ee80a509d6 0x3c43a882a70546)) (q (w 0xd360ce8aaa814b 0x1d441abc5311456 0x29021eec04b01e2 0x13cc515842383ae) (w 0x17041ee82f9089b 0x176c2d082a30096 0x3c43a880a50bba 0xb9c19882e487bb)))) (q (q (q (w 0x1d4402582a3086e 0x11a4474433181e2 0x1294022839d08c6 0x37c27e84ff0952) (w 0x1b7436686bb1052 0x1d6c443856d0db6 0xd8429685290eba 0x178c0a8833105f2)) (q (w 0xa8c10f875f0bca 0x14442ed85a10b02 0x17c3ac80a50bba 0x1ce407887510096) (w 0x1002022c3dd082a 0x1a041de87530602 0x8c36e8755072a 0x15b4061801b01b2))) (q (q (w 0xddc101888704f6 0x17941b885310a52 0x1d7c02580f10ea2 0x7600e8af48663) (w 0xcde19b83350b81 0x17021bbc30f0729 0x2419882f9089a 0x29e43ab82a7022e)) (q (w 0x17742c08759008a 0x2a9402f82a3043e 0x1d4405285db0b42 0x15ba1eec04b01e2) (w 0x1d541de89e914d6 0x1d7c1ee84151412 0xa9c08b80090662 0x11453c8757154a))))))) (q (q (q (q (q (w 0x17742ed85810eb2 0x17c151821f014a 0xf7602580f10ea2 0xd0c1de8689088d) (w 0x1d4c49f83770eaa 0xbe400e833707ba 0x45c3ab80090662 0x17943ac804514f2)) (q (w 0x87c025805f0ebe 0x2a9415381050546 0x176c2d085810bba 0x1160788751014a) (w 0x53417e88f70e21 0x3b417382e50eba 0x170420a85490e9a 0x3c43a882f909d6))) (q (q (w 0x101c18d43318096 0x5f413d84d30046 0x28ac25e84ed144a 0xcc417985310a52) (w 0x168428880450a8e 0xa8c05285db0bba 0x3c43a8804b00be 0x11607887510586)) (q (w 0x27d413b8235150d 0x11402580f10ea2 0x11bc1818738814b 0xc0e07887510022) (w 0x24022831b8ec6 0x90411a85a88663 0x2a141188166866f 0x12c02285810ec6)))) (q (q (q (w 0xcc40bc85bd1272 0x3c43a8804b014a 0x5941018276814b 0x16f41f78a85066e) (w 0x3c43a880a50266 0x289a052c0450096 0x42198c18301da 0xb94160873908de)) (q (w 0x8d405b8167033a 0x12c2dc833104ee 0x291a1bbc0f10ea2 0xddc2a481f901da) (w 0x1d8c025801d0662 0x29419d85b9008a 0x155c02786c68663 0x221c38885130742))) (q (q (w 0x7e42a2807d0eb6 0x178c3ac84f5033a 0x12c4fa833b09aa 0x25fc3ae80f10ea2) (w 0x152c3a9853f016e 0x2942dc80450ec6 0x8d413d83310012 0x3c43a8804b04ee)) (q (w 0x2402287630606 0x16e40fb404f8662 0x16a2027c0a5009e 0x24e417a81670462) (w 0x17042df84f50b02 0x12c07887510a92 0x13c29f80450ec6 0x1b6c3fe887c814b))))) (q (q (q (w 0x221c1f4856d15aa 0x1d4c26a85810b52 0x15142e085bf0eb2 0x1d7c10f85490a96) (w 0x58c0bc89f504ee 0x12c0788751014a 0x42052c04f008a 0x1ce4229875708ca)) (q (w 0xa6c16083ad07d2 0x27d413b82e50b52 0x1d440b18199033a 0x16fc022876301e2) (w 0x13c02580a50b82 0xd240d0875a8023 0x2aec2a087530d52 0xbdc1f983e909ea))) (q (w 0x7ec19b871105ea 0x59c520885f041e 0x17043ae8011111a 0x2943a680ed0b7e) (w 0x12c0788751009e 0x8c0450ec6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,136900607361087),(9,95),(11,917567),(14,12282093703),(15,118211594018951),(22,13023964328121953026096),(23,15975159617400802197518),(29,2535581007247054731934273276076046),(33,1058466323049701515),(37,1491007),(45,7969961829221534875782),(47,1094478076094898346),(50,8966135548799832473746),(54,12147990681),(57,114852675792886373519163437),(64,1103514961828012178),(68,113261375783055),(69,117659959230615),(70,102816619511955),(78,6937420966373282454330931436748870),(81,13577871061738244931632),(90,8486470663288824971398),(96,116560246309013),(101,6899906535768945041562),(111,1657386792527913033),(112,1585335794150318160),(118,1974335),(120,516155),(132,1090000867967975594),(138,1094495670428213395),(144,914332989407846546),(146,119859250954395),(147,1094498968963571890),(153,133603213631623),(156,1094498968963571893),(158,9298276030114096889970),(168,12549627933),(175,222104838832168),(182,73450582456316567458594962),(183,13208413748962376736809),(187,7261830578286269596016752739024902),(198,63145794036037720617211347521329856569),(201,1094475326913126575),(215,32340684347767820887670790),(216,13355924648406880313355),(226,2454429084703073424759330862997526),(227,134154915086441),(236,139104597278893),(240,16712007769),(246,103365838463143),(257,842273747176317063),(265,132503232192657),(268,623997044361407791259610415304),(272,11585118260682304167978),(279,599232499111764944048062873734),(281,34456489031063754745643026),(283,4908922517805486298066573117087786),(295,111230362982076263191945324),(297,309519165923766793322409361440),(300,1099011914909573335),(304,12987232991552560046174),(306,16174776500),(308,8855234388183685062800),(318,299616552599050415966396022834),(324,1433706),(348,12987016785231180177425),(349,12617900201),(356,626472622208523650349258932396),(365,995413729243398294),(366,9298276032309361516649),(368,12550668433),(369,1892430),(376,220457719136328),(382,842273747646161041),(383,139100771705003),(385,783719802979983423),(388,9335151499467107565724),(393,1040450275608510671),(395,1040449725516660871),(397,1135002775018627135),(398,6862837375892594237487),(406,13651113095329265180727),(411,9298262511619103187123),(412,9150422825756194070571),(418,27506161805062804009533446),(420,8634067138824709456076),(422,139103858811049),(423,20771479608894411059501318760839897102),(425,9298249001915302977622),(427,76473302896767659297661107),(428,1878064824006098994),(431,8634062630277010899082),(438,119311240405195),(441,9335151511560124752044),(450,100949253964441708053258310),(453,139104932995244),(454,15975159617400802197542),(456,136904030486741),(457,93695994050526330485137446),(468,136904768675993),(469,16174768301),(472,1085484072456257681),(473,131955422773392),(474,118209782366361),(506,128650578813027),(518,7933045819780329840787),(529,15906332845),(540,136354006221005),(551,118207567044679),(555,134154512908402),(568,37480131907821365445066780),(569,139103053766856),(570,121510733349021),(578,138553297944732),(579,12987016786332369551377),(584,12618090910408166268950),(587,1695850),(597,76473708734147778764562586),(611,139100033507496),(622,36573880323514957748928556),(623,12617752721),(626,36271648864101102147436584),(635,1117024664621359281),(657,37480722275689318188646444),(659,1139544862318485692),(661,9335169527061300076717),(687,10805714972),(689,119853948723275),(713,62476312257366017395436919340032163912),(730,104575551798932480008347677),(731,673463562802440916150167601159),(751,76473708738656327737770163),(752,599229175598864247485581377675),(755,233105055793214),(762,213856219643910),(763,130872971751863002314694698),(765,213308745809960),(766,222652312666118),(767,224851335921670),(768,224853617901608),(769,1089992620221554834),(770,136903694622889),(772,3547451),(773,1914089222441615402),(775,3514641),(776,3547409),(781,218256548134952),(782,216059672625224),(783,237503102304318),(784,3187015),(785,139104933011672),(787,3383599),(789,1049465171377447046),(790,166584602312766),(792,3547439),(793,819740354534367366),(795,37783396502006285545832488),(796,3099395317538511470598),(797,12148170912),(798,1859759),(799,3547447),(800,1049431082355728518),(802,114852675792886373922201660),(803,104576031423286146071388186),(804,124258908258418),(805,12802319643320634392602),(806,1693419988129865753),(807,4612208484366902853661),(808,3219787),(809,136355885244595),(810,218258695880776),(811,4206317070399232901192),(812,222656742391880),(813,1035947225669755014),(814,562999987106463776),(815,100949254004974105169363023),(816,224306009833544),(817,1058466873409249419),(819,13651113095330943262770),(820,12550668445),(821,70729097265498520043225259),(822,9335174031210683580598),(823,2535581007247571321844127028871182),(824,133605831188693),(825,3481935),(826,3514703),(827,3187027),(829,76473708765689468830515373),(830,3449175),(831,5111781311526470793111659281350688),(832,3514711),(834,3383643),(835,3416411),(837,3514715),(839,6775141880085588885621298107613254),(840,65893393987040003142942866),(843,846779546229465235),(845,3023201),(846,1053958323832209555),(848,139100905914431),(850,4206317070397085155368),(851,79170139185167),(852,113259361722383),(853,3449191),(854,17833685210871661313736710),(857,198465338834984),(858,3383659),(859,3416427),(861,3481963),(862,2974049),(865,200664362090536),(866,316950433158366405036788400176),(868,100949106390486919353589774),(870,3481969),(871,2941239),(872,5111783788315420822729688700616904),(875,3416435),(876,134148002750567),(879,10469253137),(881,12148015261),(883,16174710961),(885,36574286156393677350109216),(886,118211594215559),(887,1695846),(888,111225898279992691517685777),(889,133605831123122),(891,316950433158366405037593706556),(892,209465555796030),(896,508957341333971006),(897,3383667),(898,38690238436163497690366014),(899,230906032537662),(900,9335151511563212128460),(901,235304079048766),(902,52895116708539651506798618),(913,9298248963432396005392),(919,136353804386393),(920,1117019161626460249),(922,1117024659184681049),(923,136349643120727),(928,138553096110173),(933,1974499),(946,102266258841655),(948,131949784834155),(951,1117010367546597430),(952,981884786002575423),(974,8633918500243850543278),(977,1080983767806247005),(995,1094495120471548102),(996,1504246261309063238),(997,12322934004626561294410),(998,14832836817),(999,968358042658816138),(1000,3383655),(1001,783720353071489158),(1002,1058448728246075526),(1003,16644243545),(1004,3449209),(1005,102816351125675),(1006,13909421554458692288560),(1007,4169450606598625550368),(1008,119311441690777),(1009,299615645461918801333137440793),(1010,13872496542763753201752),(1011,83022926962826),(1012,227057741840446),(1013,2596448042192239092483072089964566),(1014,16913219677),(1015,38690090862203211029659704),(1016,896308694488260742),(1017,4722789869618498879520),(1018,106390195055571873393016861),(1019,1080990364070625361),(1020,16107307089),(1021,3099395317540793450536),(1022,3481959),(1023,316947410622438425180156444710),(1024,36574286196931022201487422),(1025,13577366650333306880080),(1026,202868486029374),(1027,116562259992721),(1028,20771540478413699246004402463181340710),(1029,91277699689437103546294314),(1030,1504264403250921486),(1031,1974350),(1032,1657386792527921231),(1033,38689094494810157191938090),(1034,91277847263391892245962766),(1035,11142671185715952746510),(1036,1094477525801844870),(1037,14020088512500382261301),(1038,13577348635934796931113),(1039,139100771164253),(1040,37782916756028488824389661),(1041,623996742166819330510256767145),(1042,13688060632172052971580),(1043,12684861564),(1044,3514721),(1045,184176788357182),(1046,16174620832),(1047,12359597778953730048014),(1048,3449143),(1050,842273747377684648),(1051,120407060603014),(1052,2892123),(1053,12550791341),(1054,579413066993516285054074077322),(1055,16106790991),(1056,3481903),(1057,6369280803736156874078513518837819),(1058,38689094494803559316766734),(1059,2292167327460309667052344253267985),(1060,103365838479520),(1061,139099966382240),(1062,1139531116342493384),(1063,9298249016208954138736),(1064,3416445),(1065,136905573982361),(1066,1121529912374952103),(1067,172077059768360),(1068,12081045679),(1069,213310893555784),(1070,12215238719),(1071,12550815917),(1072,139100771729562),(1073,136903627784393),(1074,102816149733536),(1075,1139547611231699122),(1076,842273747780362407),(1077,94018647244934),(1078,3383631),(1079,2892111),(1080,1139547611231748312),(1081,2031745),(1082,20106926480521241346459497879342301232),(1083,103916131229862),(1084,100617193644192),(1085,539802914745270831757384581259),(1087,990912328639307915),(1088,13208413754460270542886),(1089,113643749955257346237980728),(1091,133056611278947),(1092,16644964481),(1093,846779546565255338),(1094,102816619602090),(1095,102816619372691),(1097,119861331779735),(1098,8929070911221921120426),(1099,3449203),(1100,8080646800016091431062),(1101,76473487157030168680571050),(1102,113809252556943),(1103,1094498966211616915),(1104,15200693644016407478328),(1105,98967926169768),(1106,9003105606939157643476),(1107,1135043461982617789),(1108,1918659564040838266886),(1109,13208332681418425950255),(1110,138555109056627),(1112,977373487780929670),(1113,13651153631026661179442),(1114,1135028616293875868),(1115,85222285721734),(1116,9335169527061367193780),(1117,14020102025498824900637),(1118,113652604392412726822567977),(1119,13577380161131920089105),(1120,134155586650226),(1121,990912328102273181),(1122,37783101309053563033845792),(1123,7969790669896042094742),(1124,139102985822269),(1125,111225898316026437949587473),(1126,1139543212648267957),(1127,98967926177937),(1128,16979796113),(1129,1094495120471548039),(1130,65289410570967669760229511),(1131,139100838338653),(1132,13355929156954310008879),(1133,851282596369686674),(1135,139102986403949),(1136,15975159623998677336106),(1137,131955220422673),(1138,316943783143931241201653776406),(1139,186372858675272),(1141,139104597278907),(1142,13577871088677286715472),(1143,14020088508102268911676),(1144,1094495120404332698),(1145,13577366650333239574576),(1146,121510599164104),(1149,136355885326525),(1150,134704738697353),(1151,36574175471425633317494801),(1152,73450730012249808406995078),(1154,1139547611231781052),(1155,16711876713),(1157,1094477526070542490),(1158,102815948423322),(1159,1417376),(1160,139104060407869),(1161,1925198),(1162,977398780709625990),(1163,1099011914909311159),(1164,1094495120471548054),(1165,195164521971718),(1166,12550840480),(1167,118211594494102),(1168,9335151511563211866284),(1169,120410617782426),(1170,1094498968359362743),(1171,100617461874835),(1172,37783396492988639521259576),(1173,4722789871818059005984),(1174,38689574245281106435366974),(1175,562999986703908926),(1176,133602609111123),(1177,13356005721448725102666),(1178,38688873246482259215908886),(1179,12617752729),(1180,134702725243050),(1185,106390194915956985806004256),(1186,11342708881),(1187,1035925232752582790),(1188,16979853469),(1189,228707009282110),(1190,38690238337073308623962141),(1191,100616656593031),(1192,134156726722611),(1193,12550643865),(1194,16979828889),(1195,38689094494810157191938074),(1196,38689094494809606832078874),(1197,118761685926023),(1198,34156139369259239916372048),(1199,8486475169637500305608),(1200,623996742240588306150480822446),(1201,1035928531555958952),(1203,13208413754460270772294),(1204,316941063208415568323806494742),(1205,116010759110803),(1206,37783212016548400826384464),(1207,7969961829223346929810),(1208,990912328639144093),(1209,76171514204273412018700455),(1210,1058466873409683661),(1211,9298276039463033012434),(1212,37480722275689318188646449),(1214,102816283861146),(1216,1612380482799722594),(1217,139104060407995),(1218,788210208870621318),(1219,120960976576539),(1220,100949106390483070995275783),(1222,1892458),(1223,1925166),(1224,824242854582960266),(1225,103915392925853),(1226,37783101318056363772248104),(1227,1080959579356135568),(1228,309517956997911143298609086504),(1229,37783101309060161110409278),(1230,13577366650333239771215),(1233,14161469587),(1234,9187460452737296728210),(1236,118211594076231),(1237,104579868404601372392775759),(1238,1139545412208001192),(1239,6775131975356348764950071230414920),(1240,139103053611165),(1241,114852675792886373922201692),(1242,1585329197416046624),(1243,132503768924305),(1244,1139544311555875029),(1245,1139544311555596466),(1246,12322848430735546228806),(1247,1067481768373346442),(1248,1094475326778867880),(1249,61147003124512628533347499552801423432),(1250,1139547610761887858),(1251,1630361895557636173),(1252,1974318),(1253,1040450275608510665),(1255,37783211930969009836761105),(1256,114852565094406983399596124),(1258,65289816484907333759189128),(1259,139100771664026),(1260,986391685037965469),(1261,1089975025887764626),(1262,8929066404872709161106),(1264,1058449279075721355),(1265,118207768879242),(1266,13355929156955920621615),(1267,9298276039463033012307),(1269,846824740312332085432238661702),(1271,129205167038618),(1272,111225898334040836526440525),(1273,139104395681961),(1274,133603213631654),(1275,1139514622124392616),(1276,127557711364185),(1277,16174547089),(1279,55497418992198156086805039802011418694),(1280,4722789871817522135072),(1281,38689795615217739759075360),(1282,37782916783059432370339869),(1283,16712106073),(1284,136903762043084),(1285,76471494575352151798169648),(1286,136903761952921),(1287,136905372664009),(1288,9298280542512233480372),(1289,139104060407965),(1290,139102986149997),(1291,139104932921525),(1292,1139539913106481325),(1293,1139547609687875765),(1295,1080992019110371495),(1296,38689906390261073732845630),(1298,136904701575337),(1299,1121530463741853863),(1300,1121524413810245804),(1301,842273747646120104),(1304,136905506881717),(1305,9335174031210750632136),(1307,130306826453197),(1308,9335174031209609765079),(1309,12684951709),(1311,1121529911972421813),(1312,12550799533),(1314,819738705199775883),(1315,1080992019110232241),(1316,73148129640483477639520461),(1319,34156139324219942154534929),(1320,13651153627726985224245),(1322,14020088512500852293692),(1323,963870386621178001),(1324,139100905898152),(1325,995415378108162204),(1326,63140926257734053179022696360545189960),(1327,121510599155912),(1328,16980074656),(1329,1094493471136735379),(1330,111225898316026438285582384),(1331,106390195037557474816819232),(1332,1089990971155439762),(1335,13023977838920633810992),(1336,316946806048807617726653923345),(1337,12322888959833657434129),(1338,12282282035),(1339,139104932790453),(1340,1139531114798727325),(1341,1139544311153000629),(1342,15975159623998677270554),(1343,1139544858761240749),(1344,1540145),(1345,103916399591592),(1346,1135041812513890484),(1347,9298280542513307263156),(1348,12081045649),(1350,4612231004014239809561),(1351,114852675792881974466011165),(1352,37783396483989687744757812),(1353,102816485294234),(1354,986391685037899933),(1355,133605831155925),(1356,981904030141407378),(1357,1094478076094881962),(1358,1094478076094660755),(1359,1121529913046163637),(1360,940873120095347690419899826265),(1361,12685107368),(1362,103366643761299),(1364,1695790),(1365,16980074672),(1366,11342708873),(1367,1139547610761617589),(1369,9298276039463032750258),(1370,15569985623),(1371,16913465473),(1373,128106997809320),(1375,11745435808),(1376,134704335896755),(1377,1049465171041706152),(1378,134702456807590),(1379,1089973376687440038),(1380,824257699600760999),(1382,15200693639618629533776),(1385,1433678),(1386,8597218685024632193230),(1387,1670892643272114214),(1388,11342651537),(1389,1053925882802675799),(1390,16979976365),(1391,139100301942952),(1393,13208386729564038815782),(1395,16980025520),(1396,1135020365459718225),(1397,927827294809628700),(1399,13208337187767973437478),(1401,9298194954321929101383),(1403,13023964328121953124412),(1406,139100905963688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573021,get4 s2573021 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573021 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf44b9817d02cd 0x3c43a880ed057e 0x23400840458096 0x4602580f10ea2) (w 0x13e3b182c713ed 0x12a052c0a904f1 0x2360788751011a 0x29611f80a50541)) (q (w 0x2de07882c10ea1 0x8400486a10635 0x234025827704f2 0xaac232870c8343) (w 0x1d5c05b8739020a 0x9e40108009023e 0x3c43a882a9011a 0x13c02582770342))) (q (q (w 0x1d4413b81a102f2 0x1d42027c04b01e2 0x13c14d80f113ae 0x19fa05bc0f10ea2) (w 0x216413d82eb029a 0x8d412082ab0022 0xb0407887510096 0x3c43a8804f016e)) (q (w 0x135c29f875c8343 0x15b436d87fd0986 0x6043ac8545110e 0x2dc45681a102d2) (w 0x1d7c10f80110ec2 0x1d44025804f0482 0xc0c00440b781e2 0x1d8c046804b02f6)))) (q (q (q (w 0x9ec0a8867e8303 0x4402580f10ea2 0xafc51581810e72 0x90405b86a10582) (w 0x12c0788751009e 0x135c404404f8556 0x59c0be8759016f 0x3b415f82bd0eba)) (q (w 0xaac02580f10ea2 0x2da0c0c58302d2 0x222c3a840b78b06 0x686027804b01e2) (w 0x443b084d7002d 0x1d4402782a283ef 0xf7c0c6423181e2 0x22e2150c51313a2))) (q (q (w 0x2aac181c2c903ae 0x1bd43f282a10ec6 0x1b6c38186cd0dd2 0x1d6c443856d04fa) (w 0x17c3af80110ec2 0x3c43a8804b009e 0x1d74118821f0342 0xe2213ec1f701da)) (q (w 0x1d4c35482fb073a 0x1d542f285430816 0xbf442c874d0836 0x1d8402580f10ea2) (w 0xb9420a875d0022 0x1f642b787e5076e 0x1b1c365886d0e06 0x17c3af80110ec2))))) (q (q (q (q (w 0x3c43a8804b009e 0x1d74118821f0342 0x1c420d0c27d01da 0x13c17242a18402) (w 0x150c1d087528637 0x7ec17e855d0e22 0x178c13e81a10636 0x8c407887510096)) (q (w 0x6860fb80ed0eba 0x16c40fd839d0fb9 0x151c20f82e50ea6 0x1d54269872909aa) (w 0x9ec06c802301a2 0x443b085e30306 0x12c0d08759009e 0x11141a382e28307))) (q (q (w 0x11944e886f50d0a 0x1d5c18d83030ec6 0x2408b811f0e72 0xa9c11a81050306) (w 0x443b085e50546 0x6843ac875f011a 0x13c02f84bd0eb6 0x153c07887510096)) (q (w 0x1d64076875d0a82 0xc9c3fd408d8342 0xe241c3805d06ce 0x1844436808f0122) (w 0xe742ac86d30d8e 0x1d643a986a90db2 0x1ce40c585410a86 0x53428881351456)))) (q (q (q (w 0x176c3a687110a56 0xbf418182e70bb2 0x178c55581fb10b2 0x16142c385810bca) (w 0xa8c11a82a70ec2 0x17c3af808d115a 0x1d44025804f0022 0x4600b854f01e2)) (q (w 0x9dc13c8021116d 0x3c43a88053053e 0x1d8200bc0110096 0x1d8c3af80450302) (w 0x160420a864e809f 0x13c411857b10aa 0x240df875b0972 0x1d8c15582790042))) (q (q (w 0x5f416087390d42 0x7440f982bd02ce 0x5c0788751054a 0x8602582770022) (w 0x16943b086d90389 0x150c4928753008a 0x70c39487550a1a 0x1c44780d7015a)) (q (w 0x59c0be87590042 0x1a8407682bd0eba 0x5a40f980c303a2 0x1d4413b8279054a) (w 0x5c008804b01e2 0x73c17e82688043 0xa640f980ed05ca 0x1d5420f8846808b)))))) (q (q (q (q (q (w 0x1d4c4a780d90e52 0x15042a180090eb2 0x11413d80c3037e 0x3b40e7821d0eba) (w 0x8fc11a88590e9a 0xa6417282fd0e22 0x3c43a880210022 0xe74337404f8096)) (q (w 0x134c3a986a905f6 0x22b411b87590a8e 0x1d7c0d185e50ec6 0x1d340fd875d008a) (w 0x8d442c821d033a 0xb9417e80ed039e 0x12f43ad80110532 0x841208761009e))) (q (q (w 0xb2407887510096 0x8d41208761009e 0xb940e780ed0096 0x3c43a880210532) (w 0x11fc0a4404f8022 0x12406e8a0902ba 0x1d4a02ec0f30006 0x150c3aa8759108e)) (q (w 0x240e180d90a82 0x3cc54280bf00ba 0x17042de841507de 0x1d34388819d009e) (w 0x73c42c82fd043a 0x3b417282e70eba 0xa6411a8241002e 0x11413d80c3047e)))) (q (q (q (w 0x3c43a880110042 0xd0c22c40118096 0x8606b8278802f 0x2952022c15b05c1) (w 0x173a027c5e90df2 0x1a2c37a84431262 0x130a02ec70b0fd2 0x1702046c88709ae)) (q (w 0x3b6278808f950e 0x54616081510e71 0x57a0c0c3010ea5 0x16fc32c87610b1e) (w 0x173c28d858107c2 0xca41cc84150ba2 0x1fa4500892b0dea 0x14f429c87530eb6))) (q (q (w 0x62c155801102a2 0x4c15f82bd02ce 0xb0c3b1846f0bda 0x125a0c1c2c10e72) (w 0xe7437a875311de 0x17b40088a010fd2 0x11bc00982ab02a2 0xb0439c82c30ec6)) (q (w 0x280a0a8c1830eba 0x13b404741838022 0x107c06287ea8317 0x8ac13641a18506) (w 0x746412856c838b 0x23c20fbc2c70549 0x1db2118c05300ae 0xe2a11bc78d02e6))))) (q (q (q (q (w 0xe2a134c2e50422 0x16f2134c26905aa 0xb7c3b5426d8b2e 0xb0c151427d81e2) (w 0xc6e16185d88593 0xc9e3b581ad0ee5 0x1fca194c5f11401 0x3c41c943318be2)) (q (w 0xdde086873886cf 0x14021c9c2d105cd 0x187a1d6c5110686 0x5cc3d7438d871a) (w 0xb6c22943dd8eee 0x179a16dc3c91246 0x255a1f0c0f10bd6 0x8f44dd43ef81e2))) (q (q (w 0x11361148270888f 0x2792196c3bd0659 0x82441a44698a26 0x15f225dc2e51076) (w 0x2ac20744c18482 0x147610782e889c3 0x147e2f583a10d89 0x1962222c64b0889)) (q (w 0xe8c4f8452b88ce 0x11ac23386608a63 0x15be21289428ad7 0x1a92295c46b0a55) (w 0x195a2d2c5830b1e 0x2a8425045a7874a 0x148e1b585228b87 0x178e121896b0afd)))) (q (q (q (w 0x129a2f2c6bb09fd 0x17941f045f988c2 0x29f430f46078a26 0x137626e84c28c1b) (w 0x28022c8c6e50b21 0x232c38c4613873e 0x17ac1d385f88c2b 0xe9c2378a008bf3)) (q (w 0x16d230cc5eb0026 0x165c2ed462988c6 0x193e15885fa8c97 0x195e07884631401) (w 0x19be140816b04d5 0x204a33cc4250941 0x19b233fc0f1035a 0x2cc12344b7896e))) (q (q (w 0x150425e84d28d13 0xec61d783b0897b 0x258a350c1ad0521 0x27c11946b98472) (w 0x27e07882950522 0x8ce513825f12e5 0x188c136833b148d 0x13d419d85be852b)) (q (w 0x26ea36aca170b46 0x1b0c29246db8472 0x1054483855c8d87 0xe743f48a0b0d8e) (w 0x1b961a388d88dbb 0x2b1a37cc179158d 0xe7c3c946ff8b46 0x1c0e25284a70836))))))) (q (q (q (q (q (q (w 0x22aa386c1330011 0x106c392476d8602 0x299a381c703094a 0x299a3b9c74915d6) (w 0x1dcc23787c515d2 0xcfc01b47038e06 0x1c5c1ce8720867f 0xe9c500477391c6)) (q (w 0x106c3de47778eba 0x1f7625384a5074e 0x10ea3f5c3f3066d 0x16fc2de83ed0676) (w 0x204e06287289013 0x2112402c8050ab9 0xc043ff482382e6 0x19ac151482582e6))) (q (q (w 0x15c28489be8cd7 0x20ce51482f88a13 0x20d61ce8a6f1369 0x211639384610e35) (w 0x1d7a423c3f70181 0x20bc36448558b2e 0x87c1f7482f82e6 0x2216311875e90fb)) (q (w 0x258a0bec17d158d 0x14091488b9456 0x28ac0fb41238006 0x1409441f782ce) (w 0x664563488f8006 0xce619c87b69123 0x16fa030c0610129 0x8ac1f748af866e)))) (q (q (q (w 0x430b8110916f 0x5cc3ac40018142 0x4461cd86788143 0xa9233cc17315dd) (w 0x144c3c848b9847a 0x1bcc3af48cb8f1e 0x215e42b828a8de7 0x18e246cc59b0b79)) (q (w 0x15d42de43b98772 0x1d4c36487588c73 0x238e0b98ae291bb 0x19ea474c5f30eb9) (w 0x17b43b1467b85aa 0xbac0e988ce91ef 0xba247cc06d126e 0x205a481cafd0dce))) (q (q (w 0xb4449048178d52 0x1d72491c1651213 0x18c40f482a18542 0x24ee131857a9263) (w 0x24f62f985ed0f7d 0x24fe3c181ad0f65 0x250606a89d50769 0x238634f81ad11c1)) (q (w 0x250e0b181650439 0x1c424a7c15b13f5 0x23cc3b146df8dbe 0xc7618e878292af) (w 0x28043ab84630e71 0x1e8430c871892cb 0x259230cc79b0e7e 0x29c24b2c8890ee6))))) (q (q (q (q (w 0x1c443aa87610836 0x9ea4b5c2a10eba 0x28ec49b497b81e6 0x262e10882e492ff) (w 0x1c444cfc3a70fe5 0x1ca40a787389343 0xb9410d815c829f 0xc043d549a785ce)) (q (w 0x1cb421487929377 0x26fe1ce87f28e5b 0x1d124e6c46f0e91 0x1f124e9c7bf08de) (w 0x2a343b049cd939a 0x277e0ac82ea93ab 0xe7439a49e9842a 0x27b625284a70e5a))) (q (q (w 0x1c444f8c1530e51 0x27f643b8ac693ef 0x1e563ca88cb0ba1 0x1e843cf83530b9d) (w 0x14760ac851c9197 0x1d6a4fdc15913f5 0x14ec3ae47698ed2 0x137e16b84de9407)) (q (w 0x165c32581d914b1 0x2a5c279843a9417 0x282a50bc26d0c46 0x164a50ec5971012) (w 0x59433d43e387c6 0x19ee17e89628b27 0x23341738135134d 0x28ac15281670f3a)))) (q (q (q (w 0x233616182690b26 0x15fc0bd83cf01b9 0x2d20bdc27704f2 0x269e13d8413004a) (w 0x134613b84d10afd 0x1f1a31cc4c90c71 0x134a265c5c10996 0x132c2dc8273080e)) (q (w 0xf24268863904b2 0x134654b89768997 0xb9c172821502b9 0x18e60b0816305b2) (w 0x18e228ec2d30a39 0x10f231cc21513be 0x90413c497785ee 0x5f60b1817c93bf))) (q (q (w 0x1e72511c3ab1115 0xcec508479d846a 0x8d404784f505ea 0x1c8c3f24a1192c6) (w 0x1c8639287f70e42 0x1292076c16301d9 0x1ed43a3846f15ee 0xb544c547238f86)) (q (w 0x1d1e3f488a085ab 0x1ed6168825f0bb5 0x224a450c9f31199 0x287413d85790996) (w 0x188c27684cd0992 0x10f2265c59704da 0x104c19784cf1372 0x29fc49048cd881e)))))) (q (q (q (q (q (w 0x188c44985789317 0xcbc21e49f38b2e 0x289a197c40f0826 0x135c3a3443d8b2e) (w 0x16fc26686fe943b 0x1412544cd8b82 0x2b1c0cc818912c6 0x1bfe2e085bf0b46)) (q (w 0x143449289a30e19 0x90415280530a9a 0x19ea386c2c300be 0x4d44f7467b842a) (w 0xbf4515815d1432 0xb9c2e0819d12c6 0x28aa4d1c2c305ca 0x2aac13c827b032a))) (q (q (w 0x1c444fd873893df 0x1fcc495839f08de 0x28a63a987630022 0x4451489bf0eb9) (w 0x27a451d4a298ea6 0x18e451d49e985ce 0x171c5664a2d85ce 0x135c40087010fd2)) (q (w 0x3945164a2f873a 0x5340a789f10e22 0x257a514c0e51452 0x13bc27489631582) (w 0x60c3ae44ef89e2 0x1d842e085bf09de 0x105420e87550852 0x60e3a981dd1452)))) (q (q (q (w 0x1d7a51ac15913d1 0xa844024a3d8792 0x60c2378739146a 0xe7426a87630022) (w 0x17042df84ef0eba 0x10743aa84290ec2 0x1d4c0ee8a29082a 0x27c451a87108307)) (q (w 0x3940c184ef829e 0x60a514c53d0307 0x293c3884a438a8e 0x1292523c75d0542) (w 0x87c23782b511c2 0x18e451a89630e72 0x440ee8513148e 0x1d743a8876301ca))) (q (q (w 0x60c24b8a431452 0x1c441d38804892f 0x170426a80110542 0x125c20a853d0eba) (w 0x2386072818309de 0x258c27a8ac110c5 0x14f42a388e10c72 0x10742e085bf0eaa)) (q (w 0x7742778497082a 0x16920c1c18301ca 0x207447785cb0566 0x1ad4366885108d2) (w 0x129434986990d2a 0x169c30344978a26 0x125c23584670662 0x159c2a0875b035a))))) (q (q (q (q (w 0x1d743b087630022 0xacc0af4497897e 0x1bd429589950b9a 0xa1c14283a508ce) (w 0x24a4198892b0fd2 0x1d842148763115a 0x14ac0fe815e850b 0xe94363828714ca)) (q (w 0x1fa43a3858f0b8e 0x135c40083311256 0xa143af84970eb2 0x1d8421487630022) (w 0x27044b142858eba 0x27c45168710892f 0x28a4142814d029e 0x60e3a880e50306))) (q (q (w 0xa160ee82a1102d 0x442c7c9bf0ea5 0x60c134875d09de 0x13322d2c54701ca) (w 0x132c2d284cd882a 0xa4a265c18301ca 0x28cc304875706ee 0x1f7c25485110d3e)) (q (w 0x285a2d2c751073a 0x150c25c89f31472 0xb5c10f85a50ea6 0x9ec13b84f50556) (w 0x1b6420a833b05ca 0x9b43118295087a 0x9a43ae84ef0b2e 0x24442fb45a58eb2)))) (q (q (q (w 0x6b44f285110aa6 0x1d4c2a1875b110e 0x252c1ce845b0d6e 0x10543f9892b0c3e) (w 0x132c3ac85a50dfe 0x77413484ef0eba 0x60c3a880e50022 0x10a400883308997)) (q (w 0x1d4c1ce84cb0ec2 0x154e29d875d0a8e 0x16960a68949029d 0x154e0c180e50aa6) (w 0x5ea2d3c39d05c5 0xddc10f8757024e 0xaac16b860d0cfe 0x1d6c10b81ad05ca))) (q (q (w 0xb5429c874b092e 0x5ee3a8801103ba 0x1ba41d183a507c5 0x1fa4198892b1002) (w 0x171400883e389ae 0x5ec3ae85670852 0x154c3ac80e50306 0x3942d284cb0ec2)) (q (w 0x1ed44b1417b8306 0x1592303c2d502ce 0x181c0b182171122 0x1d6c44389e50a22) (w 0x1d643a881dd0a72 0x7f415885f68c0f 0x137c0af8739034a 0x161c38882870cb2)))))))) (q (q (q (q (q (q (q (w 0x121c1d287470b0a 0x181c3ae84d71002 0x24ac1cb845b06d2 0x187c21481830662) (w 0x252c35b87e90d26 0x443a8817b0ebe 0x132c3b085530eb2 0x5ee0c180e50b4a)) (q (w 0xa8c13c80a910d5 0x9040998151054a 0x1604155824e8153 0x1b3442885cb11de) (w 0x11bc25286990d2a 0x4ce2898a350e72 0x4cc3b085a70661 0x14ec3ae8513148e))) (q (q (w 0x15043ad87630022 0x1e741e185a88267 0x116c3f6873912e2 0x16043b185cb1176) (w 0x1b344ce82e28307 0x1d7428981830df6 0x17042df84d509d2 0x107421487550ec2)) (q (w 0x15043ad8133082a 0x5ec054876303ba 0x534334814e8267 0x5ec07281330307) (w 0x1b9c1d3875c8267 0xa940ac82350e22 0x54408d82e705ca 0x12a43ab846f0e72)))) (q (q (q (w 0x1c2c414865d1256 0xa1e0768a22849f 0x674158c15105c9 0x17041438a1106d3) (w 0xa1e20a84290ec2 0x4cc1438183049d 0x39400881dd0152 0xc0a099c76302f6)) (q (w 0x1e740c1c7530dba 0x7ec00885410a8e 0x22843ae82c31556 0x3940bd81330152) (w 0x75c467424f83ba 0xe9c4c18a1b0e22 0x2aac49587f308b6 0x1d7416182e7029a))) (q (q (w 0x1c42143c0a91142 0x1d8426b8a710cf6 0x2aac0fd8011050e 0x1d7416182e7029a) (w 0x5ec09980a91142 0x93c3ac81dd01ca 0x2aec1db8862850f 0x15340ce85811442)) (q (w 0x268c2e085bf110e 0x107421487550ec2 0x93c3ac8287082a 0x2aac054875f1142) (w 0x5ec072801103ba 0x101c48a40e58266 0x75c10e41338046 0x93e16c82ec82f7))))) (q (q (q (q (w 0x302066c0cd124d 0xed420780fd07d6 0x674175428781aa 0x2b1a203c15712fe) (w 0x135c45f44cb92e6 0x94059822e89bf 0xed4208840f04f6 0xc540c4402581aa)) (q (w 0x269c209827b045f 0x65c4a044e981aa 0x354207827b078a 0x154e26b8804832f) (w 0xb622c2c15b11f1 0xbac48782150d72 0x85412745a785ce 0x16fa127c16302c2))) (q (q (w 0x258c21984e91582 0x1ecc427866689d3 0x160c32245a98f76 0x1eac3d887ad0f52) (w 0x1b4c1d388f28b97 0x8542fb875d0e22 0xaac51d81fb0dce 0x6b4036893705d6)) (q (w 0x39439485f782ae 0x1d442a0875b0ec6 0x14ec37b875c8c0f 0x181c39c846f056a) (w 0x1d8c00885410eb6 0x19cc36446078ea2 0xf841d387530d52 0x1d6c3aa875d0a86)))) (q (q (q (w 0x17dc1d48711042e 0x25fc2038a3505d6 0x17dc3ad43a982ae 0x161438844078a72) (w 0x1b1c203875d09be 0x441d487610fd2 0x1d443b180e50e52 0x13a21d4c6070eb2)) (q (w 0x258a203c433032e 0x19fc55a821f09e2 0x77420387551256 0x14e43ad87510022) (w 0x394394894f0dbe 0x87c1da8754880f 0x1d84495867f0836 0x253c3ad86df080e))) (q (q (w 0x39439480110a72 0x67424b44078ea2 0xbac2c081d30b7a 0x1bd413085cf05ce) (w 0xad423787e90d26 0x1c420e9c7510e72 0x1b1c13084df0b4e 0x74c3b087e90d26)) (q (w 0x11bc15a84070eba 0x440ee83a90e72 0x1d443b180e50e52 0x13d20e9c6070eb2) (w 0x53436f894f049e 0x16f420a8437094a 0x173c3b085810b7e 0x1ce423782b5009e)))))) (q (q (q (q (q (w 0x1fa434986f50752 0x1d8c30381d30ebe 0x39400887290ea2 0xb5c49b872883a7) (w 0x1ca2127c1d301ca 0x25ec17543a981ca 0x101e3118295087a 0x10cc45284731415)) (q (w 0x13b427584c9086a 0x9b43118597080e 0x8540158188880f 0x25940ad82eb01f2) (w 0x269c1e283c90182 0x77406a83b504f6 0x8bc20840c18022 0x62606a827b032e))) (q (q (w 0x101a117c15b0e49 0x13343f9440784d2 0x101c134875d073a 0xb8c0e980110752) (w 0x106c1438754887b 0xe740ad8331082a 0x1d740088753050a 0x187c318853b0a8e)) (q (w 0x15043ad843d0ec2 0xa1612783a90022 0x105420d81970ea9 0x125c3a9839f0662) (w 0x253c16a853d0e22 0x302143c4070ec2 0x105420d87550312 0x1d741f1876103ba)))) (q (q (q (w 0x159c2038761050e 0x74c2e2801103ba 0xa143ac83a9049e 0x1d5c52487528183) (w 0x1fcc22d8463073a 0x10d42198a0d1256 0x9a437f875d082a 0x1d5420a80248313)) (q (w 0x7741cf8a730662 0x1c4440787590022 0x1d843858675129e 0x1ce414280c10312) (w 0x440e983a9049e 0x137c3b0402583ba 0x1d743f481890d8e 0xa1406080250eb2))) (q (q (w 0x1ce446887110dbe 0x7740e9824f0752 0x274c49540258022 0x62628987048183) (w 0x1fcc39083a713a5 0x74e3f486e91256 0x16b40e9841b0c31 0x160c20d89ce83a7)) (q (w 0x1eb43a1871d0f2e 0x55c176424f8f62 0x85c44542858582 0x7740a8853b05ca) (w 0x11bc3bb80250756 0x444a986df0e72 0x9407287290ec6 0x85c51142878e22))))) (q (q (q (q (w 0x60a1d4caab0a76 0xb0c00885410a8e 0x1d74555894303f6 0x2a402282870752) (w 0x77401280e50e52 0x260c22d8a008153 0x1d741d386df02f6 0x3cc4f741838e22)) (q (w 0x101e16182e70b82 0x135c4b580d513dd 0x5840ce84070ec2 0x1d7405487590306) (w 0x2aac4a986df0752 0x943948045050e 0x960ee801101ca 0x11638783a70e89))) (q (q (w 0x1dea054cadb0f31 0x1efa072c72b083a 0x1120c1c727133e 0x60c49587f308de) (w 0x60e0cf8640808b 0xa5a143c0f10525 0x3c4148429381e2 0xa5e07888148523)) (q (w 0xe121d4c4950d91 0x122c31443858926 0x10f61348592886b 0x1a5a24bc0f10fd1) (w 0x58c0c544cd8156 0x13a62f585308317 0x22ea275c48f0add 0x17bc53245318bda)))) (q (q (q (w 0x122e24585f88adf 0x3b2088c5f10221 0x17bc26f40ed84d2 0xee078803a89bf) (w 0x208a222c0f10889 0x3c44ac459385be 0x17de2f98a708b4f 0x1f722fcc0f10c19)) (q (w 0x12544124607891a 0x12362468702892b 0x170a306c0f11085 0x4449845c38be2) (w 0x71607881c48c33 0x19ba275c5f109d5 0x123c088462985be 0x123e24986468223))) (q (q (w 0x20d2249c0f10d41 0x17ac36246398be6 0x125616f84948c83 0xe1a322c2df105d) (w 0x1442f04647873e 0x1ef42d487aa80a3 0x19761d387208b53 0x15641d385130e3d)) (q (w 0x118c38746678aba 0x293c38a466f8e36 0x135c2fb467b8f06 0x1de403b86468bef) (w 0x73c0e146478e2a 0x1a862a087588d2f 0x4820c0c1810eb1 0x15fc22984510486))))))) (q (q (q (q (q (q (w 0x24fc100871e8487 0x83c17546b9835a 0x1b261608a948d8b 0x1b760b1819d011d) (w 0x11a440e881b0d49 0xe8401d46a58a26 0x1bde104874c8077 0x232c1d4824f0f5d)) (q (w 0x1a5443688510f2a 0x1d043b984a70d26 0x3740ad808700a2 0x152c0fc8071003a) (w 0x8fc16082990536 0x5e4563827704f6 0xaac0b1814d0e9a 0x14601286f705ca))) (q (q (w 0x12bc0b48a7503a1 0x21e05b85830a26 0x14405bc5490e99 0x3c43a84051804a) (w 0x93e012898e83a3 0x8fc004405180a2 0x181c1d3802c8537 0x1f143de87b70e4a)) (q (w 0x440e9402d8f3e 0x7ec0a68741005a 0x1fb449546078416 0x1e0a37bc72f0022) (w 0x19ec3c087890a26 0x181c0ab86f68cf7 0x943a682e5029a 0x46c51582a48c0f)))) (q (q (q (w 0x1d7237bc0f10cf6 0x1fa43f986e90cba 0x534397815d0dee 0x1976105820703f6) (w 0x9d40dd811d1321 0x28ac434888d054a 0x19ec172820702ce 0x9d6172820b03f6)) (q (w 0x135c23783a712d9 0x1e5c39f87190a26 0xd4c3d0879b0f32 0xb9410582750836) (w 0x74a13ac74d126e 0x197449b827501e2 0x82c3038051029a 0x9d6012874d05ca))) (q (q (w 0x273452781570e6d 0x1edc392802d0a26 0x9d43cf87c50f7a 0x53417281fb0416) (w 0x1d342a480250e9a 0x17dc38a402d804a 0x9d607887830efe 0xb21a9c41b0ef5)) (q (w 0xb6012874d0a8a 0x1cec20d85131041 0x1e043bd87890f06 0x22b4391460781e2) (w 0x172c39780c11002 0x30630387e90dea 0x181c060815b03a5 0xaac5518a3b029a))))) (q (q (q (q (w 0xae411787368183 0x1bf43f488291042 0x27343a485d10dea 0x144c51d87c5029a) (w 0x1e7c3e287bd0f6e 0x15242a282ab0182 0xb402880250e9a 0x14601289c8805b)) (q (w 0x943a6402d805a 0x9443c874c8183 0xb601682eb005a 0x74e559886913e9) (w 0x8be120874d0c7a 0x64c15cc8590e99 0x64e012802d0e9a 0x25343fb81590e85))) (q (q (w 0x564392465d8fe6 0x121e4958487139a 0x1ce233dc19305c9 0x268237bc14d129a) (w 0x5341f186f702b2 0x19743d846f78e5e 0x1bdc243465d829a 0x159c397875d0cba)) (q (w 0x443f48693029a 0x181c3c34487805a 0x534022460781e2 0x1fa434982608def) (w 0x1bec20d87a08df7 0x1bde0ab815b0dee 0x1bdc3cd841b0089 0x1160ab815b029a)))) (q (q (q (w 0x1ef43db89cd11dd 0x1fa437a80450f8a 0xaac24381570c0e 0x8bc3a685450cf6) (w 0x15240a6802d004a 0xbaa016c0250e9a 0x1e4a016c02d0326 0x7ec17540458a96)) (q (w 0x8be16988488327 0x9da016c0510059 0x87c3e884879302 0x3ac2d846078d8e) (w 0x18443ec80910b66 0xe8437886d30d96 0x9ec11a8ac88123 0x242075c83b04f2))) (q (q (w 0x2343ac409189ae 0x9dc046c1690eba 0x1aac42c82350c23 0x1f40fc467b8e0e) (w 0x35c0bc80090376 0x574075816701b2 0xb0415e82eb1076 0xb43b0867b05ca)) (q (w 0x74a06bc0110182 0x151425c80d70482 0x20ec56440d78182 0x35413d82350182) (w 0x35e01680d7076a 0x144c43a86070add 0x1dfc2c184af09ae 0x1e243c287830f02)))))) (q (q (q (q (q (w 0x1cc432e40eb81e2 0x74c26b866683a7 0x16a43b187e90d8e 0x7ec10f894b0dae) (w 0x1aac06086110416 0x35c0fd80eb0e0e 0xb9c046887683a7 0x3ac38386ab03a6)) (q (w 0x35c06081fb10b2 0x3c428f8044811b 0x1ef43c387b70e4a 0x7ec105808d0f8a) (w 0x1dfa022c0d70182 0x1e143c18781010e 0x26a4262408781e2 0x92c0b482730166))) (q (q (w 0x1844046c25b158e 0x21c38386ab09ae 0x5a426e40eb8556 0x894510827707b6) (w 0x146428d84af043e 0x16a43c1804f0b9a 0x3ac3dd884f0f66 0x1bd436b86ab0b96)) (q (w 0x21c3f4894b0e0e 0x23424340878556 0x12bc07887070d56 0x1ee43d882dd0f12) (w 0x1fea046c7c30f7e 0x5a426184db09b2 0x16244e381a913fa 0x17342e884ff0b16)))) (q (q (q (w 0x12bc37a87fd0d76 0x1edc24b83e10a26 0x1f043de87af0f0e 0xb94155808d010e) (w 0x9ea043c02d01ae 0x30402280d503e2 0x23ba022c02d010e 0x2112043c2ab0e82)) (q (w 0x266c0438159074e 0x96415588ef09ae 0xb9415585cd0b02 0x144c2b781fb05d6) (w 0x1bd43b1875b005a 0x12e400887e90d8e 0x1dca016c759008a 0xb43ae40458a96))) (q (q (w 0x1be2016c24f0ec2 0x26540c6408782c6 0x35e2a480c0811b 0x80401d402d805a) (w 0x3ae1e484508077 0xb20c6c9cb05f1 0x26140ae402d80a2 0xc0c0f7888c83a7)) (q (w 0x3042a28aab0586 0x7cc13b41ef805a 0x14fc0f7824100be 0x7be01682c30182) (w 0x1ca438880910ea5 0xa843ae87610eb2 0x1fca048c5810d52 0x7bc0e84045808a))))) (q (q (q (q (w 0x1d7439789a083a3 0xb92125c14d03a2 0x92c168824f8416 0xb456e808702ce) (w 0x302125c1ef0182 0x18543cb4045808a 0x1d8420d879b0836 0x59c16882e503f6)) (q (w 0x534125815b008a 0x21c0e885e70d9a 0x7bc060802d15ba 0x1d842fb8710808b) (w 0x1ef420d879a83a3 0xc042c089ea8497 0x1d843ac87531002 0x4438586810972))) (q (q (w 0x1e7c1f1879684b7 0x159c0a685c504b6 0x1e1a12dc75d0022 0xe7446e42dd86a6) (w 0x68c0fc80710eaa 0x1d4c33a86090522 0xb74078870b0c3e 0x9dc172821f0556)) (q (w 0x2b740b3820902f2 0x12e436d825b0496 0xb402285450a96 0x59a022c0c103de) (w 0x304425825b957e 0x11601680450726 0xb76425839304b5 0x131c0fd820b04e9)))) (q (q (q (w 0x21c01680f10f0e 0x268213ac0c103de 0x9d456f8ae70416 0x3040a681ef010e) (w 0x26aa13ac75d005a 0x175c2bc877d08b6 0x1a4c2c0868504b2 0x1f7c25486eb0a22)) (q (w 0x1e043bc84d7073a 0x12e407887870efe 0x53413a854b0b1e 0x7bc02280c10a8a) (w 0xf241214303805a 0x116c3b981590f46 0x1e0c078892b0fe6 0x53413a854b0606))) (q (q (w 0x1142a284b903de 0xb406082dd0182 0x5a456b85708487 0x103c13d821f076e) (w 0x12bc26b80d5076a 0x1e143bf87810e56 0xbec0b4888084eb 0xc0e06a841104f6)) (q (w 0x1aac21484150e52 0x59a1a9c0f10e0e 0x103c56e86531212 0xd4c39880d5076a) (w 0x90c20a842904ea 0x3040228545010e 0x9d63b081ef005a 0x65e0ab819715bd))))))))) (q (q (q (q (q (q (q (q (w 0x26240bb43538e56 0x22f404f820509f6 0xaac31286350b66 0x175c2ee86590b02) (w 0x157428885150a2e 0x27b41ce881108b6 0x1b3418187330e5a 0x20a430487d90d56)) (q (w 0x187c38385e70cea 0x10941a980f10e16 0x77413384290842 0x159c0a684150a8a) (w 0x27e26b802d0a96 0x5de20a81970e61 0x123a04fc09f0ec1 0x43423189b51072))) (q (q (w 0x1b6c04f8176832f 0x151425c81ef04ea 0x90c01680c1008a 0x59c36d87ba813f) (w 0xbec0b481790ffe 0x3542088add04f6 0x1ecc3c1873501e2 0x35620a84b90f56)) (q (w 0x90c06a809f05b9 0x304022854503de 0xddc3ab402d805a 0x20b41c98902808b) (w 0x35c028802c813f 0x1461ce83a8805b 0x30615382cb03ed 0x30606081b703ed)))) (q (q (q (w 0x11541db845b12d1 0x11ec22940d588b2 0x3f445880f881af 0x5de1fb814882d3) (w 0x7be3a9892d0eb5 0x1d4a0fbc0af113d 0xee2102c75b091e 0x47c2f04243877e)) (q (w 0xd542284267800e 0x16c22942758692 0xb2e0b98aa880b7 0x16fa16ec8130ea9) (w 0x1dc01d43038da2 0xd260ea806e8077 0x1ef2123c63b048d 0x1d5a1a9c5e90bd6))) (q (q (w 0xd561db81ef83de 0x1404247828f11dd 0x1fa435d868b0dea 0x17ac07883e10e16) (w 0x172147c0130a26 0x17600980f110fa 0xe4e17982f50901 0xd5629d835512bd)) (q (w 0x4c0b9862d03d5 0x3c422d83548753 0x19c44f343558726 0x116c29d84b903de) (w 0x17b41aa43b581e2 0xa3a1aac7630a72 0x1d743ad828f868e 0xad4086805c8773))))) (q (q (q (q (w 0xa3e147875c80bb 0xee622d83b90ea5 0x1d721edc75706aa 0x5d444043e186aa) (w 0x4442108345060a 0x1d643a9874f145e 0x110c220810f0eba 0x116c016895f076e)) (q (w 0x20a44a586870726 0x150438386ab0e16 0x3c41aa835307b6 0xc141a241758026) (w 0x1d5c0ba8760868b 0xd542a083b882eb 0xee607881ee86a7 0xe0c262855103c9))) (q (q (w 0x5cc1d486310d56 0x187c3838705125e 0x1d643ae80250e9e 0x15143a687530026) (w 0x15cc1dc850f0346 0x1604078895f076e 0x181417543db8b7e 0xde41b783da87ef)) (q (w 0xd4c1c9839105f2 0x5d60ba835508b6 0x1d5c0ba85eb07c1 0x17b41da41758ec6) (w 0x1c0414787b286a7 0x1d4c1a9828f81e2 0x1d5c22d8175082a 0xd5628986e486a7)))) (q (q (q (w 0x116c4fd89f71255 0x1d4c147801301e2 0x17b4242841508b6 0x5d41a987570866) (w 0xd4e380875c851f 0x14e41a943918ea6 0x116c07884150ea6 0x96a0bac28f02ea)) (q (w 0x8be0ab806d045e 0x1d6a0bac1750ec5 0x1a1c3ab8377091e 0x1d4c00980f11296) (w 0x10d439e425b88b6 0x2ac2bf428f8f16 0x8121a9c40f00ca 0xddc078894b0d0e))) (q (q (w 0x33c07d43b58026 0xbcc52d43db8172 0x10d641f875287c3 0x25e42ae44879402) (w 0x1c0426b84211022 0x1d143a18111073a 0x1a2c2da828f0e92 0x1fa438586930d8e)) (q (w 0x121a088c01301e2 0x21cc016428f8026 0x1d6c0d68292890f 0xddc221868d0c12) (w 0x87c1db87570026 0x14ec25c857b0af2 0xa4e22d853f0e9a 0x96e149888904b5)))))) (q (q (q (q (q (w 0x15e40c6c18d0971 0xee2149c2f505e6 0xedc22d84c790e6 0x96c0ba89b10526) (w 0xa4e2f8879284b7 0x102c4af84cf06a5 0x131e1db84c6899f 0xf84146845b099e)) (q (w 0xd4a267c013090e 0x17c419c418d831a 0x131c0c64339851a 0x11fc2ce828d08b6) (w 0x63612d8175099e 0x63212dc2110ac9 0x4420c6c013090e 0x120c1b087571112))) (q (q (w 0x15044af83b707ce 0x171422d853907c2 0x4460ba818d09f2 0x1d843ae89670eb1) (w 0x4c07887070d56 0x102c1a982fb095a 0x150429c8889051a 0xd142624361831a)) (q (w 0x1c0426b81730842 0x1d743ac874f021e 0x1aac22084430ec2 0x1d4c38587070d16) (w 0x1d5c009888901e2 0xc842a08361076e 0x11fc23e853905f2 0x15143a6845b0222)))) (q (q (q (w 0x2222087c175031a 0x634087802d0a72 0x8444d6410f8026 0xddc1434111842e) (w 0x5d4311810e831b 0x846297825a821f 0xedc4db85d50af1 0x24ac0a683b90dbe)) (q (w 0x12e420a80f108b6 0x4c0ba810f0a76 0xc2408882e484b7 0x4341a384450556) (w 0xce414987490f6e 0x116c29f825b0be2 0x4c08783ed02ea 0x4461bb8204821b))) (q (q (w 0x116c08688890769 0x5344db89f6821b 0x1054078845b1256 0x43c439801305ae) (w 0x11fc3f08175021a 0x436087810d02ea 0x116c08680f10721 0x1282086c10f082a)) (q (w 0x22243858829086a 0x3c422d85390026 0x1d5c086810f082a 0x6344a88442821b) (w 0x1a1434f860906ee 0x128a0c6c0130d26 0x9a40a7818d086a 0xaac2198597082a))))) (q (q (q (q (w 0xfb418487570026 0x43422d81750b2e 0x43421789b1021e 0x2582086c175021e) (w 0x1d42087c9170482 0x5cc3894175821a 0x13844b7418d8e3a 0x96e0098a00840b)) (q (w 0x123c01f80750001 0x21b434283870882 0xd1c1cf84a70d26 0x63ad87110026) (w 0x191a03ac89304f1 0x944fd827d1056 0x1e243a683470bda 0x9f600987790f02))) (q (q (w 0x1d4c000c9f70001 0x254c095845b11ee 0x43429f827d13f6 0x27c4309427d890a) (w 0x944fd87710e36 0x254c29f87670bda 0x9f43c587a70efa 0x4c242810d08b6)) (q (w 0x90403a892484fb 0x116c0ac8000850f 0x1d4c49e82e70256 0x16fa000c9530582) (w 0x2d2149c95f0aee 0x43a8432181b6 0x1d5c13e8485021a 0x213ec5450003)))) (q (q (q (w 0xfb44af43398a72 0x1434559434587ce 0xaa615282a9058a 0x20a4173814d13d9) (w 0x254c009885d0e16 0xce41608ab708b6 0xb1613e848502ea 0xaa4286813b00bd)) (q (w 0xe4c2428345021e 0x43e12080010a82 0xaa61f383f30981 0x5d413e810f0589) (w 0x257c2b985be821f 0xb1615582e684fb 0x5342df85810b9e 0x252c500841510a2))) (q (q (w 0x1e0c1ce87650e02 0x1e243b585ed0a72 0x1514086845b0ef2 0x4360098001021e) (w 0x6e409a83f702cd 0xa4c2cd82a3054a 0xe42149c2c10b7e 0x14e4149841510ba)) (q (w 0x121422d8545021a 0x42a08393021e 0x3643ea850e821b 0x9f64ef827d14c6) (w 0x143402f813b1215 0xe4c242827d050e 0xaa4240836f06f2 0x40878541021a))))))) (q (q (q (q (q (q (w 0x8142bf400182ea 0x43641484a480bf 0x18f422388591555 0x9f60008175021f) (w 0xb0c490898b1481 0xa4e00987e8850f 0x12e42a6844704c9 0xa3a132c0010586)) (q (w 0x534173428f9112 0x99429d828f0553 0x5d4161845b04fa 0x1a44164427d8002) (w 0x15d418d428f8586 0xce628685050592 0xa3e1e68577051d 0x1aa40f3810d0c5d))) (q (q (w 0xb9c0fd8215029a 0xa3c4af84151556 0x143c0d181b902ce 0x120c184837906de) (w 0x111c4dc83e11112 0x151429c874d0672 0xb0c22d827d0a82 0x436009800102ea)) (q (w 0x36c19d86ed09a5 0x15d42bb88cd040a 0xb9c09a8a9d054a 0x14ec18882c3050e) (w 0x7ba13ec9b112a6 0x17c0f7c3b710e6 0x7bc190405f8972 0xcec10881c30006)))) (q (q (q (w 0x26c429f805f0f9a 0xb9c09a89d7153a 0x5d4086827d0586 0x153202fc45b0002) (w 0x4d44eb805f05fe 0x43413e82c305ce 0x15e202fc1750002 0x4d40ac84ab0122)) (q (w 0x1d3444482e7029a 0x15042a285390672 0xb0c086895300be 0x1d6a02fc00102ea) (w 0x4402f40918ac6 0xde4504862280bf 0x17c2cb81750636 0x14fc132405f8002))) (q (q (w 0x5d401688890a76 0x1c32086c01300be 0xb240de85390a82 0x40ba810d0482) (w 0x1d4311410d80be 0x5d42cb82410982 0x6000805f021a 0x12a202fc01307f5)) (q (w 0x4c25240758026 0x5d60098440821b 0x128a0dec013094d 0x4c25041ef8026) (w 0x99600983fe8423 0xff213ec0130801 0x4c1c3428f8026 0xc46009838885ff))))) (q (q (q (q (w 0x24a2190c0131255 0x4c3f143398026 0xd86009895c868b 0x187a1c3c0130fdd) (w 0x4c38343898026 0xe4e009894a8723 0x179a1dac0130e15 0x4c34743b98026)) (q (w 0xfee00989ae87e7 0x2721fec0130b4d 0x4c4de409d8026 0x10060098a0487ff) (w 0x125a217c01313fd 0x4c52744418026 0x111600987f28887 0x1ffa223c0131335))) (q (q (w 0x4c510447d8026 0x121600988fe8903 0x982243c0131001 0x4c38242618026) (w 0x13e009804e891f 0x147a1f7c01307dd 0x4c19844978026 0xca600983288663)) (q (w 0x1902250c0130cfd 0x4c2e144a38026 0x129e0098656894b 0x164a1c6c0130719) (w 0x4c32244a98026 0x130600985f88957 0xf8a263c013116d 0x4c01243e38026)))) (q (q (q (w 0x133e0098a1c804b 0x1fd20c4c0130311 0x4c3a344dd8026 0x13ee009894c89c3) (w 0x742016c0130059 0x4c4df41d18026 0x143e00985528a1b 0x992009c01301a9)) (q (w 0xb743a740d58d02 0x59c15e84cc85bb 0x9e413b820301ba 0x3b61d580ed1456) (w 0x156a101cac50b7d 0x1a4c36381bd06d6 0x20a4108436b8746 0x13362f8841b076a))) (q (q (w 0x14560a187cd0205 0x128a030c07f00c1 0x3dc05f45198022 0x5240a383f104ba) (w 0x1c15382a50092 0xcf401c4049822e 0x147e0d683fc8073 0xe7403a886f0621)) (q (w 0x154e214810c8a5f 0x158e08e80ad06bd 0x15ce4f98a390c45 0x99a1c5c38b0ec1) (w 0x9c202bc1c300ae 0x2b542dd42678456 0x15e02b81c08af7 0x1722c4c6cd0771)))))) (q (q (q (q (q (w 0x1a0413e405d88ca 0xd661ac839288cb 0xee225dc2bd0975 0x65c3ad458b8c16) (w 0x1d4c3a8875d0eae 0x1aec1dc41978e72 0x164e23089b48b1f 0x6f22cdc0b30491)) (q (w 0xe7403a45a7874e 0x169c40f855a8b6b 0x24e42ec45bb874e 0x19d41da42c7858e) (w 0xd1e1a3858a8b87 0xf9c22580b107a1 0x1d2c49d866a8897 0x162e11e81650a72))) (q (q (w 0x7a40f586b90639 0x172e2e1865e863b 0x17362f6846f04b5 0x35618080d50769) (w 0x114a247c583091d 0x292228c4510242 0x4402740a583da 0x140e2c7850283db)) (q (w 0x79a2c7c22b07f9 0x13d22eac6310542 0xf641e045d78676 0xd7a13ec26504fa) (w 0x476003811d0d3a 0x3e407e833d11e9 0xd161ce8344867b 0x116204dc15b0135)))) (q (q (q (w 0x25a1e0c455116a 0x74a0c1c1831586 0x6c55f82c101e6 0x666047819904f6) (w 0x1d320e9c3690b81 0x275c49e8369804a 0x73c17e8085009a 0x59c520883b0756)) (q (w 0x6c11a81d307b3 0x6c11a83d883a7 0x21402689d687b3 0x21655582fd0fa6) (w 0xf6404286dd0561 0x662042c2410036 0x21410482bb1556 0x8fc12081d307b2))) (q (q (w 0xcec4574085846a 0x90404784f505ea 0xe742514199846a 0x1d34474802483a7) (w 0x1d744ce876287b3 0x7e227ac75b0ea6 0xf622f0c8590fb6 0x34406c824101da)) (q (w 0x9cc14d801d0bc2 0x16242ae40d1846a 0x13c41d5816681b3 0x9a41208235011e) (w 0x282450680dc81db 0x32e08b80ca81bb 0x5de3f58177066d 0xf5214dc4d513f1))))) (q (q (q (q (w 0x17843a6433787d2 0xeae1398235010a 0x1221eaca250a99 0xf5406e804988fe) (w 0xc4f081170182 0x15340df810887ab 0xde418485b9097a 0xc2617b847706de)) (q (w 0x16e429484bd0a99 0x4cc18485db0bba 0x1702184c00301ba 0x108c29a435786ae) (w 0x7741ea830906ae 0x9cc06880ed0756 0x20ca1abc241047e 0x17741ab8a190a52))) (q (q (w 0xc242df85a10b82 0xeac0ee823507aa 0x8fc13980d101da 0xd342e043578482) (w 0x108e31c875c86df 0x59c0ed81fb0ea6 0xaa4153804706de 0x174c22d85c109aa)) (q (w 0xd5c13983090b7e 0x3b41d581dd07aa 0x904068823f046a 0xa7c1a680c083b7) (w 0xf5418485c103b6 0x344139823f0482 0x76e07683ab03ba 0x442df84150641)))) (q (q (q (w 0xaa422d87eb127a 0x2fa184c1db01da 0x51c2df80f707e2 0x8d411f81770292) (w 0x774276854c817f 0x8d404780ed0756 0x108a07bc24103b6 0x47c3a087531502)) (q (w 0x23c0db84d5054e 0x45c03380be828f 0xc2407b8167028e 0x3b406882350482) (w 0x1d72033c1db0552 0x8643a984150fbe 0x584279853705ee 0x42428885410332))) (q (q (w 0x19c0df82a700aa 0x9040ed808f09aa 0xaa407680d1046a 0x29a419b85be80cf) (w 0x19e0a88066817f 0xb940ce85470331 0x3b4120808f02a2 0x1702047c23500ce)) (q (w 0x177407983e11576 0x32c0bd811f02ba 0xb9c55580c11146 0x1240ae40c18586) (w 0x6742e0840701ba 0x2aac00180c102c2 0x2aac17e82c305ce 0x8fc04285e1011e)))))))) (q (q (q (q (q (q (q (w 0x3b40688273046a 0x12ec564404980ce 0x65414a8ac680cf 0x23e13488f6810b) (w 0x992060c3a10621 0xda2065c41d018a 0x248a068c8e915a6 0x287c13b40dd8b46)) (q (w 0x3b611c8a3111b2 0x34207bc87705cd 0x9ea068c7530a7a 0x226a024c2770092) (w 0x106c086410982ca 0x51e16689d8821b 0x162a0a4c5970af1 0x17b426e41778a7e))) (q (q (w 0x6de16f880a8333 0x16d20dfc5f30b4d 0x21fc13a41db8be6 0x8d62f9836a8433) (w 0xba11cc0070ac5 0x17ac0c4423f8022 0x9062f684fa8313 0x133a139c5ef0a1d)) (q (w 0xb7c1d442758bde 0xbde2f9852e85bf 0x143217ec5e9091d 0x2a447243098be6) (w 0x682054c78f0f52 0x15f20d0c17309ae 0xb0c15288eb0896 0x1ce15980728623)))) (q (q (q (w 0xb63b085f10059 0x22021a6c2d114f5 0x1d843ae87590302 0x21401643578eaa) (w 0x9b40be408582c6 0x2140bec02d09da 0xcec2b9843a810b 0x9b454b827b01e6)) (q (w 0x21c0bc84b90c46 0x2b742a2816702fa 0x152436a40f3805a 0xb920b1c02d02c6) (w 0x59a0beca411506 0xf620b1cadd02c6 0xbac5738aab01e6 0x3cc042816281e7))) (q (q (w 0xf62042c8e906d2 0xb4079804903e2 0x15141ec4085810a 0x80c2eb85bc81e7) (w 0x214265808704be 0x12413b83d90a92 0x20f41724087805a 0x12400e80f310b2)) (q (w 0xf642a4808701da 0x9ec0558009005a 0x144c200401d84ee 0x5fc2f18008810f) (w 0xf642a484b9003a 0x1c54072844281db 0x39628984a301e2 0x1d8a054c0a90f31))))) (q (q (q (q (w 0xdf43b980a901ca 0x29401080cd0eba 0x5340fd820b0012 0x9e417382e50186) (w 0x3b44b9823304c6 0x289c068808511d2 0x740bf802d0a92 0x1fb412d401d87b2)) (q (w 0xf642a2801c8043 0x29626a81e0803b 0x2a60168447088a 0x8604288e90041) (w 0x116c39c86630eb5 0x8412d85cd0152 0x23a4078875d0ec6 0xdf43b9801d010a))) (q (q (w 0x19a010c75101a2 0x8402483d91076 0x82c0be4021805a 0xb402483d902f2) (w 0x3ac43d40498042 0xcd43e6836d0876 0x60c2e08039012e 0x59c2cc81f300c6)) (q (w 0x289c0bc82630996 0x1f40248003010a 0x56c0ac82e5003a 0x84016820b05d6) (w 0x7e40da82d88073 0xbac0ac803910ee 0x214105807d05ca 0xda40248021003a)))) (q (q (q (w 0x7c44a3402191d2 0x21641b440398006 0x534175803901ee 0x7600e88e90042) (w 0x7600e854907b1 0xb400e82690ec5 0x842f680248043 0x17a00ec01d1392)) (q (w 0x154c3b040218302 0x1ed40b3402590e6 0x1d5c4ea8762805b 0x11c0a540398e52) (w 0xda024c129024a 0x17e07f80fd02b6 0x15fa031c283070d 0x96a033c3cd048a))) (q (q (w 0x1d82025c7ed0096 0xb9203ec7591106 0x1302042c5dd11da 0xa0c24240a986ee) (w 0x1d84394875d0e22 0x1ef2066c7590e9e 0x26d2072c7930612 0x1f841ed40ed8d7a)) (q (w 0xe6008803881e3 0x512079c2830689 0x180c22c40498092 0x1b436f40f788aa) (w 0x1e42092c9f701fb 0xd7402d41299376 0x16e07583c912b6 0x58e3e48363085d)))))) (q (q (q (q (q (w 0x105420d88d30ea9 0xb7420f80d482f3 0x2afc432417d8eaa 0x5f20bfc14d0416) (w 0x1c5a0bec7290022 0x60e389871d0956 0x6d603b82010955 0x200a0f0c9050ebd)) (q (w 0x6b426041f18a26 0x80e444806283f3 0x2402119c8f10001 0x1e416f4263800a) (w 0x31c22641ab8356 0x9b620d8444818f 0x7a13bc1ad036d 0xaf445c401f8792))) (q (q (w 0x9ee15e8a9a84f3 0xcfa16cc2951555 0x54c2224335833e 0x22b403e4153873e) (w 0xcee1b885dc80fb 0xc3e18780330681 0x1d7219fc4d112b5 0x15f21a2c763088e)) (q (w 0x16da1aec8db11f6 0x46c4be40298052 0xda623d88c286c7 0x17321b5c28304dd) (w 0x17242b6436d873a 0x89c1dd857086df 0x1afc36085f50caa 0x63c2a885250d86)))) (q (q (q (w 0xc94020800f039a 0x18c457181eb071a 0x1b5c1dc87fd0712 0x12bc28183650726) (w 0x89e0088486839b 0xd963af83c90c19 0xe12027c2b5009d 0x7416e43718b86)) (q (w 0x117422f885a86ef 0xe1e336875e870b 0xd62093c1270ebd 0xea6115858f130e) (w 0x126c2108a910949 0x160c19c85b3093e 0xa4c37a86e90d26 0x1a4c2dd43398bda))) (q (q (w 0x4d40ae43ab8d8e 0x112c2bb88ea826b 0x83416183728777 0x1d84008833086e7) (w 0x534008825a8663 0x162404243c988b6 0xf24198824b0022 0x53410587731112)) (q (w 0x83416185a3123a 0x152c104816706e6 0x422042c2c305ca 0x7408780850366) (w 0x43e0e782e4810b 0x73e161801d0212 0x1d3a087c2c3021d 0x80e39487610406))))) (q (q (q (q (w 0xb0c4c1817b05c9 0x110c3ae416182c2 0x22243fc825a82f7 0x75c4c1890508b6) (w 0x5340ad8aab05aa 0xb0c00e885d14c2 0x5820e7c1cf010a 0x2aac16a820f026a)) (q (w 0x43c4868a61010a 0x12dc16c410f839e 0xb0c00e85971242 0xc8209ac269021e) (w 0x9a42e0841511d2 0x674042885d08b6 0x53408781671556 0x168c161801d05ce))) (q (q (w 0x141c33541619012 0x7444a8983010a 0x58450d82c3026a 0x141c0e141cf821e) (w 0x22540e78081000e 0x58447589831436 0x214161801d026a 0x6843ac4161821e)) (q (w 0x1d3c3ae87611112 0x1d543a6885d0e52 0x68600e8161010a 0x73e2cf823d0621) (w 0x75e3a9853d0341 0x18fc13782830715 0x5cc18082650d06 0x1d3408781d70eb2)))) (q (q (q (w 0x58439781a10022 0x1ca41bb80850eaa 0x14ec0d0c01d0e9e 0x1604397820283af) (w 0x58408782c31242 0x150400e801103ae 0x14ec10e41618342 0x2aac00e8195030e)) (q (w 0xb0c08782e702b6 0x5ea0c3c161010a 0x167417c8341082a 0xecc35485790306) (w 0x150c28285290ee6 0x5ee288874d0a82 0x28dc07f812301c5 0x248429a88470872))) (q (q (w 0x74207fc75502f6 0x48e3ac875d156a 0x3fc2ec857509a6 0x5340fd89530eaa) (w 0x8740cd819d030e 0x4d415183bb154a 0x2144a1801d112a 0x43c173815b1556)) (q (w 0x48a07fc1610586 0xb9c0a68aab03f6 0x2ad417b41238586 0x151c354875d0ea6) (w 0x4d407f82fb0246 0x743a68755112a 0x8740ce8943029a 0x21416182e702b6))))))) (q (q (w 0x3fe08781611556 0x116c34f8ab503dd 0x260c3b986a9047e 0x14c34b85070a86) (w 0x8740ce80ff0346 0x7ec042874d0eaa 0xb9c0ad814d1556 0x14e0b082c3021e)) (q (w 0x59c335829f058d 0xb0c10b85390ac2 0x2140878aab00a6 0x6dc37786a880a7) (w 0x17cc1d5862703ce 0x743a787110eba 0x275c0d181fb0e9a 0x1ff))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(8,63),(9,542278793643060783018334748694),(11,120410617364555),(14,183),(15,1094495120403849351),(16,12618608887587232473170),(18,1585403414450536473),(20,673463562802440916150704545799),(22,1139531664017686696),(23,15975159617400802197518),(28,1135043460170186784),(29,37783101309046414865981457),(33,1058466323049701515),(34,119857236893723),(36,544759510679549847462585991314),(37,9298140897932529500192),(39,37783396492987538264776733),(40,12322934004626561294350),(41,139102583742619),(43,73148646149317538956542123),(45,8966176086696251818199),(46,8965694149300729634845),(47,65289373713508319360090246),(48,62871780292669494613074056),(49,38690090862199910749888537),(50,8966135548799832473746),(51,1094498968694907027),(54,12147990681),(57,114852675792886373519155245),(58,1585337443484827680),(62,931007081019862647212843343928),(64,1103514961828012178),(66,139102583742639),(67,37783101309046964621672477),(68,113261375783055),(69,117659959230615),(70,4237642504136466491769222900821201007961079848),(71,16712081537),(72,128657490829387),(77,7674638252319962136712),(78,846853145309220565352855535686),(79,16980517024),(80,126447528566823),(81,13577871061738244931632),(82,16710967385),(84,5755960661781489606698),(90,8486470663288824971398),(91,1892398),(95,1121529362753675410),(96,12322933991431280402446),(99,93694961032858202682998803),(101,1540278906014588953),(102,9150666050926558773392),(104,1499214),(106,38689426653311919024750614),(107,1139531116342124698),(108,4722875446807511941168),(110,1139547611030438069),(111,1657386792527913033),(112,1585335794150318160),(114,74962256181069889258635296),(117,1094495670428688586),(118,1634868793317122080),(120,64987289796530653948436616),(121,36574175471417386913234969),(123,8929210537655118545042),(126,99516071149601),(127,5132043897466542597887620475764768),(132,9335142475223409205418),(134,12987084355170455969824),(135,139102583742637),(136,104580717400719211002290235),(138,1094495670428213395),(142,8634062628076712738963),(144,914332989407846546),(146,12147884065),(147,1017933926738837618),(148,8855473096552094556231),(153,119310837670039),(156,1094498968963571893),(158,9298276030114096889970),(163,1139531114798792861),(164,1139547611231699154),(167,10470228001),(168,1548475),(169,4722762843071724068881),(175,222104838832168),(176,139102583742616),(177,6774587279018832520536411041497158),(180,50780788071051228687237254),(182,73450582456316567458594962),(183,13208413748962376736809),(186,1558296054712647754),(187,133606837543093),(188,1094495115034959961),(190,64684246648843011349078095),(191,102816082436129),(192,126457662332999),(196,4612208498113751253054),(197,1135044011537260713),(198,8486322008206566809616),(201,1310769),(203,72544183235002227500482592),(204,1585335794216992797),(213,38689426612764127604891659),(215,32340684347767820887670790),(216,13355924648406880313355),(218,279805581928444819058503049233),(219,11142297321521979711530),(222,1585337443753263136),(223,1585329197415661585),(226,11437499272096421175318),(227,134154915086441),(230,174245177230202167180350143428537725829158),(231,1139544310750339253),(233,4612194984014454964272),(236,139104597278893),(237,1585329197147611168),(240,1139547610761625714),(246,563016481593065532),(248,13577366650333239771216),(251,133605830647955),(252,4722848401019082498074),(258,7969961829223347151000),(264,1585337443753328720),(265,132503232192657),(268,1053963273782313099),(272,11585118260682304167978),(275,544999334170386520),(279,11745337497),(280,1094495120404078731),(281,8966113033551817031834),(282,1855545174051389472),(283,8486430115490425069607),(284,8634062628076712550547),(288,562998336093945885),(289,34759827421229969580310534),(291,837769598262837394),(295,12617900177),(297,309519165923766793322409361440),(300,1099011914909573335),(301,576511335207518240),(304,1585355589789130865),(305,8966153565948462940307),(307,93695994050526330417889302),(308,16980582641),(310,4722911466258682069024),(313,4464621029225822404656),(314,4464621029226359275576),(315,91277847448039477437923375),(316,133603213615258),(317,133603213615274),(318,846853145309220564801958363154),(322,102816149643417),(323,1139544862251368635),(324,1433706),(327,1540279456911474710),(328,1414163272303001642),(329,27717009470),(330,9335174031211019157681),(331,11142315338119512449038),(333,117657945579609),(336,131951059410991),(340,1540129),(344,1532080),(348,12081045550),(349,12617900201),(354,1310781),(355,1139540460647653546),(356,139100771729578),(357,113806366138407),(362,16980517037),(365,1094495120403939478),(366,117659959230487),(367,4722830383870988599310),(368,12550668433),(369,1892430),(376,220457719136328),(382,4612231017211466842174),(383,1504246261309063182),(385,623997044361407791259945992392),(388,508955141706596384),(391,70125667467950870095929479),(393,1040450275608510671),(395,1040449725516660871),(397,139104597409979),(398,6125881982250684735367682497757198),(400,576511335744389152),(403,8633913996085943459883),(404,544986137815924768),(406,111829918476942290041921591),(407,9150553451042148909206),(410,128102769434758),(411,1103514964244193426),(412,309521584070648489057024639009),(413,1139531665762771132),(414,8154379702874804502676),(415,76171477315281166639186055),(418,9298239935891034996798),(419,38689611206323248063561770),(420,918831641232777354),(422,139104530170037),(423,20771479608894411059501318760839897102),(425,73450582442805770187129014),(426,896306371543924372040243961903),(427,108208011521560239842902054),(428,4722888963653842223154),(430,614091709883496945490031198354),(431,8634062630277010899082),(432,4169450606598894059600),(433,120409074057373),(434,777500097263769103972054827067),(435,11437499272096421175334),(436,1139531115805499549),(437,93696215411453014768295958),(438,4612194968620151078941),(439,111830250518345513156714546),(440,38689574240771459292643390),(450,213311497658440),(451,9335174026812032729202),(452,28992077886),(453,139104395559032),(454,4722645732437975711782),(456,28186771518),(457,27918336062),(468,4462672369230480880070081273847850),(469,1020139063828902778257482711057),(470,1630433370859986986),(472,132505379938449),(473,131955422773392),(474,28723642430),(476,28455206974),(480,9298145413631751454874),(494,9150620988537844391975),(496,121510666248348),(497,2596455474971368998528150107832352),(503,576493741612089370),(505,827043686533867342118183862342),(506,128650578813027),(507,136903694557344),(509,827042477460455760500823244872),(510,576493191252230170),(511,1504253408134668358),(518,7933045819780329840787),(535,6774587278111916776881606179225670),(538,16107814993),(542,139104463233197),(544,27717009467),(546,576509136184262688),(547,4612194984016132833342),(551,118207567044679),(552,8117553796211801292946),(555,134154512908402),(562,1932092074401251350),(564,109412398870107956040917039),(568,37480131907821365445066780),(569,139103053766856),(570,121510733349021),(574,38689869460746876463071270),(576,4722888963654916128830),(581,12987070839973459787793),(582,7140032177226189398194074075979808),(584,12618090910408166268950),(585,11585037196439035723823),(586,316947410622438421332469669935),(587,37783101309046415067316241),(592,4722848401019082522671),(593,4612194984014522073136),(595,4722776354420160725021),(596,4722830383871055749134),(606,1089998668676251814),(611,4722884429816101527578),(614,544986138285834302),(623,13577348635934461386769),(624,4722911475605067776056),(626,36271648864101102147436584),(628,1657393389933232205),(629,1585333594590093344),(631,1245217),(634,13577938677313427849320),(635,1117024664621359281),(641,4722848421910810181674),(644,130305953980587),(650,517507299247044817684809220232),(652,563012083009585200),(654,11611119761),(655,4722848400468722704410),(657,37480722275694266527842348),(659,1139544862318485692),(661,222659493994568),(664,1711436585663037469),(687,10805714972),(693,224308761436232),(695,13577348635934797389872),(701,75264635318065312367788238),(706,10537345169),(712,15053083660431359901748),(713,12987070839973460172832),(717,1089987120515678387),(722,16979787809),(724,7505115550093248009750285254524978),(741,316944992623171196288982704190),(742,562993938047434781),(746,130875075058991423102992398),(751,76473708738656327737770163),(754,1914089222441812010),(762,213856219643910),(765,213308745809960),(766,222652312666118),(767,224851335921670),(768,224853617901608),(772,3547451),(775,3514641),(780,15975961310911032246286),(781,218256548134952),(782,216059672625224),(784,3187015),(788,11437526291494759424041),(789,1049465171377447046),(792,3547439),(793,819740354534367366),(795,37783396502006285545832488),(798,1859759),(799,3547447),(804,124258908258418),(805,1139547611231649980),(806,1693419988129865753),(807,14314948153214964662301),(808,3219787),(812,222656742391880),(813,1035947225669755014),(816,224306009833544),(820,12550668445),(821,8633923006042299809964),(823,981870490338172944),(824,133605831188693),(825,3481935),(826,3514703),(827,3187027),(828,108202698242195238399959087),(830,3449175),(832,3514711),(836,950361788171845811),(837,3514715),(843,1053939631262097546),(845,3023201),(848,1925222),(850,4237642543515028428393852329292736487647207468),(851,79170139185167),(852,113259361722383),(853,3449191),(854,17833685210871661313736710),(857,198465338834984),(858,3383659),(859,3416427),(861,3481963),(866,11611144337),(868,120409073991837),(870,3481969),(871,2941239),(876,134148002750567),(879,10470162465),(881,12148015261),(883,16174710961),(889,124259109585010),(900,9335151511563212128460),(923,136349643120727),(948,131957099831405),(950,108202661326189092844003375),(951,1117010367546597430),(953,131955220938833),(995,1094495120471548102),(997,12322934004626561294410),(998,14832836817),(999,968358042658816138),(1003,16644243545),(1008,119311441690777),(1010,13872496542763753201752),(1011,83022926962826),(1014,16913219677),(1016,896308694488260742),(1019,1080990364070625361),(1020,16107307089),(1021,3099395317540793450536),(1022,3481959),(1027,116562259992721),(1030,1504264403250921486),(1031,1974350),(1032,1657386792527921231),(1033,83568722632727),(1036,1094477525801844870),(1037,14020088512500382261301),(1043,12684861564),(1044,3514721),(1046,16174620832),(1048,3449143),(1051,120407060603014),(1056,3481903),(1062,1139531116342493384),(1063,9298249016208954138736),(1064,3416445),(1065,136905573982361),(1066,139104933027954),(1067,4427475311459307946008),(1070,12215238719),(1071,12550815917),(1072,139100771729562),(1075,1139547611231699122),(1078,3383631),(1080,1139547611231748312),(1081,2031745),(1088,13208413754460270542886),(1090,139104932790386),(1095,119859250946183),(1098,8929070911221921120426),(1099,3449203),(1100,8080646800016091431062),(1102,113809252556943),(1107,1135043461982617789),(1108,1918659564040838266886),(1109,13208332681418425950255),(1110,138555109056627),(1113,13651153631026661179442),(1120,134155586650226),(1121,990912328102273181),(1122,37783101309053563033845792),(1123,7969790669896042094742),(1124,139102985822269),(1128,16979796113),(1129,1094495120471548039),(1130,65289410570967669760229511),(1131,139100838338653),(1133,851282596369686674),(1135,139102986403949),(1137,108203104088588605979025455),(1139,186372858675272),(1140,1966209),(1141,139104597278907),(1143,14020088508102268911676),(1144,1094495120404332698),(1145,13577366650333239574576),(1150,134704738697353),(1155,16711876713),(1159,1417376),(1161,1925198),(1164,1094495120471548054),(1165,195164521971718),(1166,12550840480),(1167,118211594494102),(1168,9335151511563211866284),(1169,1139544862251368629),(1177,13356005721448725102666),(1178,38688873246482259215908886),(1179,12617752729),(1186,11342708881),(1191,16174489745),(1193,12550643865),(1194,16979828889),(1195,13577938607485915627568),(1197,118761685926023),(1199,8486475169637500305608),(1207,7969961829223346929810),(1210,1058466873409683661),(1211,1117012018358452376),(1215,11275575449),(1217,139104060407995),(1222,1892458),(1223,1925166),(1225,103915392925853),(1226,37783101318056363772248104),(1227,1080959579356135568),(1228,309517956997911143298609086504),(1234,9187460452737296728210),(1241,114852675792886373922201692),(1242,1585329197416046624),(1244,1139544311555875029),(1249,61147003124512628533347499552801423432),(1250,1139547610761887858),(1251,1630361895557636173),(1252,1974318),(1254,1135043456009175133),(1256,114852565094406983399596124),(1259,139100771664026),(1261,1089975025887764626),(1262,8929066404872709161106),(1265,118207768879242),(1266,13355929156955920621615),(1268,10738704529),(1275,10201727009),(1277,16174522513),(1281,1892464),(1283,16712106073),(1284,136903762043084),(1287,136905372664009),(1289,139104060407965),(1290,139102986149997),(1292,1139539913106481325),(1298,136904701575337),(1304,136905506881717),(1305,9335174031210750632136),(1308,9335174031209609765079),(1309,12684951709),(1310,120410953375858),(1311,1121529911972421813),(1314,819738705199775883),(1320,13651153627726985224245),(1323,963870386621178001),(1326,63140926257734053179022696360545189960),(1327,121510599155912),(1339,139104932790453),(1340,1139531114798727325),(1344,1540145),(1348,12081045649),(1351,114852675792881974466011165),(1353,102816485294234),(1356,981904030141407378),(1359,1121529913046163637),(1362,103366643761299),(1364,1695790),(1365,16980074672),(1366,11342708873),(1367,1139547610761617589),(1375,11745435808),(1388,11342651537),(1393,13208386729564038815782),(1401,9298194954321929101383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573021 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8407183ed00bd 0x1a5c02b80030906 0x97418d85270a5a 0xb40e7825f0476) (w 0x218407f82170dce 0x5340ad805313ae 0x21744a98aab05ce 0xb0c042810f02c2)) (q (w 0xb0c335402d803a 0x15e21e866a80a7 0x192202fc1110ead 0x2161db84ad0ad2) (w 0x23a207fc59f1245 0x29da047c873011e 0xe840da410f9412 0x48e131875e8223))) (q (q (w 0x36209ac08f0769 0x2a2435440d9811e 0x63403b823682c3 0x8ac16283ee80ef) (w 0x7448e87510e9e 0x10d4051417b811e 0x1d7416885a30bb2 0xe7406c40a3811e)) (q (w 0x6941b3815f0322 0x1d8c15a829103c6 0x5ec08385fd0146 0x1e403d875d0e72) (w 0x20c430486e30ea6 0x8ac1c883890d8e 0x93448e87510882 0x743a781dd10ba)))) (q (q (q (w 0x28c3b14079811e 0x217422086c706da 0x1d740a681dd003a 0x23c0ac87390ea6) (w 0xb4294810e8147 0x1d8a06ec0dd155e 0x28c3a880dd06da 0x21743a9875d0e72)) (q (w 0x5640a681dd003a 0x1d7c0fd821b00f2 0x235c19040798d52 0x18e047842900c6) (w 0x922051c8190ebd 0x23c03a410f8ace 0x5ee2ce875e80eb 0x1d7a0c1c08f0b61))) (q (q (w 0xf1c3af4187878a 0x6862b383d28323 0x1d7a0d2c56707ad 0x15dc3af41b5879e) (w 0x746047855a839f 0x17420ebc08f0aad 0x23c2ac41e3811e 0x6f604781bc83df)) (q (w 0x173a101c08f0421 0x9143af420f811e 0x85e047855c8423 0x24d210dc8f10ebd) (w 0x23c190421d811e 0x8f64dc875e8477 0xe2211fc08f0525 0x23c1c84245811e))))) (q (q (q (q (w 0x92e04783928493 0xff2131c08f0771 0x19c43af4265811e 0xb460478a5c8527) (w 0x1d7a16cc7c70ebd 0x23c22042f79472 0x45608a875e8623 0x1d7a0b6c16d0ebd)) (q (w 0x23c22241398272 0xcc654f875e8643 0x11f21b9c56713b9 0x23c2404377811e) (w 0xe46433875e8713 0x1d7a1c9c8d30ebd 0x23c12d425984b2 0xe862b3884e84b7))) (q (q (w 0x1d7a0c5c5670315 0x1943af43b5947e 0x8c6118875e80cb 0x1d7a1dcca330ebd) (w 0x23c25042db85b6 0xf16325875e8777 0xe321e3c08f094d 0x23c254438d811e)) (q (w 0xf36047848c8793 0x131a1e7c08f0929 0x23c1f143d3811e 0xf5e2b3843c87ab) (w 0x13821ecc5670b51 0x23c54743db811e 0x4e047801287c3 0x1d7a0fbc1f70ebd)))) (q (q (q (w 0x23c16f40018002 0xd4e1a9875e85bf 0x276a075c0eb0ebd 0x23c02e43e38ace) (w 0x159c181405d8ebe 0xa5614a875e8607 0x22521f6c5670979 0x5243af43ef8ace)) (q (w 0xfc6438875e8293 0x352040c5670101 0x23c28140d5811e 0xd1e047834687fb) (w 0x172a0bbc1770ebd 0x23c0864401811e 0x2fe2b380be821b 0xcda1acc08f06b1))) (q (q (w 0x23c03943378ace 0x4262b3810880e7 0x1d7a07bc56701ed 0x8cc3af405b80b6) (w 0xd361a6875e8467 0x147a0bec08f02f9 0x23c4d94407811e 0x5e60bc875e883f)) (q (w 0x1d7a025c08f0095 0x23c054406780ce 0x6ae04781aa8153 0x1d7a13cc2790ebd) (w 0x23c0fc427b84f6 0xd761ae875e83f3 0x1d7a03ec08f00f9 0x159c2cd44239232)))))) (q (q (q (q (q (w 0xcfe19f875e8873 0x1d7a0a9c08f02a5 0x23c136401f803e 0x73604781cc84db) (w 0xea21b8c08f06e1 0x23c1d543a9811e 0x15e2b38056811f 0x1d7a07fc0ff0ebd)) (q (w 0x159c03c43ab9462 0xc76354831c80f3 0x17921afca3d06bd 0xd1a21dc263095e) (w 0x4409a43478022 0x1e041bb877e887b 0x1d743fc81d08883 0x1d6c1fa89e48887))) (q (q (w 0x135c57144458eb2 0x101e11584068897 0x13a226c2f312ed 0x19f4124404f88de) (w 0x96a22fc49108bb 0x1ff4131447d88c2 0x14840f1447f8986 0xae01581028903)) (q (w 0x2154c2d70551 0x234436f44838a86 0x2ac16d44858b4a 0x5b60b6812703ee) (w 0x51412e80a7021d 0xc407c40a7854a 0x7de37a820e8063 0x97647788510495)))) (q (q (q (w 0xba2243c5130875 0x1174147448d8582 0x1d543b0841b08bb 0x1fc4038394891f) (w 0x1196232813480ff 0x91c16b83f70279 0x6844a982e7132e 0x2f605680bd01de)) (q (w 0x1a0414784150205 0x1b7c09280bd026a 0x1d541db80c30022 0x14f42a580150116) (w 0x2b407185430972 0x2f60a6801d0a8e 0x40a09ec41b07b9 0x68640383e507d6))) (q (q (w 0xf761f283eb0055 0xae015841508b9 0x5343aa83b70186 0xf9605680e30116) (w 0xc3e0b3819d061d 0xbe41f280bb01de 0xd441a481d507ba 0x6841ca80950132)) (q (w 0xc045814d017a 0x38c00d8023002a 0x2f600e8011015a 0x75417c80bb061d) (w 0x25404c83510692 0xfac0778807072a 0x6c00a80230006 0xedc06180110056))))) (q (q (q (q (w 0x2b4071808b0eaa 0x74045815b003a 0x1d741d38344802b 0x36200dc75b0e22) (w 0xa842478321014a 0x543ae8711074e 0x152c29e874d017a 0x561db80c30022)) (q (w 0xa3c3b7813d04e1 0x91410f86810c7e 0x1d3425c86f3026a 0x152c2a385430b7e) (w 0x6941f487550022 0x30c00a8a9907a2 0x5600e80ad076e 0x1f9a011c1570285))) (q (q (w 0x241c06c402b815a 0x34c066875d0542 0xe5c403874d0012 0x151c01583950a96) (w 0x101400e80ad0022 0x5420483c30a7a 0x36448387608057 0x1fe4150875909be)) (q (w 0x8fc36387110eba 0x1fc2a5874d0a8e 0x1014008853d0056 0xae00a83c30812) (w 0x16043b487090ec5 0x1adc29e838909fa 0x1d6c3ac824b07ea 0xd0c22483510a8e)))) (q (q (q (w 0xedc0088a3d0056 0x1d8a015c543002a 0x1604045c7ed0312 0x1d8405f85bf110a) (w 0x1d340b9826f0506 0x24069854b0e52 0x1d6c20280ad0186 0x1d3c3ac82450c7e)) (q (w 0x150c00a802b003a 0xa8410b40998022 0x152c03f83970e9a 0x1ce2052c75d072a) (w 0xd0c0ba846312aa 0xe443b084d7014a 0x1b1c25c8757076e 0x22c09a868b047e))) (q (q (w 0x443ad87590eba 0x87c16582708117 0x1024061808b014b 0x1d3c3ac82450c7e) (w 0x36c00885430056 0x743ae80990006 0x22e00a8187015a 0x30c00880a51181)) (q (w 0x12e404585810e9e 0x743ac82450c7e 0xf22045c0110a86 0x22743a680a58542) (w 0x71a041c0710106 0x1d340b988e30896 0x20c04583370a96 0x1014056875d0132))))))) (q (q (q (q (q (q (w 0x1d6412486ab0eb6 0x54015801d0e9e 0x151c29e80110a86 0x23cc34d848a802b) (w 0xd4c4a9896e8057 0xe9c015408b8972 0xc4c2a1808a8057 0x99c193408b802a)) (q (w 0x59a04cc44103ca 0x18401a851d00da 0x241c7896f02aa 0xd600a895b0816) (w 0x1d643a781730131 0x18c412488310542 0xd44b78953048a 0x102c3a682fb0116))) (q (q (w 0x30c008854b0a86 0x99a01ac0150626 0x1d643a7875102e6 0xd2036c2491062) (w 0xc071853d003a 0x1b41ae4035803a 0x50401182c10a8e 0x443a68157003a)) (q (w 0x12e4032408b80d2 0x45c2a3854300da 0x3bc21987e10116 0x442a5874d006a) (w 0x36c07180c3002a 0x115a01ac01d0006 0x12416b88db114e 0x122032c01d0002)))) (q (q (q (w 0x24c1ba82151326 0x134034851d012a 0x14ca026c1170232 0x1241bd82d705a6) (w 0x22c22d82028117 0x20a4036874d0a8a 0xecc008801d026a 0x15240c2406d8ee6)) (q (w 0xbb427b83ed032a 0x22e001801d0276 0x12415583d30ea1 0x1943a7806d0116) (w 0x4140348415003a 0x13408b811900aa 0x1f84216843302ae 0x9140d185d48093))) (q (q (w 0x1d3404486a900b2 0x10c452f8abf0022 0xb3c16981670046 0x1f8403481570282) (w 0x8c10a809a8047 0x145416782d302ce 0x1f8403480490282 0x4cc20280ef01ea)) (q (w 0x36c0ab80e30186 0x8e01a801d0006 0x2ab2024caad0205 0x7400180db02ae) (w 0x7400180db12fe 0xc06d81570206 0x243a026c023003a 0x24dc06d405582ae))))) (q (q (q (q (w 0x1d62032c01d0006 0xbfc3a94069814a 0x1641a181350cea 0x1d3435480890382) (w 0x1a42a087730022 0x743a686a90e9e 0x55c55f82c105a6 0x7400180db006a)) (q (w 0x134032813f1476 0x36c0328a3b15b2 0x12201ac01d0006 0x24dc0ab8a3b026e) (w 0xc06d8023006a 0x55c4164023803a 0x8c024c97f006b 0x8e00e800301b6))) (q (q (w 0x1dc017404d8f9e 0x193a017c38d048a 0x41c1dd85f5055a 0x5c4203822b0216) (w 0x3141b5405982d6 0x35414d844680cb 0x1b620a888480d3 0x54412740778ec2)) (q (w 0x59c06e87628113 0xac40fd8207092e 0x14fc2a2875d0eb6 0x1c440a882bb0022) (w 0x1d442a587530112 0x1d8c25182888113 0x23a045c75d0022 0x1c440458125047e)))) (q (q (q (w 0x81c3ae87f902ce 0x7ec10682090416 0x196a045c7510022 0x44122408f8806) (w 0x117c2c08a068127 0xa0c3b0409586b2 0x9601287288133 0x92204dc3a305a1)) (q (w 0x4423f40a58022 0x441368760815b 0x2f6008823e8177 0xdc203ac41d00e9) (w 0x4424c83850646 0x31625787b2817f 0x196008817300c9 0x7a2066c0cf081d))) (q (q (w 0x440f340d58022 0x38e00881ea81b7 0x9aa077c01104dd 0x4413840f58022) (w 0x41e008823a8207 0x98a085c0110495 0x4419041178022 0x4ce00883768233)) (q (w 0xd3a09ac01104b5 0x4419441378022 0x4f6008838c8277 0x9d209fc01107a9) (w 0x440c441438022 0x5c600883da82d7 0xc220bac0110481 0x4413941858022)))))) (q (q (q (q (q (w 0x62600884cc830f 0xff20cac01105f9 0x442e641a18022 0x7060088400834b) (w 0x3920e3c01106b1 0x4406340e58022 0x36600880d8818f 0x54a0f2c0110689)) (q (w 0x441b641538022 0x74e00881d283cf 0xc720e6c0110399 0x441d441e98022) (w 0x80e008826c83d7 0x18a106c0110671 0x4400d40638022 0xbe008802e8037))) (q (q (w 0x121a027c011009d 0x4423242178022 0x8fe008847c8477 0x10ea120c01104b9) (w 0x4403442458022 0x46008809480d3 0x8a04ac01d14ad 0x741b94023800e)) (q (w 0x91e00e82468493 0x4da02bc2c300ad 0xe5c28c413783a6 0x10f441481be8497) (w 0x4a127c7110eba 0x404009c2dd0e6e 0x196c315833307e2 0xe5212dc0f70eaa)))) (q (q (q (w 0x1d8212ec65b0f9a 0x1d74388875909be 0x116c29e824e84c7 0x255a133c35b08aa) (w 0x1d743ad82a10ff2 0x11ec05e86c704d7 0x152c3a682670dbe 0xd6c29e84550a86)) (q (w 0x9b616e823a84cf 0x1d82137c35b08b1 0x1d6c047830313a2 0x151c03f87630eba) (w 0xc22d83e708e6 0x2f437a826f06b6 0x11542a182670a7a 0xc3407b408f86b6))) (q (q (w 0x1c04782f500fe 0xf02047c26706b6 0xccc179880700c2 0x151c10d8003063e) (w 0x23c22c819100fe 0x9b2030c35b04ce 0x184244875502aa 0xbec22a801d076e)) (q (w 0x86c001831f05e6 0x11640c8807f0a8e 0x1861ad8267011e 0x1d5412d815b0025) (w 0x53a009c21b063e 0xfc4009814d0202 0x18ac199806108f6 0x64412e807f063e))))) (q (q (q (q (w 0x116422a8547002a 0xc133808f0436 0xe00e835b000e 0x14f43a780830eb1) (w 0xc2a3801d000e 0x1ce40d287628007 0xc1c005827c8027 0x1d542fd86ad0cee)) (q (w 0x8a40e5868103fe 0xb7c09e816d04a2 0x101c13281f9087a 0x1d443ae81ad02e6) (w 0x10fc3a7875b0eb2 0xf42a1853d0972 0x4142a5874d003a 0xe2a38003023e))) (q (q (w 0x5b2005ca3d08a5 0x113c440401580ce 0x1b3c077403d8286 0x108c17d80c31102) (w 0xd2c0d8406185b2 0x20e0e6824480ff 0x23e22d85dd0fd9 0x1ce40e8882711bd)) (q (w 0x2f422d84630d8e 0x17143ae8435026a 0x55641880a481ef 0x8ac1b380e70205) (w 0x8e011800881cf 0x1820c8c58509dd 0x1740a18757082a 0x83415b81ec80bb)))) (q (q (q (w 0x5cc02e406188de 0xad4120898d0eb2 0x3ba02ec46f00c2 0xf60b9803d0186) (w 0x59a030c14d0d89 0x186030814d128a 0xbaa0a1c94f09dd 0xe944ca41b1829a)) (q (w 0x163402e81870502 0x26340f1820f0eb2 0x1d8405e82410dea 0x7da02ec46f056a) (w 0x17442985810622 0x743a782b508de 0x1d8a02ec4ef049a 0x1ce43a8805d11a2))) (q (q (w 0x6c40fd820b0e9a 0x50c3ae84ef00c2 0x53448e405d8322 0x8a02ec06100ba) (w 0x17407e4023819e 0xc40b3406189de 0x8c277403181a6 0x1232011c05d0dbe)) (q (w 0x3f6018888f03aa 0x50e07c819b05d9 0x1ac07887f10819 0x24058814302ce) (w 0x52c02380fd0046 0x1b7c277814d028a 0x28ea023c06100ba 0x17436f8047155a)))))))) (q (q (q (q (q (q (q (w 0xc401180f9029a 0x13bc0a6804705a6 0x11e030805d0dbe 0x3e2058c8370dbd) (w 0xc40118169155a 0x1b7c277814d05a6 0xbe2078c06100ba 0x3ec01980191132)) (q (w 0x34c018806b0fc2 0x3c40a2814b0162 0x1b7c277814d008e 0x2352019c06100ba) (w 0xcf2023c43101a6 0x11d423c80470046 0x17436f84ef029a 0xccc20840338066))) (q (q (w 0x2ab401b40478862 0x174277814d008e 0x53401180f90046 0x254c447402389de) (w 0xb4c01981d50282 0x1b7c0a680610062 0xba4277802300ba 0x184011803105a6)) (q (w 0x174277814d0dbe 0xba401a8a3a8047 0x17436f84ef029a 0xcd2018c0610dce) (w 0x13408084110032 0x2e40a684330b82 0x17436f84ef0046 0x18402a81668033)))) (q (q (q (w 0x8e277805d0dbe 0xce354854704c5 0x9ac01983c90d41 0x17140fd80bd0d8e) (w 0x53455f874d05d6 0x64018801d0e9e 0x1b7a00cc02300ba 0x17400c87630552)) (q (w 0x8e48f82f88033 0xc63a881f90eb5 0x48a019c4331109 0x14a44e24035819e) (w 0x12740e581e2806f 0x19640eb81ef02be 0x11e2c684e90c6e 0xe940c485c703ad))) (q (q (w 0xa0413f8183008e 0x5c442886c70dd2 0x11e20d810b017a 0x190c159848105e1) (w 0x83a026c28b10ae 0x136026825504ae 0x36006800f0265 0x212007c1b30e99)) (q (w 0x5cc3b68103043e 0xe6c473809c80ab 0x19f433983ff08ce 0x29408b81070232) (w 0x1861c1893280bb 0x1ae3c681850f55 0x4fa042c3a50231 0x135c023409d8836))))) (q (q (q (q (w 0x1edc1ce81c0808f 0x1e4c3d287bd0f5e 0x2e621a80128163 0x6f2067c91b0969) (w 0x22078c39908d6 0x28f423d81150432 0x13fc25688c081f3 0x6a4039851b0b02)) (q (w 0x108421289c281f7 0x116c02d40fd8d8e 0x4060ed89b5082a 0x2f40c280fd0275) (w 0xcac0f883f281fb 0x456328861d0646 0xde01b8a091109 0x257a08cc2f71109))) (q (q (w 0x15ea091c3c30856 0x4ee51e885505ee 0x82c103812502cd 0x4960a682eb0412) (w 0x71a0a0c47b0909 0x11ec50941438b02 0x5141d68454828b 0xedc0a1414b88f6)) (q (w 0x21621280848287 0x5a600c80470ea9 0x5c611282af0775 0x1d340c1c19304ed) (w 0x1d643ad87510a96 0x151c2a180930c62 0x1d8c29d8768830f 0x23e288808e8323)))) (q (q (q (w 0x1d6422284af06dd 0x1ce422d8a148327 0xa841e3813503a2 0x2f436387f90eba) (w 0x5cc0e688aa8353 0x1aac3ac8445095e 0x6b408586b7014a 0x1d4429e81a88363)) (q (w 0x2cc12341b38eae 0x1d8a059c3910292 0x1d5c388875d0916 0xae0fd802a8383) (w 0x61e00e81870e9d 0x7440e4832b0a45 0xaac0fd829101b2 0x18242e282e705d6))) (q (q (w 0x61409a83df0126 0x1ca44638a3a81b3 0x30c07482e705d6 0x1d340b9810306ce) (w 0x18fc3a8822b0a8a 0x36400984150126 0xc4421a81850d8e 0x1d4c3ac875d0456)) (q (w 0x58a06cc4f90ea2 0x105c1ce89b50602 0x61c06c40e98832 0x1ce4024872881b3) (w 0x1d84456804f0c9a 0x1263b183110dd2 0x13e2a0853901b1 0x36621a87ed0269)))))) (q (q (q (q (q (w 0x1802066c3cb0199 0x204433085870a2e 0x5bc4e3856d07be 0x6144da84d7010a) (w 0x1d743b0822b07ea 0x20a43a887530eb2 0x1aac05e86c7087a 0x42c35b80a5112e)) (q (w 0x13c0c3875b010b 0x1064006824282c7 0xedc2bd875500a2 0x271c2b685710b02) (w 0x26d41fa841500fe 0x1d643ae822b030a 0x20a433a87510ea6 0x1adc0528897087a))) (q (q (w 0x1d6c0b1807f8216 0x2120b1c04f030e 0xb14249407f80fe 0x24c30485490e9a) (w 0x18841fd40858456 0x19d43ab8091017e 0x2143a840bf887a 0x216027875b02c6)) (q (w 0x1242e281b11391 0x124a024c75b0ea2 0x8ac29f874d0326 0x12413487510ec6) (w 0x42c30488970d6e 0x14ec3ad8093014a 0x6c2024c085009e 0x225c11583bb0326)))) (q (q (q (w 0x13e08586b7014a 0x4043ab40858a76 0x80c41484610eaa 0x1d6421e813501fa) (w 0x1d4c0b1c4f9131a 0x1d520c9c4350eba 0x8fc080c10101d2 0x1054442876301b2)) (q (w 0x10f40c286751052 0x1d7421a81930ec2 0x26343ac81870ea6 0x64e29c804909f2) (w 0x8ea0e4c29505d5 0x31c06780c900aa 0x5cc180876d0356 0x1aac049863f09f2))) (q (q (w 0x3340904055814a 0x1d5400580eb01f2 0x10543eb817908b6 0x1d840c281350406) (w 0x72426485bc8017 0x10d400580b310aa 0x64c0c387530eba 0x7ec07b40b38092)) (q (w 0x1d5c0cb82d705d2 0x2ce0c981870166 0x14ac40d807302bd 0x26d428984e30b5e) (w 0x1d8c27a818509d6 0x1d443a9875d0ec2 0x1bd4363843d1052 0x1a43aa40c9817a))))) (q (q (q (q (w 0x8bc3ac816d05ba 0xec3a685490c7a 0x21c39c89e90e22 0x1d4c3ae84350ec6) (w 0x1240c3801d0ea2 0xee0c980b30eb6 0xaac388802b05d1 0x65c3b188c513d2)) (q (w 0x1d4c3ae87570fda 0x64c0c3803b0eb6 0xeac373402b8166 0x105420d876105d6) (w 0x5b43aa818100ba 0x7421f853b0972 0x27a4388403b8ea6 0x1fb411f805f073e))) (q (q (w 0x10f4345803b0eae 0x27c3a887530ec6 0x1240c381930056 0x6140b180768057) (w 0xee21a875d0ea6 0x8fc33a88290201 0x1d8c025843d030a 0x1d4c3ae84350076)) (q (w 0x15043ac801d09f2 0x2c03681848077 0x7f411087fa8017 0x11ac1ef832b03fe) (w 0x4d40f281d30c12 0x1d740d68093030a 0x1d743a8800b0ec6 0x4d404783468017)))) (q (q (q (w 0x1263a982d70eae 0x1d8c3f680ed06a9 0x2c3ab81970092 0x6b43a9875d086a) (w 0x682005c7510eb6 0xdfc18086a30966 0x106c086805d0a56 0x10f441484eb0406)) (q (w 0x74015874e8093 0x2aa42a381b08057 0x150c2e287510eb6 0x1a623783e080bb) (w 0x56422182a11551 0x1d8c3b480690e72 0x2f436386f500ba 0x1762a1802b0ea2))) (q (q (w 0x1a82036c51300d1 0x1d4c3ae876101fa 0x1de2e284f9086a 0x334429814308a1) (w 0xfe42588570810f 0x106432c842f0d46 0x1dc043875501d2 0x1ce41e3846d0eae)) (q (w 0x19d420a875102ae 0x29444b843d1052 0x10d409a83df08b6 0x13e43a9875d030a) (w 0x11c4150823480ef 0x21e3ae812b02b2 0x71c0e282570b29 0x102c20883b70186))))))) (q (q (q (q (q (q (w 0xbc421786e105f6 0x8ac043873908da 0x10f433a8415017a 0x4d41ef80930c7e) (w 0x6a2043c75d030a 0x1d3404383c70abe 0x109c21487550a8a 0x171403b8729083a)) (q (w 0x6143a8822b086a 0x1de27c87530eba 0x1a9c01483c90615 0x1994217874d0542) (w 0x1c4420e84270a8a 0x11ac0ac8729022a 0x1d8c0098261047e 0x183c01584f900ee))) (q (q (w 0x1b1c21e88290cea 0x10d409a83df017a 0x1743a9875d030a 0x2dc02c81e88053) (w 0xac0ad81570e72 0x1fc04986310ea2 0x16602e80290eb6 0x7640d6858103d5)) (q (w 0x2fc2a481670e9a 0x10742138a77144a 0x12fc02c87290fae 0x61420a875100fe) (w 0x4d422d87530eba 0xa43ad805d086a 0x13d448380c880b3 0x1b1c014875b00b2)))) (q (q (q (w 0x1d740c280bd082a 0x7aa014c05d0ea6 0x1d340d683bb1192 0xea02cc22b0a92) (w 0x2aa201dc0290a86 0x56c0ab81970366 0x4fc3aa87d702da 0xac00e85c5013a)) (q (w 0xec3ae84b90052 0x157a02ec7590ec2 0x1743b1801b00da 0x1d6405e84d70dea) (w 0xac3a8875d0ec2 0x2a00dc03b0eb6 0x1d3401d800b8a8e 0x6e014801b0a92))) (q (q (w 0x1761c886890291 0x12e42a4800b0e99 0xec00e80ff00ba 0x1d52005c0290036) (w 0x1d603a801b82da 0x1ca40ac87f90382 0x1d8c03682610e72 0x1b600e87510eba)) (q (w 0x10f405e88290dea 0x11a405b40778972 0x1bd435b806d095a 0x10f405e810b1052) (w 0x1b63b1875d0ea2 0x1da03fc2ef0b21 0xa4015800b00da 0x14e4005c03b0eb6))))) (q (q (q (q (w 0xee29e800a8053 0x15c41db80170341 0x272200bc0a5112e 0x1d543ab816d010a) (w 0x1ce41cf80bb078e 0x740ad81570e22 0x1d4425c875b0056 0x9a401d87530052)) (q (w 0x2141b2406d8016 0x118c3a682ab0eae 0x56439c853f00c6 0x54c22d85810e22) (w 0x1f5c012817d0c9a 0x9a41c5806d0e52 0x2c015801d05aa 0x1d4c3ac87510eb6))) (q (q (w 0x24c304843d1052 0xa401d80bd0dd2 0x1c441cf8012804b 0x2722036c15b02ae) (w 0x1d4025404f809e 0x6c02f4075803a 0x1ce40ba846f083a 0x1d41cf871102b2)) (q (w 0x1d8c0368729009e 0x10f43458829004a 0xac00e87510ea6 0xec25c875b0016) (w 0x2e005853b0052 0x6e15086a90791 0x1d32012c1dd0385 0x7d43a640298376)))) (q (q (q (w 0xee0ee854c8057 0x1d32027c1f30e99 0x774335405f8576 0x1d60ee811c80db) (w 0x1d3203bc1dd0d2d 0x77402b408582fe 0x14e0ee805280af 0x1d32043c0890e99)) (q (w 0x4943a640898116 0x23e55f874c8117 0xd5a04ec0190ea9 0x1aac4c781730a86) (w 0x2c3ac8019014a 0x2ce0b48762813f 0x27a05dc8ad0659 0x2344394409f8a72))) (q (q (w 0x1d442a180e70036 0x2b200dc75902e6 0x21541c384ad0db2 0x7404581730036) (w 0x2c049863f0eb2 0x13200dc75d013e 0x136c26c85ff0ad6 0x19e403d8367018e)) (q (w 0x384020808b02e6 0x10d402887cb0196 0x1d642a187530302 0x2f437a86930b5a) (w 0x1aac33e80930c7e 0x27421e8675014a 0x244a026c7630eba 0x6c026898f00aa)))))) (q (q (q (q (q (w 0x2c04e87590ea2 0x22a00dc539013e 0x1d6c3ac814d0306 0x6c00580930c62) (w 0x3fc02e401b8ea2 0xef4008404d803a 0x14605b801a8023 0xa5a02ac5410035)) (q (w 0xbb408981fb007e 0x22cc30d83bf0c2e 0x1d8c456817100e6 0x1bd40d6843f0296) (w 0x225c0498631017a 0x1d8408586b7014a 0x1ce41dd82ab020a 0x1d5c15480ba807f))) (q (q (w 0x18a40968739007e 0x53411584070776 0x225c049863f0eb6 0xfe04e8761014a) (w 0xc202ec2a90015 0x10d2018c131025e 0x151c01881890a76 0x6c04e805d0e72)) (q (w 0x2c02880550ec2 0x3ec10f83ba8063 0x1a94501405d8566 0x12fc018876300ba) (w 0x2f437a86c70eb6 0xfc3b0810b0d6e 0x2c028875100aa 0xd1c17140318036)))) (q (q (q (w 0x1660a08058807f 0xee40a28437029d 0x221425689e50a22 0x6c1348059009a) (w 0x42c35b875b0ea2 0x27a413540598016 0x64403487390a76 0x1d440a680590ec6)) (q (w 0x14405e86f50d8e 0x6c018800b00aa 0x1144aa881280b3 0x27411584070022) (w 0xaac05440118eae 0x279428881e10552 0x9a4008804d095a 0x1adc3a8875b035a))) (q (q (w 0x2c02a80510216 0x2e02c87570062 0x1d5c0058191007d 0x1543ad81ad00b2) (w 0x1d3c028801b0ea2 0x4ec000400b803a 0x48c17c4011806e 0x1eaa00dca09141e)) (q (w 0x1acc2734031818a 0x52454c8884806f 0x116146800a807f 0x2c02280891555) (w 0x1460408920809b 0x11ec06b85090bbd 0x46c1668369028e 0xd0c46140558016))))) (q (q (q (q (w 0x144c0ca850108b6 0x5c25787af0f62 0x46c1b1821f07b2 0x29444b81170d76) (w 0x21436f40178016 0x17610b876280b3 0x1a63d881e70f19 0x1ce402c875d00ba)) (q (w 0x2aa40d1875b002e 0x1b2400540178016 0x1b1c26b84f480e7 0x2a034c069017a) (w 0x10844cc405980b2 0x6640b782230a62 0xf641d080f109d6 0x1e443d587bf0062))) (q (q (w 0x1bd434980690eea 0x225c08b87fd017a 0x27344da4031814a 0x16401887930f7a) (w 0x1d6c55480730e72 0x13400b80bd0d26 0x5e0228087131e 0x1d6c3ae805d0eb1)) (q (w 0x16615e800a8063 0x2a02ec1b90015 0x47c00540698146 0x1ee08d800a80e7) (w 0x2a040c29f0015 0xa8c00540858582 0x22e153800a8113 0x2a04fc2a50015)))) (q (q (q (w 0xa4005400f801e 0x28e161800a8053 0x2a054c2bf0015 0xa6400540ad8422) (w 0x2fe14e800a8177 0x2a062c85f0015 0x2a9400540c79432 0x32e4c1800a8193)) (q (w 0x2a066c3310015 0x275c00540cf8492 0x386555800a81af 0x2a073ca790015) (w 0x254c00540438086 0x3c618d800a81db 0x2a07bc3b50015 0xb2400540f982a2))) (q (q (w 0x3f6170800a81f7 0x2a07fc2870015 0x230c0054101850a 0x42e1f7800a820b) (w 0x2a086c8eb0015 0xb1c00541138472 0x1b6036800a822b 0x2a03ac0750015)) (q (w 0x424005411b82ee 0x19e033800a8213 0x2a08ec2790015 0x2184005411f84f6) (w 0xb6016800a8243 0x2a02bc0570015 0x2a4c0054123923a 0x37606e800a824b))))))))) (q (q (q (q (q (q (q (w 0x2a029c0530015 0x19a400540a7814e 0x11602280868017 0xd7a043c07b0171) (w 0xb405cc1270102 0x12e400b80291552 0x1243ad412b931e 0x10fc3a987610ec6)) (q (w 0xa405c87550346 0x5c554812b0972 0x2ec4904049931e 0x2bca095c8550722) (w 0x8ec3b9812903e2 0xc6401380c3012a 0x170426a84f3033e 0x6d40108009082a))) (q (q (w 0x13c05d8649076e 0x1d6c02f808f0056 0x4ac06681670eaa 0x1a0405e86c7001e) (w 0x12e401480b9087a 0x5c4c78aa90092 0x5419f8008801f 0xae40704015947a)) (q (w 0x263c01684b90272 0xcec4264017802e 0x8648f802308e6 0x542d582930431) (w 0x8e09c8259147a 0x5c04380f90115 0xb2007c00f1552 0x11c3b140178032)))) (q (q (q (w 0x2743b087590eba 0x3e00780170e9e 0x5e3ac80b30eb9 0x272400e8045001d) (w 0x2aa402680d8801f 0x1440444027801e 0x5c05840298192 0x1d3c016809d131e)) (q (w 0x3c55480270032 0x3a40ed400f808a 0x9e21a804a802f 0x3e00e89c9001d) (w 0x3a015c3e305c9 0xa84017400f816e 0x150c03b80e0805f 0x2ac0028007016a))) (q (q (w 0x484016810f0872 0x3e41724005801e 0x150c0178215008b 0x68c007805d02ce) (w 0x160d180050062 0x14017c0f90215 0x11e10a82e4800b 0x29441880a101e9)) (q (w 0x14e400380248093 0x35c09083d7021e 0x13629c8004800f 0x1e00780070009) (w 0x13e111827f01e9 0x3428d80411151 0x3616f82450342 0x340d78305101d))))) (q (q (q (q (w 0x22ac2b6804f045a 0x1d8c1fa817302de 0x1d6445687610eb6 0x225c41881170ffa) (w 0x1343a7800f014a 0xda006c007000a 0xf2416f818f034e 0xebc00d804a806f)) (q (w 0x1d5427e85110aca 0x60410983830702 0xdc29e86a90ea6 0x22ac26a832514a2) (w 0x1d6c3b183f511c6 0x1ff435d88970eb2 0x3c0268117014a 0x342d680070a9e))) (q (q (w 0x203a003c74f000a 0x1d6429c875b079e 0x3c003809d0e9e 0x2a040db4005800a) (w 0x16409281a30eb2 0x3c08b8841000a 0x97c49140058e9e 0x4f2003c16500a6)) (q (w 0x210406d400d82e6 0x164172401b822e 0xf242a180788083 0x13602c82e503f6) (w 0x89c19184210119 0x1f426b88810502 0x5cc0268761115a 0x1d643a787630eba)))) (q (q (q (w 0x1b1c37486f50ffa 0x3c29c80bd022e 0x1b140b3404d849a 0x59c02382a0809f) (w 0x68c05f805d001a 0x1343a7802f0eb2 0x36002800f0a72 0x7ec0d1802b01f5)) (q (w 0x322017c0d501c6 0x5cc16f802f0346 0x31c0b3402f8146 0x1d8422d80dd008e) (w 0x14e43ae8063136a 0x1aa43a988d10e52 0x20a4420802f0a86 0x3c3ac843d022e))) (q (q (w 0x5a006c00d0146 0x1d3a00bc6751052 0x8b40d7400d801a 0xdc2c1816f0ada) (w 0x29444b8a5105be 0x238c0b98133064a 0x6f2017c1170ffa 0x20a41e485550a56)) (q (w 0x5cc0998325087a 0x294401881a702be 0x29444b876307ea 0x1d6c471875d09b6) (w 0x1d6400681170ffa 0x92c1ca4037801e 0xd0c01b807103be 0x14f43ae80311266)))))) (q (q (q (q (q (w 0x1d8c1fa81170d76 0x343ad813305f6 0xc6007875902e6 0xe044fd81a50e71) (w 0xc142a7802f0d4e 0xbe00781730266 0xbc3ae8061006d 0x45c35d80310ea6)) (q (w 0x1d6c099876307ea 0x3c3ac8173001a 0xac2b08114805f 0x15c0578081021e) (w 0xde04181328063 0xc405181090051 0x1d6c0b980370346 0x1401785c50eb2))) (q (q (w 0x163a7800d001e 0x68c00d81fb01c1 0x3c05180070216 0xa629d8004801b) (w 0x584070400d801a 0xa4006800f000e 0x142a080050a8e 0x362a08004800f)) (q (w 0xac0b380a9013d 0x68c00d81fb0082 0x203200dc075019e 0x21c00d40298122) (w 0x1d7421e86750052 0x1c0c5800f0ea6 0xd0c082401b800a 0xa421a880d0026)))) (q (q (q (w 0x1d4c3ae843d0cea 0x6c456816b08b6 0x1d8c006875b0eba 0x36002853b000e) (w 0x2140ac807b014d 0x26d406c801308b6 0x20a43ae8753086a 0x343548007087a)) (q (w 0x151c002853b001e 0x1540734005800a 0x1600e8004800f 0x25140a6804f0dbd) (w 0x360a681230dbe 0x344f480ed13ed 0x16002800d829a 0x46200dc41d0439))) (q (q (w 0x44c522402b800a 0x23ca017c2db06be 0x3aa018c50103be 0x7c1a883950f9a) (w 0x25bc0348a09062a 0x34451e8067024e 0xe001800506fa 0x96201bc15500c9)) (q (w 0x10601680f10a0a 0x3bc023c0990e51 0x5ec0b9832f0186 0x28f43a780410eb2) (w 0x44049863f001e 0x1400e8541005a 0x1ac3f280e48083 0x3ec0e78205082a))))) (q (q (q (q (w 0x32c08685070b02 0x2f437480410002 0x14e42a0875d0022 0x46002802d003a) (w 0x141e2802b0001 0x1d8432687288057 0x16043a780bd0dd2 0x7429d802b01fe)) (q (w 0xae008802d0146 0x23f4037801f012d 0x84c03483b1089a 0x1cc0ae896f05aa) (w 0x1c51e8259024e 0x8f4033801d005e 0x28c13482e7005a 0x382003c0050236))) (q (q (w 0x7e00080cb0ac2 0xac01d84b9000e 0x44002802d001e 0x8cc2858066800f) (w 0xe4c02d896f0c66 0x1451e801d0846 0xb94544815c8023 0x11e407b80f905ce)) (q (w 0x28f40088a0912ea 0x1c00e8027000a 0x3cc3b040118a72 0x150439487530eb2) (w 0x1d3c00885390eba 0x10d400d4011803a 0x1d5429c87290302 0x150400e801105ba)))) (q (q (q (w 0x180403f841e8023 0xadc0ff885109ca 0x231412986950396 0x105423781db06c2) (w 0x28f403d896f0e72 0x3c00e8075005e 0x1d8c3ad80050b5a 0x1d4c1ce8011000e)) (q (w 0x1b3401880288037 0x1a4c34c886d0d6a 0x6c3ab80910b26 0x1c3b1875b001e) (w 0x6e3a9839d0022 0x6c3aa841d0309 0x6443ae87530e52 0x14ec25f8011000e))) (q (q (w 0x9e37380448037 0x1400d803b0236 0x76a00dc00f0022 0x1d7405e86930fae) (w 0xa600d853b0ea6 0x1d840be80230071 0xa425c87530eb2 0x1400380110036)) (q (w 0x462a38007803a 0x5241bc89a51109 0x28c1e281e10006 0xb42a184b900ce) (w 0x314029401b800a 0x11c0244029801e 0x6c014821f001e 0x1d3c00385430022))))))) (q (q (q (q (q (w 0x314036401b803a 0xa60078103043e 0x1fb4025809b020d 0x37c01482dd0006) (w 0x1d7407c81730ed2 0x1bd441887590ec6 0x3c05e80a50d8e 0x14f42d6801b003a)) (q (w 0x1c00285430972 0xe00e874f0022 0x1d7200dc11f02cd 0x1aac3aa853d007a) (w 0x29401b82831062 0x3c39487590ec2 0x1d3c0088003000e 0x278a001c4ef003a))) (q (q (w 0x10cc51e84230086 0x1aba003c0050006 0x278c2114011802e 0x1451e80430006) (w 0x1f8423b8974802f 0xc0028a3d002e 0x2b4019803e802f 0xa600180050722)) (q (w 0x14039823101ad 0x34c18b402b805a 0x1d451e802b0012 0x142a08003001e) (w 0x28c173402f805a 0x80433781348063 0xce08b86cd03a2 0x32c288803102ae)))) (q (q (q (w 0x1dcc3ae802f0002 0xc468800f0a76 0x60168019000a 0x21b411b80c10319) (w 0xbec36986c70c32 0x66c0fd834103a2 0x1f8417c80e1033a 0x5ec288852902ce)) (q (w 0x43406580c7069a 0xecc3ae80170906 0x1400e85390ee6 0x234400786a9005a) (w 0x1a200bc0010006 0xac093802101a6 0x8f40518003147a 0x7c010c02d000a))) (q (q (w 0x400b84b90076 0x6002802d001e 0x3840fd856f0fed 0x45c36685110066) (w 0x6401881570ec2 0x14f4014802d0eba 0x150c2a384b90042 0x3c00188d10002)) (q (w 0x116c0df8710802f 0xc46880170196 0x1a4c016875d0032 0x6000853d017a) (w 0x5e001815b01f9 0x14039811d02cd 0x64012801a8033 0x140078ad90d8a))))) (q (q (q (q (w 0x662a0800302b6 0x343b980010025 0x14ec00c800301da 0x135c00884c48027) (w 0x1d843ae818102e6 0x10fc3a787530eb2 0x13e400e8013001e 0x1d64088875c8023)) (q (w 0x1d543a787110ea6 0x4c00e8539000e 0x22aa003c00f002e 0x104c17d86190d62) (w 0x240b984ad01a6 0xd40218759002a 0xc002874f147a 0x3c00b86a90002))) (q (q (w 0x2600e8013000e 0x243aa80070021 0x4dc0fd81008023 0x1b7c3ae87530836) (w 0x1d5400887630ec2 0x1aa400080030012 0x1e003800f002e 0x1a004c0ed0005)) (q (w 0x9c01d40078a72 0x12e40078005019a 0xf32007c0070026 0x5c05e86930012) (w 0x12e400780230eaa 0x400380050026 0x2c36f4005803a 0x1600b8005029a)))) (q (w 0x1c443a9839f0095 0x5c0008005003a 0x11bc3b14005801a 0x5c0008739049e) (w 0x6006800301da 0x853d0009 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h92 h95 h96 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573021 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1192,(R Z2196 u59 59),Z3328⟩,⟨Z333,Z1403,(R Z2376 u112 112),Z3722⟩,⟨(R Z616 u92 92),Z1763,(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z961,Z1965,Z2965,Z4060⟩⟩,⟨⟨(R u65 Z128 65),Z1236,(R u48 Z2235 48),Z3495⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),(R u48 Z2456 48),Z3765⟩,⟨(R Z665 u79 79),Z1799,Z2773,Z3914⟩,⟨(R Z1021 u92 92),Z2021,Z3003,Z4123⟩⟩,⟨⟨(R u1 Z207 1),Z1274,(R Z2297 u61 61),Z3582⟩,⟨(R Z510 u66 66),(R u96 Z1529 96),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z718,Z1850,(R u127 (R u119 Z2843 119) 127),Z3951⟩,⟨(R Z1071 u81 81),(R Z2089 u33 33),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4165⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R u48 Z2332 48),Z3641⟩,⟨(R Z563 u79 79),(R (R Z1574 u15 15) u32 32),Z2664,Z3847⟩,⟨(R u82 Z906 82),Z1905,(R u119 Z2889 119),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1134,(R u34 Z2131 34),(R u63 Z3235 63),Z1134⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1213 96),Z2211,Z3339⟩,⟨(R Z350 u79 79),(R Z1415 u32 32),(R Z2381 u112 112),Z3737⟩,⟨Z625,(R Z1768 u33 33),Z2736,Z3884⟩,⟨(R Z966 u81 81),(R Z1983 u55 55),Z2971,Z4064⟩⟩,⟨⟨Z146,Z1247,(R u48 Z2242 48),Z3538⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),(R u48 Z2460 48),Z3786⟩,⟨(R Z670 u79 79),(R u34 Z1810 34),Z2787,(R (R Z3919 u15 15) u79 79)⟩,⟨Z1032,Z2040,(R Z3016 u114 114),Z4153⟩⟩,⟨⟨(R u65 Z226 65),(R Z1285 u81 81),Z2307,Z3594⟩,⟨Z532,Z1534,(R u119 Z2621 119),Z3827⟩,⟨Z722,Z1867,(R u127 (R u119 Z2850 119) 127),Z3959⟩,⟨(R u18 Z1083 18),Z2102,Z3195,(R u18 Z1083 18)⟩⟩,⟨⟨Z282,Z1342,(R u48 Z2342 48),Z3661⟩,⟨Z575,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2678,Z3858⟩,⟨Z917,(R u34 Z1916 34),Z2932,Z4032⟩,⟨(R Z1154 u55 55),(R u98 Z2151 98),(R u63 Z3265 63),(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1223 96),(R (R Z2221 u111 111) u123 123),Z3399⟩,⟨Z378,(R Z1469 u61 61),(R u63 Z2394 63),Z3756⟩,⟨(R Z639 u15 15),Z1780,Z2753,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R u119 Z1994 119),(R Z2989 u50 50),Z4110⟩⟩,⟨⟨Z175,(R Z1256 u17 17),Z2258,Z3543⟩,⟨(R u65 Z450 65),Z1508,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3792⟩,⟨Z687,(R u98 Z1828 98),Z2799,Z3934⟩,⟨Z1043,Z2056,(R Z3092 u59 59),Z4157⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3609⟩,⟨Z546,(R u96 Z1539 96),(R u119 Z2633 119),Z3831⟩,⟨(R u48 Z792 48),Z1880,Z2872,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),(R Z2112 u97 97),(R Z3201 u61 61),(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R Z1367 u59 59),Z2354,Z3683⟩,⟨Z596,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3866⟩,⟨Z934,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z4040⟩,⟨(R u119 Z1162 119),(R u98 Z2158 98),(R u63 (R u48 Z3270 48) 63),(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1227,(R u48 Z2228 48),Z3458⟩,⟨Z404,Z1478,(R u48 Z2446 48),Z3761⟩,⟨Z653,(R Z1793 u97 97),Z2761,Z3907⟩,⟨(R u82 Z1000 82),(R u48 Z2013 48),Z2994,Z4119⟩⟩,⟨⟨(R Z191 u66 66),Z1265,(R Z2270 u112 112),Z3572⟩,⟨Z486,Z1520,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨Z704,(R u98 Z1838 98),(R u127 (R u119 Z2834 119) 127),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1058,Z2067,Z3111,Z4161⟩⟩,⟨⟨Z244,(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨Z558,Z1551,Z2653,Z3837⟩,⟨(R u96 Z817 96),Z1892,(R Z2881 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨Z316,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2364,Z3716⟩,⟨(R Z612 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3875⟩,⟨Z948,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4053⟩,⟨(R Z1176 u95 95),Z2172,Z3319,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1201,Z2198,Z3333⟩,⟨Z342,Z1404,(R Z2377 u112 112),Z3724⟩,⟨(R Z617 u92 92),Z1764,(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z963,Z1971,Z2966,Z4061⟩⟩,⟨⟨(R u65 Z129 65),Z1239,(R u48 Z2236 48),Z3496⟩,⟨Z429,(R (R Z1495 u95 95) u125 125),(R u48 Z2457 48),Z3773⟩,⟨(R Z666 u79 79),(R u34 Z1801 34),(R Z2778 u50 50),Z3915⟩,⟨Z1023,(R u48 Z2025 48),Z3004,Z4129⟩⟩,⟨⟨(R u1 Z212 1),Z1277,(R Z2299 u61 61),Z3585⟩,⟨Z512,(R u96 Z1530 96),(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z719,Z1852,(R u127 (R u119 Z2846 119) 127),Z3955⟩,⟨(R Z1072 u81 81),Z2091,(R (R Z3123 u92 92) u128 128),Z4166⟩⟩,⟨⟨Z276,(R u82 Z1332 82),(R u48 Z2333 48),Z3642⟩,⟨(R Z564 u79 79),(R u96 Z1646 96),Z2665,Z3848⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u119 Z2895 119),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1141,(R u34 Z2134 34),(R u63 Z3236 63),Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1216 96),(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨(R Z351 u79 79),(R Z1420 u32 32),(R u63 (R u48 Z2385 48) 63),Z3739⟩,⟨Z626,(R Z1770 u33 33),(R u119 Z2738 119),Z3885⟩,⟨Z970,(R Z1984 u55 55),Z2972,Z4104⟩⟩,⟨⟨Z172,Z1248,Z2252,Z3539⟩,⟨(R u65 Z446 65),Z1500,(R u48 Z2461 48),Z3787⟩,⟨Z671,(R u34 Z1813 34),Z2788,Z3924⟩,⟨Z1037,Z2041,(R Z3017 u114 114),Z4154⟩⟩,⟨⟨(R u65 Z227 65),(R Z1286 u81 81),Z2309,Z3595⟩,⟨(R Z533 u15 15),Z1535,(R u119 Z2626 119),Z3828⟩,⟨Z723,Z1868,(R u127 (R u119 Z2852 119) 127),Z3960⟩,⟨(R u18 Z1087 18),Z2103,(R Z3198 u61 61),(R u18 Z1087 18)⟩⟩,⟨⟨Z293,(R Z1363 u59 59),(R u48 Z2343 48),Z3663⟩,⟨Z585,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2681,Z3860⟩,⟨Z922,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z4034⟩,⟨(R Z1155 u55 55),(R u98 Z2152 98),(R u63 Z3266 63),(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1224,(R (R Z2222 u111 111) u123 123),Z3408⟩,⟨Z400,(R Z1470 u61 61),(R u63 Z2396 63),Z3758⟩,⟨(R Z640 u15 15),Z1789,Z2755,Z3901⟩,⟨(R u18 Z986 18),(R u119 Z1996 119),(R Z2990 u50 50),Z4112⟩⟩,⟨⟨Z176,(R Z1259 u17 17),Z2259,Z3546⟩,⟨(R u65 Z452 65),Z1509,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3800⟩,⟨Z697,(R u98 Z1829 98),(R Z2801 u114 114),Z3935⟩,⟨Z1051,(R Z2061 u112 112),(R Z3093 u59 59),Z4158⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z547,(R u96 Z1540 96),(R Z2644 u123 123),Z3832⟩,⟨(R u48 Z795 48),Z1886,Z2875,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1113 82),(R Z2114 u97 97),Z3220,(R u82 Z1113 82)⟩⟩,⟨⟨Z306,Z1381,Z2361,Z3684⟩,⟨Z598,(R u98 Z1735 98),Z2693,Z3868⟩,⟨Z935,(R u98 Z1938 98),Z2946,Z4045⟩,⟨(R u119 Z1168 119),(R u98 Z2160 98),(R u63 (R u48 Z3272 48) 63),(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1228 96),(R u48 Z2229 48),Z3488⟩,⟨Z405,Z1479,(R u48 Z2448 48),Z3762⟩,⟨Z654,(R Z1794 u97 97),Z2762,Z3908⟩,⟨(R u82 Z1008 82),(R u48 Z2016 48),Z2995,Z4120⟩⟩,⟨⟨(R Z193 u66 66),Z1267,(R Z2271 u112 112),Z3575⟩,⟨Z497,(R Z1521 u32 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨Z707,(R u98 Z1839 98),(R u127 (R u119 Z2837 119) 127),Z3945⟩,⟨Z1063,Z2074,(R (R Z3118 u123 123) u128 128),Z4162⟩⟩,⟨⟨Z247,(R u82 Z1319 82),Z2329,Z3635⟩,⟨(R Z559 u79 79),(R u63 Z1566 63),Z2654,Z3839⟩,⟨(R u96 Z820 96),Z1893,(R Z2883 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨Z1126,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),Z1126⟩⟩,⟨⟨Z319,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2365,Z3718⟩,⟨Z613,Z1746,Z2707,Z3877⟩,⟨Z951,Z1955,(R (R Z2960 u123 123) u125 125),Z4054⟩,⟨Z1182,(R Z2191 u59 59),Z3321,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1203 u32 32),Z2200,Z3335⟩,⟨(R Z347 u79 79),Z1410,(R Z2378 u112 112),Z3733⟩,⟨Z618,Z1765,(R u119 Z2727 119),Z3882⟩,⟨(R Z964 u81 81),(R Z1979 u55 55),Z2968,Z4062⟩⟩,⟨⟨(R u65 Z130 65),Z1242,(R u48 Z2240 48),Z3505⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R u48 Z2458 48),Z3774⟩,⟨(R Z667 u79 79),(R u34 Z1802 34),(R Z2779 u50 50),Z3916⟩,⟨Z1025,(R u48 Z2028 48),(R Z3013 u114 114),Z4131⟩⟩,⟨⟨(R u1 Z213 1),Z1280,(R Z2300 u61 61),Z3589⟩,⟨Z522,Z1532,(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z720,Z1854,(R u127 (R u119 Z2847 119) 127),Z3957⟩,⟨(R Z1074 u81 81),Z2093,Z3177,Z4167⟩⟩,⟨⟨Z277,(R Z1337 u92 92),Z2339,Z3644⟩,⟨Z565,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z2671 u50 50),Z3849⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R Z2911 u128 128),Z4018⟩,⟨(R Z1151 u55 55),(R u98 Z2145 98),(R u63 Z3246 63),(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1217 96),(R Z2218 u111 111),Z3380⟩,⟨Z353,Z1447,(R u63 (R u48 Z2388 48) 63),Z3741⟩,⟨Z628,Z1777,(R u119 Z2739 119),Z3886⟩,⟨(R u18 Z981 18),Z1985,Z2977,Z4108⟩⟩,⟨⟨Z173,Z1251,Z2253,Z3540⟩,⟨(R u65 Z447 65),Z1506,Z2488,Z3789⟩,⟨Z674,(R u98 Z1826 98),Z2793,Z3928⟩,⟨Z1038,Z2044,Z3071,Z4155⟩⟩,⟨⟨(R u65 Z231 65),Z1288,Z2311,Z3596⟩,⟨Z541,Z1536,(R u119 Z2627 119),Z3829⟩,⟨Z777,(R Z1874 u33 33),(R u119 Z2855 119),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u18 Z1089 18),Z2106,(R Z3199 u61 61),(R u18 Z1089 18)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1364 u59 59),(R u48 Z2344 48),Z3665⟩,⟨Z592,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2682,Z3861⟩,⟨Z924,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z4038⟩,⟨Z1156,(R u98 Z2154 98),(R u63 (R u48 Z3267 48) 63),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1225 96),Z2223,Z3424⟩,⟨Z401,(R Z1471 u61 61),(R u63 Z2399 63),Z3759⟩,⟨Z651,Z1790,Z2756,Z3902⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R Z2991 u50 50),Z4113⟩⟩,⟨⟨Z184,Z1262,Z2265,Z3550⟩,⟨Z466,Z1510,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3801⟩,⟨Z701,(R u98 Z1836 98),(R Z2802 u114 114),Z3936⟩,⟨Z1052,(R Z2062 u112 112),(R Z3094 u59 59),Z4159⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z548,(R u96 Z1541 96),Z2647,Z3833⟩,⟨Z814,Z1887,Z2878,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z1114 82),(R Z2115 u97 97),Z3222,(R u82 Z1114 82)⟩⟩,⟨⟨Z307,(R (R Z1388 u92 92) u95 95),Z2362,Z3686⟩,⟨Z600,(R u98 Z1736 98),(R Z2696 u114 114),Z3873⟩,⟨Z937,(R u98 Z1942 98),Z2947,Z4046⟩,⟨(R u119 Z1171 119),(R u98 Z2161 98),Z3317,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1231,(R u48 Z2230 48),Z3489⟩,⟨(R u1 Z421 1),Z1481,(R u48 Z2450 48),Z3763⟩,⟨Z663,(R Z1795 u97 97),Z2767,Z3912⟩,⟨(R u82 Z1009 82),(R u48 Z2019 48),Z2997,Z4121⟩⟩,⟨⟨Z194,Z1268,(R Z2275 u112 112),Z3577⟩,⟨Z498,(R u96 Z1527 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩,⟨Z713,(R u98 Z1840 98),(R u127 (R u119 Z2840 119) 127),Z3949⟩,⟨Z1064,Z2076,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4163⟩⟩,⟨⟨Z261,(R u82 Z1322 82),(R u48 Z2330 48),Z3637⟩,⟨(R Z560 u79 79),(R u63 Z1568 63),Z2655,Z3840⟩,⟨(R (R Z825 u79 79) u112 112),Z1898,(R Z2884 u55 55),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1129,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128),Z1129⟩⟩,⟨⟨Z329,(R (R Z1393 u95 95) u123 123),Z2374,Z3719⟩,⟨(R Z614 u92 92),Z1751,(R (R Z2721 u55 55) u61 61),Z3878⟩,⟨Z952,Z1958,(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨Z1186,(R Z2193 u59 59),Z3325,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1210 96),Z2205,Z3337⟩,⟨(R Z348 u79 79),Z1414,(R Z2379 u112 112),Z3735⟩,⟨Z624,Z1766,(R u119 Z2730 119),Z3883⟩,⟨(R Z965 u81 81),(R Z1982 u55 55),Z2969,Z4063⟩⟩,⟨⟨Z139,Z1245,(R u48 Z2241 48),Z3536⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),(R u48 Z2459 48),Z3784⟩,⟨(R Z668 u79 79),(R u34 Z1803 34),Z2781,Z3917⟩,⟨Z1027,(R u48 Z2031 48),(R Z3015 u114 114),Z4132⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),(R Z2302 u61 61),Z3591⟩,⟨Z528,Z1533,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z721,Z1866,(R u127 (R u119 Z2849 119) 127),Z3958⟩,⟨Z1076,Z2096,Z3194,Z1076⟩⟩,⟨⟨Z281,Z1341,(R u48 Z2341 48),Z3651⟩,⟨Z571,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z2673 u50 50),Z3854⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1912 34),Z2912,Z4024⟩,⟨(R Z1153 u55 55),(R u98 Z2148 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1222 96),(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨Z377,Z1455,(R u63 (R u48 Z2390 48) 63),Z3745⟩,⟨Z637,Z1779,(R Z2751 u125 125),Z3896⟩,⟨(R u18 Z983 18),(R u119 Z1990 119),Z2978,Z4109⟩⟩,⟨⟨Z174,Z1254,Z2257,Z3542⟩,⟨(R u65 Z449 65),Z1507,Z2499,Z3791⟩,⟨Z675,(R u98 Z1827 98),Z2794,Z3929⟩,⟨Z1039,Z2053,Z3085,Z4156⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2320,Z3601⟩,⟨Z542,(R u96 Z1538 96),(R u119 Z2632 119),Z3830⟩,⟨(R u48 Z790 48),(R Z1877 u33 33),Z2859,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2109,(R Z3200 u61 61),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1366 u59 59),(R u48 Z2345 48),Z3680⟩,⟨Z595,(R u34 Z1720 34),Z2690,Z3864⟩,⟨Z926,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z4039⟩,⟨(R u119 Z1159 119),(R u98 Z2157 98),(R u63 Z3269 63),(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1226 96),(R u48 Z2224 48),Z3445⟩,⟨Z402,(R Z1473 u61 61),(R u48 Z2440 48),Z3760⟩,⟨Z652,Z1792,Z2757,Z3906⟩,⟨(R u82 Z999 82),Z2011,Z2992,Z4118⟩⟩,⟨⟨(R Z190 u66 66),Z1264,Z2269,Z3553⟩,⟨Z471,Z1519,Z2525,Z3803⟩,⟨Z703,(R u98 Z1837 98),(R Z2805 u114 114),Z3938⟩,⟨Z1057,Z2064,(R Z3096 u59 59),Z4160⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R Z2327 u125 125),Z3632⟩,⟨Z554,(R u96 Z1542 96),Z2652,Z3835⟩,⟨(R u96 Z815 96),Z1888,(R Z2880 u55 55),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z1115 82),(R Z2116 u97 97),(R (R Z3224 u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨Z310,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2363,Z3697⟩,⟨Z604,(R u98 Z1739 98),(R Z2699 u114 114),Z3874⟩,⟨(R Z938 u17 17),(R u98 Z1943 98),Z2948,Z4048⟩,⟨(R u119 Z1174 119),(R u98 Z2163 98),Z3318,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1235,Z2233,Z3491⟩,⟨(R u1 Z423 1),Z1490,(R u48 Z2453 48),Z3764⟩,⟨Z664,(R Z1796 u97 97),Z2768,Z3913⟩,⟨(R u82 Z1012 82),(R u48 Z2020 48),Z2998,Z4122⟩⟩,⟨⟨(R u1 Z205 1),Z1273,Z2276,Z3579⟩,⟨(R Z509 u66 66),(R u96 Z1528 96),Z2594,Z3810⟩,⟨Z714,(R u98 Z1841 98),(R u127 (R u119 Z2841 119) 127),Z3950⟩,⟨Z1069,Z2080,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4164⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1323 82),(R u48 Z2331 48),Z3639⟩,⟨(R Z561 u79 79),(R u63 Z1571 63),Z2656,Z3841⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1901 u97 97),(R u119 Z2888 119),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1132,(R u34 Z2128 34),(R Z3228 u125 125),Z1132⟩⟩,⟨⟨Z330,Z1398,Z2375,Z3721⟩,⟨(R Z615 u92 92),Z1754,(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨Z960,Z1959,(R (R Z2964 u123 123) u125 125),Z4059⟩,⟨Z1189,(R Z2195 u59 59),Z3327,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
