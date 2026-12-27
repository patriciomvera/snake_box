import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 15771984011) (lf 133605361361107) (lf 66528306159669)) (node (node (lf 2080497675) (lf 123159664394326) (lf 2080497675) (lf 2080497675)) (lf 7852204085) (lf 136903762026649) (lf 3244315)) (node (lf 84628054144109948558278664) (lf 2072733) (lf 1013431976446263456) (lf 3473761)) (node (lf 123708011454621) (lf 7181279307) (lf 1071986469458690218) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 11677769774) (lf 4765048839) (lf 4765048839)) (lf 3154468903) (lf 16443482325) (lf 9298276040562678857908)) (node (node (lf 82209907429036952849072136) (lf 126458870415456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107859607) (lf 122610245066955) (lf 3162411)) (node (lf 10537361555) (lf 12953526433) (lf 2007269) (lf 3506539)) (node (lf 1384611) (lf 14027432139) (lf 132507057873069) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 122609976533143) (lf 2072701)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 66524279021593) (lf 68725718491165) (lf 3342661)) (node (lf 2214846491) (lf 1745101) (lf 66528037642343) (lf 3309941)) (node (lf 127005875314855) (lf 7583965261) (lf 62129722695729) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 133053792796736) (lf 13624369291) (lf 13624369291)) (lf 132504104607917) (lf 66526426865689) (lf 3293443)) (node (lf 100615582834835) (lf 136901614182553) (lf 1843297) (lf 3408215)) (node (lf 53328528793617) (lf 1035937878814244998) (lf 8855486620552901755048) (lf 3506557)) (node (lf 12416589993) (lf 132505178546321) (lf 1666395641519816786) (lf 15704342558)))) (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 3020251149) (lf 8043744303020015894674) (lf 68727597867061)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 12148170901) (lf 136903761928345) (lf 3522845)) (node (lf 7969822190145161576596) (lf 1135012671294636188) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 123708011454609) (lf 99740291233316286277107722) (lf 1071985919098699946) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 131953073193006) (lf 13355786375) (lf 13355786375)) (lf 131403519221903) (lf 1540279456911474758) (lf 1693419988130267192)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135830) (lf 999920078253801626) (lf 3391797)) (node (lf 14698111115) (lf 614467) (lf 1612345848116297766) (lf 3408241)) (node (lf 1482921) (lf 15906513101) (lf 132507057627309) (lf 10469228572))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 62126769446929) (lf 999917878962077846) (lf 208915598835804)) (node (node (lf 15944596496403) (lf 133056611369066) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719529) (lf 123709890977949) (lf 3162443)) (node (lf 2080595983) (lf 1630279) (lf 66528037642313) (lf 3424633)) (node (lf 127005338427527) (lf 7584096337) (lf 1657386792259289136) (lf 1335326))) (node (node (node (lf 24740957921293) (lf 14631329882) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 66526426767385) (lf 3482023)) (node (lf 118209782145171) (lf 1466523) (lf 1585320401323032608) (lf 3539287)) (node (lf 53328528777241) (lf 7047159881) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 15637881001) (lf 1080987069898653840) (lf 134706483716307) (lf 16912449566)))) (node (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (lf 11611234445) (lf 7852433491) (lf 136905641320629)) (node (node (lf 1187857) (lf 15369715802) (lf 1187857) (lf 1187857)) (lf 1482901) (lf 9150593986187708924056) (lf 3473695)) (node (lf 1269787) (lf 450607) (lf 8929278099347788546210) (lf 3457383)) (node (lf 319523) (lf 129207314768011) (lf 62129722712109) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 122610110882003) (lf 136905641238713)) (node (node (lf 1812127763) (lf 15705350250) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 68725987057755) (lf 3440961)) (node (lf 10477894764999764770828) (lf 1663171) (lf 131407277777063) (lf 3506545)) (node (lf 1876149) (lf 8707854109071898132620) (lf 16175194347) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 66526426882133) (lf 16980549869)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 139103322218701) (lf 3359055)) (node (lf 18144022470681) (lf 6912925767) (lf 132506789404873) (lf 3539321)) (node (lf 8486285992611741450374) (lf 62128917192777) (lf 132507057660081) (lf 548894))) (node (node (node (lf 918828892453732493) (lf 15704342595) (lf 918828892453732493) (lf 918828892453732493)) (lf 12282405043) (lf 119311441764505) (lf 3408135)) (node (lf 963870386017198226) (lf 1581237) (lf 123710025179297) (lf 3440987)) (node (lf 35736342700049) (lf 15638012103) (lf 131407546245347) (lf 100065222246416)) (node (lf 11745468587) (lf 63227757764691) (lf 134156727894226) (lf 12215148598)))) (node (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (lf 1417357) (lf 16443416787) (lf 139104933028053)) (node (node (lf 26939175837705) (lf 133055537627226) (lf 26939175837705) (lf 26939175837705)) (lf 3691405335) (lf 1558296054712647706) (lf 3227941)) (node (lf 50029725442067) (lf 4362543153) (lf 958565) (lf 3359083)) (node (lf 1400995) (lf 6241755211) (lf 68727060930605) (lf 119856968712216))) (node (node (node (lf 13745036271623) (lf 119858981978166) (lf 13745036271623) (lf 13745036271623)) (lf 1071952929991475342) (lf 119311441649815) (lf 136905574121656)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 66524279136281) (lf 68725987057749) (lf 3178821)) (node (lf 10805813403) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3424627)) (node (lf 100617059377319) (lf 183623811121166) (lf 16040943791) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 15369502784) (lf 10403045515) (lf 10403045515)) (lf 106114751783057) (lf 66526426882121) (lf 1958111)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 15101321435) (lf 3490127)) (node (lf 18144022437905) (lf 127008023060679) (lf 136905372803241) (lf 3391869)) (node (lf 11879653543) (lf 123709085556881) (lf 1085498367919390896) (lf 15033171998))) (node (node (node (lf 17043571204103) (lf 16241942642) (lf 17043571204103) (lf 17043571204103)) (lf 16308953267) (lf 136903762043081) (lf 3490065)) (node (lf 48929945346069) (lf 1482909) (lf 123709622460577) (lf 3318163)) (node (lf 88521223381137) (lf 15638143177) (lf 130307900137643) (lf 123154966773776)) (node (lf 129204227498123) (lf 63227757748243) (lf 133605831098546) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633859947400709554314) (lf 133605361377491) (lf 68727329415253)) (node (node (lf 2080497671) (lf 15369683030) (lf 2080497671) (lf 2080497671)) (lf 11363716797751741530132) (lf 136904298930377) (lf 3277083)) (node (lf 84628054252200188107210772) (lf 12953493661) (lf 1013430876934635680) (lf 3490145)) (node (lf 106113677861009) (lf 7181393995) (lf 8781713157805590528170) (lf 133050571571216))) (node (node (node (lf 79187223900077411688054791) (lf 15369355310) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3154436111) (lf 14832803989) (lf 2039929)) (node (node (lf 114909770817679) (lf 128657893703776) (lf 114909770817679) (lf 114909770817679)) (lf 100617327796375) (lf 122610245001371) (lf 3309867)) (node (lf 10537361547) (lf 12953460897) (lf 1892455) (lf 3309933)) (node (lf 1417379) (lf 14832738507) (lf 139104127639757) (lf 133051108442136))) (node (node (node (lf 900803498022609030) (lf 128655075131446) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695672337) (lf 999917878962176198) (lf 68727329366109)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 106115288719541) (lf 123709890978005) (lf 3211591)) (node (lf 2214846487) (lf 1876173) (lf 62129454243913) (lf 3252619)) (node (lf 127004935774343) (lf 6510223433) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 136352327729216) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 66526963769417) (lf 3326211)) (node (lf 118207768879251) (lf 7084382990303170461848) (lf 53332287299617) (lf 3424599)) (node (lf 53330676293663) (lf 1646665) (lf 9150634525732254580904) (lf 3539325)) (node (lf 11879653513) (lf 132506252353681) (lf 1666395641519816754) (lf 16107044894)))) (node (node (node (node (lf 1597575) (lf 16241680498) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 8929188018558074372242) (lf 112434676543674628493180980)) (node (node (lf 79174434898054) (lf 138552827412566) (lf 79174434898054) (lf 79174434898054)) (lf 16443154611) (lf 9150593986187843240136) (lf 3359007)) (node (lf 7969822186296669536392) (lf 532535) (lf 133606435250403) (lf 3359079)) (node (lf 1008894837687255184) (lf 129207314784459) (lf 1941613) (lf 10200793112))) (node (node (node (lf 10134610055) (lf 133052584837166) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 1540279456911474710) (lf 1693419988130136120)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 828762948696850582) (lf 990912328639266970) (lf 3522869)) (node (lf 981870491076804746) (lf 680003) (lf 1612345848116068390) (lf 3441009)) (node (lf 1876137) (lf 15906611405) (lf 8855504637150434525356) (lf 10940022812))) (node (node (node (lf 2885787659) (lf 138550679928886) (lf 2885787659) (lf 2885787659)) (lf 91880723694654925561987088) (lf 999917328870719638) (lf 208915598770268)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719513) (lf 139103053766861) (lf 3244363)) (node (lf 2080563215) (lf 5839069255) (lf 66528037642281) (lf 3449251)) (node (lf 127005875298439) (lf 6510223377) (lf 132507192107217) (lf 11677319198))) (node (node (node (lf 42333143965709) (lf 15033983072) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607889) (lf 103971162662587912732344344) (lf 3514795)) (node (lf 118209782145159) (lf 1400987) (lf 1585320401054597152) (lf 3211609)) (node (lf 35736342732817) (lf 99135754527527676485877768) (lf 1630362445917470762) (lf 9663922192)) (node (lf 8560118009301034123400) (lf 1080987069898621072) (lf 134706483716275) (lf 11677319203)))) (node (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 6241853525) (lf 139104664576213)) (node (node (lf 26939175854093) (lf 126458467762266) (lf 26939175854093) (lf 26939175854093)) (lf 2007221) (lf 1794139) (lf 3522847)) (node (lf 17044376608787) (lf 450591) (lf 827491) (lf 3506535)) (node (lf 352291) (lf 981896882577490058) (lf 68726792478797) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 1071953480082866342) (lf 119311441748167) (lf 136905641107641)) (node (node (lf 5570224147) (lf 16108003440) (lf 5570224147) (lf 5570224147)) (lf 31339772813337) (lf 53332555816989) (lf 3473729)) (node (lf 10478164982626875818004) (lf 1728707) (lf 131407143526567) (lf 3539313)) (node (lf 1026919682631073954) (lf 5436432455) (lf 16175194343) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 106114751783081) (lf 53332287348809) (lf 16980549853)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297241) (lf 123709890863261) (lf 3408207)) (node (lf 18144022470673) (lf 5839052807) (lf 132506789404841) (lf 3187075)) (node (lf 1384489) (lf 62127843385361) (lf 1085498367919587536) (lf 1597470))) (node (node (node (lf 1171471) (lf 15705071722) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 123709622509769) (lf 3293453)) (node (lf 963870386017198214) (lf 1581229) (lf 123710025113761) (lf 3473755)) (node (lf 53328528744465) (lf 13490512009) (lf 131407546245323) (lf 105562780467216)) (node (lf 129204361732267) (lf 47834460741651) (lf 134156727894194) (lf 12885426211)))) (node (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (lf 1941677) (lf 14295916693) (lf 136905641074869)) (node (node (lf 44531361882121) (lf 136354072559706) (lf 44531361882121) (lf 44531361882121)) (lf 30239992635415) (lf 1558296054712582170) (lf 3309861)) (node (lf 50029725442059) (lf 4362477601) (lf 1876195) (lf 3391851)) (node (lf 1466531) (lf 5167996941) (lf 110016382146554406048989228) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 123157516910646) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 122609976631495) (lf 136905573990584)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 66524816023605) (lf 68725987057741) (lf 3195205)) (node (lf 14832345237) (lf 1745091) (lf 1071984270166769830) (lf 3473779)) (node (lf 96218610196615) (lf 183623408467982) (lf 16040911023) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 126456722931776) (lf 11476787339) (lf 11476787339)) (lf 132504104607919) (lf 66526426882073) (lf 1949918)) (node (lf 47830836371475) (lf 106115288604825) (lf 15101321431) (lf 3539279)) (node (lf 35736342749209) (lf 127007083520135) (lf 132506789159081) (lf 3416479)) (node (lf 12416524455) (lf 132505178579089) (lf 1085498367650955440) (lf 827422))) (node (node (node (lf 1140973575) (lf 16644595832) (lf 1140973575) (lf 1140973575)) (lf 133602945163411) (lf 136903762043033) (lf 3522833)) (node (lf 31338296188951) (lf 2072757) (lf 1013431976714764496) (lf 3375457)) (node (lf 106113677893785) (lf 14564270217) (lf 131407411962059) (lf 15369109520)) (node (lf 11745452171) (lf 102158438020455122562727954) (lf 2007157) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 133605092909203) (lf 68727329415221)) (node (node (lf 3154370575) (lf 126458199326806) (lf 3154370575) (lf 3154370575)) (lf 12416622771) (lf 123709622395033) (lf 3391773)) (node (lf 84628054252200188107210760) (lf 12953428125) (lf 1859683) (lf 3514795)) (node (lf 123705863905425) (lf 6107521035) (lf 1071986469458493610) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 126455514972206) (lf 9597689991) (lf 9597689991)) (lf 97318524510375) (lf 16443416725) (lf 66528306077785)) (node (node (lf 114910844559497) (lf 131956428636256) (lf 114910844559497) (lf 114910844559497)) (lf 828762948696850582) (lf 999920078253867210) (lf 3326251)) (node (lf 14698127515) (lf 106115221553312) (lf 57731273482311) (lf 3285391)) (node (lf 1482915) (lf 15906480331) (lf 139104127639725) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446953) (lf 999917878962176150) (lf 1711436585663037532)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 101717107974297) (lf 123709890977997) (lf 3375433)) (node (lf 2214846479) (lf 1876181) (lf 62129454243881) (lf 3375481)) (node (lf 100617059360903) (lf 7583965257) (lf 1657386792527921200) (lf 138548935098396))) (node (node (node (lf 7453250302387237781643) (lf 138551351017536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751733905) (lf 53332287234073) (lf 3350935)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 1585320401323098192) (lf 3473751)) (node (lf 18143888220177) (lf 5436416071) (lf 9150666052578913616040) (lf 3383707)) (node (lf 15637815465) (lf 1008921229187940496) (lf 1666395641519685682) (lf 16241279006)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 8929206032956583854226) (lf 139104933028083)) (node (node (lf 95667176464522) (lf 123159932829786) (lf 95667176464522) (lf 95667176464522)) (lf 1515701) (lf 8265118743802991411352) (lf 3408159)) (node (lf 7969822190145161576584) (lf 532527) (lf 8634112179769926238370) (lf 3408231)) (node (lf 1008911880453062808) (lf 120410282221707) (lf 68727060930667) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 136351119769646) (lf 11208351879) (lf 11208351879)) (lf 131403384971431) (lf 1540279456911376406) (lf 1693419987324829752)) (node (node (lf 7674638256168252833928) (lf 15436914790) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352037526) (lf 999919527894007962) (lf 3350935)) (node (lf 1286173) (lf 811075) (lf 1612345298024710182) (lf 3457393)) (node (lf 1482925) (lf 14832738445) (lf 9298226494919463764140) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 12885450816) (lf 1812062219) (lf 1812062219)) (lf 106114751783085) (lf 1777753) (lf 1711436585663037532)) (node (node (lf 46731190542357) (lf 138554169589866) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184567) (lf 139103322218709) (lf 3293515)) (node (lf 10551681742394114621454) (lf 6912811079) (lf 108807751456828358694338600) (lf 3473785)) (node (lf 6715398561535624495238) (lf 7583965201) (lf 132507192074449) (lf 12214255646))) (node (node (node (lf 9887797121270329483274) (lf 1876163) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8855234388183685070992) (lf 123709622509781) (lf 3547567)) (node (lf 819738705199775878) (lf 12013887643) (lf 12986944727638820388896) (lf 3359067)) (node (lf 53328528777233) (lf 14027399367) (lf 1630362445917274154) (lf 10939924496)) (node (lf 1400875) (lf 1728595) (lf 134706483585203) (lf 11678277678)))) (node (node (node (node (lf 1597587) (lf 105564793733166) (lf 1597587) (lf 1597587)) (lf 1450157) (lf 14564368595) (lf 139104664576181)) (node (node (lf 26939175854089) (lf 128657491050586) (lf 26939175854089) (lf 26939175854089)) (lf 1499191) (lf 51133398278219) (lf 3178789)) (node (lf 17044376608779) (lf 385055) (lf 860261) (lf 3211625)) (node (lf 811043) (lf 1053954476615417994) (lf 68726792478765) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (lf 1071953480082866318) (lf 119311441748119) (lf 136904835801273)) (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 66524816023607) (lf 68725718605901) (lf 3522881)) (node (lf 10478164982626875817996) (lf 1859779) (lf 1071984270166999238) (lf 3359091)) (node (lf 1368103) (lf 183623811153990) (lf 16175194287) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 123158187999296) (lf 9597722763) (lf 9597722763)) (lf 97318524493969) (lf 66526963769431) (lf 16980484317)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703129) (lf 8265136760400524181660) (lf 3440975)) (node (lf 35736342749213) (lf 6912794631) (lf 136904835915977) (lf 3219847)) (node (lf 3825606697) (lf 62128917192721) (lf 1085498367919587504) (lf 14362001438))) (node (node (node (lf 17043571204107) (lf 16107724912) (lf 17043571204107) (lf 17043571204107)) (lf 16308936883) (lf 136904298930391) (lf 3326221)) (node (lf 963870385950048390) (lf 1581213) (lf 123709890961617) (lf 3490139)) (node (lf 53330676293657) (lf 14564335817) (lf 130307900334283) (lf 13087408144)) (node (lf 11611234443) (lf 63228026216531) (lf 134156727763122) (lf 12886237248)))) (node (node (node (node (lf 4764852231) (lf 119858445107246) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 14832836821) (lf 9298276040563618513076)) (node (node (lf 44533509398541) (lf 138553095848026) (lf 44533509398541) (lf 44533509398541)) (lf 101717107957927) (lf 1558295504352788506) (lf 3326245)) (node (lf 50029859659795) (lf 1441187618644951072) (lf 1908965) (lf 3441003)) (node (lf 1859747) (lf 6241787981) (lf 139104396091627) (lf 15369175064))) (node (node (node (lf 40133852274697) (lf 12214640694) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 122609976631447) (lf 136904768684216)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 66524279119897) (lf 68725987057693) (lf 3227973)) (node (lf 14832345229) (lf 1679561) (lf 1071983720075411622) (lf 3506547)) (node (lf 127005338443943) (lf 1712209) (lf 1080995317913796782) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 128655746220096) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 66526963769429) (lf 3162371)) (node (lf 47830836371463) (lf 136902151184553) (lf 14967070935) (lf 3342675)) (node (lf 53328528793625) (lf 127008023044231) (lf 136904835670185) (lf 3441021)) (node (lf 11342766217) (lf 132506252353737) (lf 1085497268139327664) (lf 1875998))) (node (node (node (lf 2080514063) (lf 16912449603) (lf 2080514063) (lf 2080514063)) (lf 16308920467) (lf 136904298930389) (lf 3490073)) (node (lf 48932092846089) (lf 1417373) (lf 1013431976714764448) (lf 3408225)) (node (lf 106113677893777) (lf 1663051) (lf 131407411962027) (lf 126453501706256)) (node (lf 15772016811) (lf 120410953392339) (lf 68727597867123) (lf 15033720928))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 133605361344659) (lf 68727597867093)) (node (node (lf 96216999387275) (lf 133055269191766) (lf 96216999387275) (lf 96216999387275)) (lf 1482931) (lf 136904298930329) (lf 3490077)) (node (lf 119307817394327) (lf 16980123821) (lf 63229100089443) (lf 3162467)) (node (lf 123708011454617) (lf 7181262859) (lf 1062978719843958954) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 128654538260526) (lf 11208302727) (lf 11208302727)) (lf 97318524510351) (lf 1761367) (lf 1693419988130267224)) (node (node (lf 6493974569610265067656) (lf 133055940280416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101167352135846) (lf 999920078253867162) (lf 3211569)) (node (lf 14698111123) (lf 581699) (lf 1612345848116297798) (lf 3375473)) (node (lf 1417385) (lf 14832771277) (lf 130307900154029) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695639569) (lf 972895731106496662) (lf 208915598835820)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 136901614297269) (lf 139103322218715) (lf 3457353)) (node (lf 2080595991) (lf 1026937276964864194) (lf 66527500755017) (lf 3408249)) (node (lf 127005875364007) (lf 5436416017) (lf 1657386792527724592) (lf 286750))) (node (node (node (lf 15944059559947) (lf 14630469699) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607913) (lf 66526963769369) (lf 3449251)) (node (lf 118209782161559) (lf 1466539) (lf 1585320401323098144) (lf 3490135)) (node (lf 35736342732825) (lf 7047028807) (lf 1925227) (lf 83572547584016)) (node (lf 12416524425) (lf 1080978823225868432) (lf 1666395090623021106) (lf 16643981342)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 1417387) (lf 1744981) (lf 136905641320661)) (node (node (lf 95667176464518) (lf 14630559834) (lf 95667176464518) (lf 95667176464518)) (lf 16443187381) (lf 9150562459341049888920) (lf 3440927)) (node (lf 7969822190145161560200) (lf 532511) (lf 8929260084949279064226) (lf 3424615)) (node (lf 1008911880453062800) (lf 129206375243915) (lf 62129722712141) (lf 95667712540696))) (node (node (node (lf 13355835527) (lf 138550143057966) (lf 13355835527) (lf 13355835527)) (lf 131403384938639) (lf 1540278906820018198) (lf 136905641238745)) (node (node (lf 1204243) (lf 15704342629) (lf 1204243) (lf 1204243)) (lf 100617260679318) (lf 1810525) (lf 3375425)) (node (lf 15944730714125) (lf 1630403) (lf 128108608643239) (lf 3482023)) (node (lf 1876141) (lf 15906480269) (lf 9298240007367613317292) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 13087801408) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 53332287348821) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107875993) (lf 123709890928797) (lf 3342667)) (node (lf 1318945) (lf 56630687899719) (lf 136905372803303) (lf 3506553)) (node (lf 8486322024707362447522) (lf 62127843418129) (lf 132507057856721) (lf 12885426206))) (node (node (node (lf 86321394720907) (lf 15436636262) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 136903762043093) (lf 3383707)) (node (lf 963853893275631750) (lf 11946770586) (lf 123710025212113) (lf 3391835)) (node (lf 53330676293661) (lf 14564270279) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 10994466657705893576714) (lf 50033618231379) (lf 133605898215603) (lf 12214255651)))) (node (node (node (node (lf 873787397950750854) (lf 11677491246) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906250925) (lf 14832804051) (lf 134706483601589)) (node (node (lf 26940249612303) (lf 131956025983066) (lf 26940249612303) (lf 26940249612303)) (lf 3825655847) (lf 1558296054712647754) (lf 3195173)) (node (lf 50029859676187) (lf 1581121) (lf 893029) (lf 3309929)) (node (lf 1368227) (lf 1679437) (lf 68727060930637) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1071953480082833550) (lf 122610110881943) (lf 136905574121688)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 31339772715033) (lf 68725718605853) (lf 3547567)) (node (lf 10478164982626875768844) (lf 696397) (lf 1071984270166999206) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 183623811153934) (lf 16040943847) (lf 123155772080156))) (node (node (node (lf 11476770955) (lf 12885729344) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 53332287348761) (lf 139104597410012)) (node (node (lf 30238247673863) (lf 138554706460786) (lf 30238247673863) (lf 30238247673863)) (lf 136902151184565) (lf 9298154428528259072156) (lf 3457359)) (node (lf 53328528793629) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3375485)) (node (lf 7046832169) (lf 132506252353741) (lf 8892402629997261095088) (lf 14630469662))) (node (node (node (lf 1140973579) (lf 16241279043) (lf 1140973579) (lf 1140973579)) (lf 12282388627) (lf 123709622509721) (lf 3375377)) (node (lf 1253401) (lf 2072769) (lf 123709890896033) (lf 3539291)) (node (lf 53330676293649) (lf 15638077641) (lf 130307900334251) (lf 119856431841296)) (node (lf 15772000427) (lf 50033618214931) (lf 1099011914909499570) (lf 1597603)))) (node (node (node (node (lf 2617434119) (lf 123156980039726) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 16443449557) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072140) (lf 15369764960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107957911) (lf 121510733439179) (lf 3309863)) (node (lf 10404368998033136959498) (lf 12953526449) (lf 1941733) (lf 3457387)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 132507057873101) (lf 128653061865496))) (node (node (node (lf 92918464454791) (lf 15369420854) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 118211661586583) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 66524816023577) (lf 68725718556701) (lf 3293509)) (node (lf 8117288054694580748428) (lf 1745097) (lf 1908841) (lf 3539315)) (node (lf 100616656707719) (lf 6510223437) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (lf 106114751766673) (lf 53332287332377) (lf 3260675)) (node (lf 47832447049751) (lf 136902151184537) (lf 123160269373654) (lf 3359063)) (node (lf 35736342749201) (lf 963880284776317062) (lf 9150666052579048063176) (lf 3473789)) (node (lf 15637749927) (lf 123709085524113) (lf 1990771) (lf 15435874334))) (node (node (node (lf 3154255887) (lf 16913031292) (lf 3154255887) (lf 3154255887)) (lf 8929043885775664726162) (lf 123709622493337) (lf 3522841)) (node (lf 84626873552489231146975240) (lf 2072749) (lf 1013431976714698912) (lf 3440993)) (node (lf 123705863938193) (lf 6107537483) (lf 1071986469458690250) (lf 128652524994576)) (node (lf 129204361715851) (lf 133605092925651) (lf 66528306159701) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236e11f82491029 0x236c3b7823d0ee5 0x236e1e483b4847b 0x172246ec375068d) (w 0x1d9438548df847a 0x1a2e3b2868a91c3 0x234445284670f41 0x1ad633686b491c7)) (q (w 0x2396387874b0d1d 0x1caa473c74b0e91 0x23ae3a488e98e96 0x204a476c50b0a69) (w 0x1bfa477c30d0616 0x13ac478c7490e96 0x23d62a0862691e7 0x1d12345c68b0df5))) (q (q (w 0x1d9437d48f78eca 0x23ee470874491f3 0x23f62a088f50a4e 0x159247fc6690e21) (w 0xe8446e490183be 0x24163b287269207 0x19e2336c66d0d25 0x7f411c46798e0a)) (q (w 0x3940e282ac8d27 0x24260fe87ca920f 0x13aa485c1b5055d 0x1f3a486c3d502e6) (w 0x237a487c8310626 0x57c3bc48df8a82 0x9f400b415f82c6 0xa3c31049118336)))) (q (q (q (w 0x2456482870a9227 0x150431688eb0b89 0x1742c248eb8b1a 0x131c4324917846a) (w 0x240a48cc85310aa 0x129c27e84ff082a 0x14da48dc4d90952 0xbd4432491d838e)) (q (w 0x248616a81b2923f 0x1bf248fc301123d 0x13a4491c7590eb6 0x249e3378756924b) (w 0x1b5a494c7050e05 0x121c31f492b8e5e 0x147429088b705be 0x24b613383248c7f))) (q (q (w 0x13a2497c7050db1 0x5a345c14d0d16 0x1bb2498c1210246 0x24d637d89338eca) (w 0x1fee43487fb002d 0x5a434c9330ead 0x5a49bc81110fe 0x5a3fac84f0fea)) (q (w 0x1b023fec7fd10d6 0x21ae34e83390cca 0x134626884cd068d 0x8ca490c2db1241) (w 0x1ffc00b4939838e 0xcc419984a48fff 0x24f63a586e29277 0x2506216893f8d1e))))) (q (q (q (q (w 0x1d144a1c7650dbd 0x18ac4a3c42d128b 0x20d43f880169293 0x253649e86d49297) (w 0x21224a7c3b9085a 0x254641d883708aa 0x1d624a9c9430df5 0x77c0d949558eb6)) (q (w 0x19ac38184e892af 0xbc412981b28cd7 0x20fc3f8881312b3 0x256440d47f1842a) (w 0x256610a88830ff2 0x2044417824d0365 0x25040a6495b9176 0x256c129882e9283))) (q (q (w 0x220c3fc81b292b7 0x220e35c83388ff3 0x204645d88110365 0x204c4aec3130f95) (w 0xc5418887cc92bf 0x1a724b1c95f12c3 0x10b2332c19f0cca 0xc2c3e6469d8dbe)) (q (w 0x259e26d865a92cb 0x18f4290861112ad 0x17ca4abc1970c76 0x7f411949698a42) (w 0xcbc199844a92d7 0x25be188881492db 0x10b24b8c1fd0b09 0x248c2764973927a)))) (q (q (q (w 0x25de49386d092eb 0x1b424bcc50b0b01 0x25f637d897b8eca 0x1d6c377497f8772) (w 0x12644c1c6e11303 0x261e4958690930b 0x10b429588ff0dc9 0xa4c0f281b29313)) (q (w 0x262e10a863b0c7a 0xa9a4c6c4750c79 0x18fc4c581970336 0x61c1928623090e) (w 0x4ec067463f8596 0x4ee05b82910846 0xee24c5c74b0da9 0x253c3ea498f929a))) (q (q (w 0x71c2dd853a9323 0x26560e382389327 0x1f2a4cbc3f510c1 0x20524ccc7cf061a) (w 0x26664cc830f062a 0x266e19783350a79 0x5a4cec5410a55 0x21424cfc7ed1032)) (q (w 0x141c3f049a1929e 0xa2406749a38fca 0x1edc08b888c8513 0x146c29085f0934b) (w 0x26a60cb81d0934f 0x158a4d5c1df0bb5 0x26b62ec85d506ee 0x26be0dc8253046d)))))) (q (q (q (q (q (w 0x26c628e85210c71 0x3844d9c2770551 0xdd41bc85da936b 0x26e6334872c936f) (w 0x26ee40d84551059 0x1edc45584b71119 0x83c10d8584937b 0x147c1d485ae937f)) (q (w 0x1c663b287189383 0x1d2c39c49c38e8a 0x27163b287348e73 0x1c9a0e7c1db039d) (w 0x249c39a49c7938a 0x18b24e4c649124f 0x199c3ae49cb8e8a 0x16b2333c7490c92))) (q (q (w 0x25543a349cd8a3e 0x19763a9865c939f 0x27460cf80030d2a 0x1cda4e9c5fd0fcd) (w 0x27143a249d58eb6 0x1d6c38649d78bc6 0x274c3f447378e6e 0x27664aa872893a7)) (q (w 0x20524edc5fb0c8d 0x143a15ac813056a 0x1912287c19d0a36 0x1842c449dd897a) (w 0x1742c449df80be 0x241436849e180b6 0x1cb433486b2920b 0x278e09384a68cd3)))) (q (q (q (w 0x8d24f2c72f0e3d 0x1c6a4f3c20f042a 0x1064205471b8eb6 0xcc419984ac93d3) (w 0x1b263a986c893d7 0x192a4f6c5db10bd 0x7b417749ef8b1a 0x27ce4a1872693e3)) (q (w 0x171a4fac4030959 0x1d2c38749f78b1a 0x27ee262834693f3 0x27f601880350895) (w 0x218a4ffc63d10c5 0x28062fd85fd0c6e 0x158a47bc8f70da1 0x280e2e985d903ca))) (q (q (w 0x281620f837b068d 0x11ce2368473068d 0xac415c82ad1061 0x28262418346940f) (w 0x1782505c1a705c9 0x14a239ac66f0e6a 0xa3c30f4a0d91f6 0x1b82507c6370c7a)) (q (w 0x116c3154a118eb6 0x27264e485e49427 0x158250ac63b10c5 0x285e31b863b03d2) (w 0x270250cc1e50c79 0x76c4d44a1b8436 0x287e1578a1d8552 0x1e363ca878d002d))))) (q (q (q (q (w 0x9b43cac28d0649 0x192a510c1a9035a 0x1ae2337c66f0eae 0x197619c80030cba) (w 0x334064803d0072 0x288e0b28103020a 0x28962dd85b90a19 0x194c513c2930c41)) (q (w 0x6860d080169453 0xaba515c3dd068d 0xe9c27e4a2d84f2 0xd042478a2f8a02) (w 0x16ac32b4a31867a 0xbba519c347083e 0x7441534a3584f2 0x67a51bc1a90586))) (q (q (w 0x854192486b90d6 0x13fc1ba84fc9473 0xd1c20f865686eb 0x143251dc3d70b96) (w 0xdbc1af450d8a36 0x28fe1ea84ea947b 0x6ca520c7050e61 0xabc14681f703b6)) (q (w 0x290e13c82ef0552 0x18ea522c4210be1 0x25e2523c63703d2 0x3ac00b49798b6e) (w 0xe8c2534a4981d2 0x9e42fc4a4b895a 0x293e3ad868c949b 0x29460c483d909fd)))) (q (q (q (w 0xee01d82c10209 0x294e1bf83850cb9 0xe5252ac50b0be1 0x295e25384a500c2) (w 0x195c146821b0365 0xf9a52cc63b148e 0xcfc27d84fd02fe 0xeac2d64a5b8682)) (q (w 0x297633786ec8b5b 0x15a252fc2670ba9 0xdcc0234a618b1a 0x153c2ed40478052) (w 0x254c2754a638cb2 0x293c3774a65885a 0x293e1f7865c8ddf 0x299e216842901b6))) (q (q (w 0x6da527c3f7149d 0x29a629685270a8a 0x1cbc37981470931 0x1be434f8a690e22) (w 0xc52986610826 0xd4406e8a4f14ce 0xd1a06ec37f070a 0x2822209c48508fe)) (q (w 0xf5c5154a0988fa 0xe0c08b849a9457 0x174c10b85ac94cf 0x1cbc3794a698bb6) (w 0x23cc316471f8e3e 0x126a479c54108ce 0x24d42734a6b8962 0x29043814a6d8932))))))) (q (q (q (q (q (q (w 0x29be13c85f29483 0x13a2538c3c90b8d 0x19442d74a738792 0x7340d381d90bb6) (w 0x16943104a758cb2 0xa740d9863d14ef 0x17e41458a750382 0xdb420485370be2)) (q (w 0xd7c51e833f06e2 0x29d628586590b02 0x6cc53cc5a10ac9 0x29e253dc6170c1e) (w 0x9cc14e81b30c76 0x29ec2f885f3082a 0x290a53cc1df068e 0x208c3f68409087a))) (q (q (w 0x29dc0d94a7d9032 0x29f42f885f90516 0x73453c833f0aaa 0x1fb429a853d03be) (w 0x142c32c88191046 0x29e617a899894ef 0x29fe08b8a7d8f5a 0x1d5c3b286ed14d6)) (q (w 0x184c41784b10c8a 0x17c440f83470bf6 0x10ec26d83590f96 0x162c40e8a7714ea) (w 0xdf41c8838f00c2 0x208c3f685890b02 0x3428586591032 0x13ac4be83b494d7)))) (q (q (q (w 0xf342ed882894eb 0x6ca53bc659077a 0x285c1428a818b42 0x6ca541c63b148e) (w 0x17d2542c81505ba 0x2a0e307846f1506 0x2a0a543c15d0f95 0x28d252ac60f14aa)) (q (w 0x11c42234a838402 0x257a238c78f01ce 0x154c29b4a899506 0x6cc2d781c11517) (w 0x17c40fc86170c26 0x208c3f6850b14d6 0x17d2546c6590682 0x119c2734a8f84f2))) (q (q (w 0x1d84382878f0e06 0x111c417864901ce 0x12cc2fd841f0c26 0x24c413c87ad0bea) (w 0x137440e88190fda 0x11c2548c4db103e 0xd845448a91150e 0x136c40f8a55105a)) (q (w 0x2a3440c88230fda 0x1424293447192be 0x4a426f4a558e12 0x61c0774a8789c2) (w 0x99c16483250552 0x26fc18485af0366 0x9e42fa86170c26 0x207c32c83411262))))) (q (q (q (q (w 0x206441187ed150e 0x257c2388a89001a 0x11c40308a8888e3 0x17e42bb82ee88e3) (w 0x24442fc4a879222 0x2a1e40c8a869513 0x9ec54380bd143d 0x2a24285895d1026)) (q (w 0x1fb440c8471002e 0x1a763b2869c88e3 0x183c543ca8f12bd 0xbbc53c812a9513) (w 0x1452682790aee 0xb3c1564a8d800e 0x2a342384a91837e 0xc4c4094a8d89ba))) (q (q (w 0x2a363e58a8d1527 0x6fc30b89bf0365 0x2a5613c8a2d0bea 0x1e3a360c6c10671) (w 0x3ec0a78a978212 0x18ac273842d0562 0x1d6c3a386fd0dc2 0x20bc25886450eb2)) (q (w 0x17ec20f8613084a 0x1d64508842c9533 0x12c454c864501a2 0x28462fd8613105e) (w 0x1d9454cc7570c8d 0x184c216882f0dbe 0x2a542fa80d10bf6 0x162c41187ed04f2)))) (q (q (q (w 0x1e3c0728a949537 0x208c3f68a9b08b6 0x206c1a887cb1526 0x1964544882d151a) (w 0xe4a544c82508e2 0x1eb2546c3411032 0x2a6e25e8a9585ea 0x1d5c315864d056a)) (q (w 0x10b436f87650e8a 0x26ec526881301be 0x206c40f87cb06a2 0x20bc54684dd09b2) (w 0x17ec3078613105a 0x209454485750be2 0x37e23880050b16 0x6cc2d781c31515))) (q (q (w 0xad601a85368387 0x70c0d38a7b0a6a 0x142c2f886170c26 0x196423880df0682) (w 0x285a06fc8230fda 0x18b2238ca471502 0x19362a0852711f6 0x196a47dc5cf0c6d)) (q (w 0x2a062f88a7b8ae2 0x2a262e189150a4d 0x1b9a546c5410792 0x8044884a9d8e0a) (w 0x2a8625b87ac953f 0x13ec27e818507cd 0x61c4cc4aa38b62 0x2a9e4908324954b)))))) (q (q (q (q (q (w 0x2052554c3610885 0x1f2a555c8ef05ee 0xcc2224aad822e 0x17ac5264aaf8886) (w 0x29ee53d85f89563 0x37c54080df1562 0x1cbc37240df92be 0x29042724a81885a)) (q (w 0xf24559c5c31563 0x2ade4778814956b 0x2ae63a4874b0de1 0xf2446d89050b85) (w 0x14fc226863c9577 0xb741e485c309ca 0x2aa255ec8ef102a 0x2ac3b74aa9955e))) (q (q (w 0x1cc04b814f0476 0x2ae168863c812f 0x18e414288ef1509 0x285c2268ab30a7e) (w 0x2a1641488230fda 0x18e4226853f1565 0x257a55fca1705a2 0x2b411e4ac184f2)) (q (w 0x18f40d981e705ba 0x150411d882d0c22 0x171c0a7844d0a7e 0xf2427484e50b86) (w 0x1d643ad86fd0e52 0x2b042fa85fb0c8a 0xea42c587ed0962 0x209441483af0b4e)))) (q (q (q (w 0xd1c2d1882f0b3e 0x79e411881901be 0x13ea11ec475142d 0xc44d44ac388ea) (w 0x2b1e15382a9158b 0x1c4253dcac114f5 0x344296844d1502 0xa9c15481b512ae)) (q (w 0x2a0630881b305a2 0xa9c15481a91589 0x204c54089130c42 0x17d42fc85050626) (w 0x1f2c40d83511582 0x79c40f8a7b09b6 0x20942d185a70fda 0x208c40c80df068e))) (q (q (w 0x17e4176858883cf 0x2b2629f8a8894f7 0x2b042fa8a811525 0x29ec2828a8d105a) (w 0x206c40f87cb06a2 0x12ac32c84dd09b2 0x1fb40f3881d094a 0x169c1d583a50b16)) (q (w 0xd1c2cf88251052 0x79e411881901be 0x29ee29b8035153d 0x6cc31085570a6a) (w 0x17c42fc85890516 0x169c0f3850b0b6e 0x37c1a383a50b46 0x37e40c88230fda))))) (q (q (q (q (w 0x2af20f3c5ed1509 0x1d643ad86fd0e52 0x17ec30886450366 0x17ca542c8230fda) (w 0x2a1432d857103ce 0x20a406f858b0792 0x9cc55f81b283cf 0x11342724a858bda)) (q (w 0x1d6c15389570dfa 0x19140d9875905a2 0x2a142f985fb0c22 0x208c3f685710792) (w 0x2a1641480df0b16 0x196a55ec93509d1 0x20bc25881e7150a 0x285a0f3c5a30b4e))) (q (q (w 0xd1c20a8a858832 0x37c40c882303ce 0x13a40a087ca83cf 0x1cbc37987010932) (w 0x12c41e485c30e5a 0xfb42c585a3105e 0x79c416854101be 0x2afe4128829103e)) (q (w 0xd442e189f30851 0x3ec54b49f38792 0x206c4dd89f281f7 0x150455f834707fe) (w 0x208c41481e7105a 0x37c1f6858b1032 0x2ada0f3c81f104a 0x18ec23882d7058e)))) (q (q (q (w 0x2afe4118a978fda 0xd44214866f0dbd 0x206c55f866f9376 0x12c41ff84150832) (w 0x16742cf882f068e 0x162c40c882303ce 0x207c41280df07da 0x26ec2a089f283cf)) (q (w 0xd4421449f3905a 0x171c04b83b8957f 0x1bec39386d509d6 0x1b7c37187650e96) (w 0x2b2204bc3c90852 0xb84384863d0a12 0x184435f81b30df2 0x113c50b878f0672))) (q (q (w 0x1134229c45308ae 0x205c1e48351012e 0x208c41087ed0fd6 0xfb42c585670bbe) (w 0x169c414882501be 0xea41d7859f072e 0x208c40c8401068e 0x79c40e84031036)) (q (w 0x20a44f9881f01be 0x100440d83470b3e 0x207c0f3881d0806 0xfb42c588191046) (w 0x13ea0f3c82501be 0x2b261a383ab0752 0x17ca565c3ff08ea 0x1d5c4af827913b6)))))))) (q (q (q (q (q (q (q (w 0x113421486df0eca 0xeac1d4882f09f6 0x206c1f6858b0b46 0x282454249db8ae2) (w 0xd444ed4a85868e 0x2b2c542865b1036 0x208c40c80df03ce 0x23ec27d49db904a)) (q (w 0xd1c5048419082e 0x206441189db0b3e 0x289a47dc1e701be 0x2b042f949db9046) (w 0x276e1a089db144f 0x1ae22b8c5a30ae2 0x1ae619c87070ea6 0x149c1e286070a12))) (q (q (w 0x1d1438985c311ea 0x1b9c3b287050e4e 0xd442a084290dbe 0x23ec2b8865a8e0f) (w 0x105420b84fa8ae3 0x15c44118819068e 0x1ae20f3c0df03ce 0x10a41bf850908b2)) (q (w 0x1b441a883b51512 0x1c9c39787650dca 0x79c1de85c30e5a 0x10041ff881d1036) (w 0x15042b88347081e 0x20843f588171052 0x159c2ef88191046 0x20b406f83ed0b16)))) (q (q (q (w 0x196a0f3c82511f6 0x79e0f385718b62 0x23ee27481410931 0x1d6c3b286fd0dda) (w 0x23ea565c7590eae 0x1cb439786f30e02 0x285c41685410b86 0x12c456586450bf6)) (q (w 0xd1c1e485a3105e 0xffc21887cb103a 0x162c40c882309ba 0x79c41280df07da) (w 0x290c409472d9052 0x1f2c41187ed0626 0x55c09f87ac91f7 0x114c4dd413f829e))) (q (q (w 0xf241a88097089a 0xe5c1d485a7075e 0x20843f687eb102e 0x162c2b385df1046) (w 0x20a441280df07da 0x2662229c72d1036 0x285c4f94a4385ee 0x114c1a384150832)) (q (w 0x2064411872d1036 0x209406f83ed0b16 0x150429344539052 0x30406288fa8e5b) (w 0x20641a089f38812 0x207c26d84d901be 0x170a565c1e708a6 0x10a41e086e311d2))))) (q (q (q (q (w 0x1b8e2a083510e0e 0x29dc28181850edd 0xdf41da4185877a 0x14143b285890da2) (w 0x6142e18a890e4e 0x84c371845b0f1e 0x205c32085af042e 0x159c41188210fd6)) (q (w 0x206c1a886590b16 0x616414854109b6 0x20ba371c1e10559 0x157c0c287079486) (w 0x2a1420a8417105a 0x20644118acb068e 0x207c06f83ed0bbe 0x61641281e708a6))) (q (q (w 0xd1c20c8415152d 0x208c40c81850b3e 0x9ac55341e781be 0x57440a876f0f1e) (w 0x1fb40a7816302c2 0x24f421544539046 0x19ba53bc6ff11d3 0xfb42c584b103ce)) (q (w 0x16744178401103a 0x167c1a383ff1036 0x37c4118819030a 0xb5c4cc41e7904a) (w 0xa9a16bc63b08e2 0x6d40d984718592 0x17cc282852d05e2 0x1c14389899904f2)))) (q (q (q (w 0xc4c21488130dce 0x19be3e588230fda 0x61c28185d10649 0x116c3c789991242) (w 0xd4416b882d0cde 0xfb43f681e7103e 0x105c20c84150b42 0x167c1a383ff1036)) (q (w 0x37c4118819030a 0x76c31e4185904a 0x6ca0f3c5570a6e 0x106430883470b4e) (w 0x142c0f3863b05af 0x14fc55a466f8b6e 0x14da490c43b0a6a 0x2a9e2ab8a978382))) (q (q (w 0xd1c20a841714b1 0x1dba52cc5a30c1a 0x139c1ea814f015a 0x1d643ad86fd09ca) (w 0x139255ac4b10c8a 0x1d9437d8acb8792 0x16241be84970dda 0x1bb61a085af0426)) (q (w 0xeac2c482ed0951 0x142c2008347074a 0x16dc32d4acd8b6e 0xce2568c185159f) (w 0x79c16b46bd8d7a 0x11340c285b70a16 0x1fb4411881901be 0x7740ec8ab495a7)))))) (q (q (q (q (q (w 0x155c1d483af0a6e 0x17ec20c82d7068e 0x6142db850b0b16 0x206406f8a59105e) (w 0x102255ac7ed1046 0x17cc06389210dda 0x142c1f6858b156a 0x2b4441481850b6e)) (q (w 0x296441784b10926 0x1fb4411881901be 0xb4c16f8ab68ddb 0xffc40d84570f1e) (w 0xa140d985a7068e 0x2b4c0f3866f0be6 0x16dc28586ed089a 0x208c40c80df030a))) (q (q (w 0x155c16b46ed8fda 0x31c1af85f30a6a 0x24862db850b000e 0x16241c9800514d5) (w 0x10241a085af0426 0x1bb440f84db1242 0x6142db850b0926 0x208c40c80df14b2)) (q (w 0x17ca376cad10fda 0xb5c0d98921850e 0x25c1a485350aae 0x16dc28583ed0b16) (w 0x208c40c80df030a 0xb640d940978fda 0x115c0f3866f0f1e 0x169c1d78097089a)))) (q (q (q (w 0x206c1a3881f0752 0x2074201840109b2 0x208c3f68ad10dda 0x16dc28580df1032) (w 0x2b2a04bc829030a 0xb5e3ac875b0dfa 0xb662e189d90c89 0x14d429b803506bd)) (q (w 0x14d4480853c8cdf 0xf2429f85c28ddb 0x1b7c3b287270cde 0x10ec40d89bb0852) (w 0xfb42c5881915a2 0x1bb41a4882901be 0x61428585b7012e 0x10cc56449019046))) (q (q (w 0x2064411843b07fe 0xb9c2c44a5981be 0xd0420c83930be6 0xd7c00280070812) (w 0x37c40c849314b2 0x142c2db80970dda 0x240440f8823030a 0x5c2b282b494b3)) (q (w 0x12a4310805f0352 0x168c1d585f30b12 0x13641a38acd074a 0x296440e8401080e) (w 0x25c3768901103e 0x37c40c88230fda 0x25e0c285b70a16 0x19bc2a982750365))))) (q (q (q (q (w 0x10642f985b70a16 0x16842cf834707fe 0x206441187ed012e 0x25e0c2850b01be) (w 0x17e206fc4190c6d 0x9e407641859582 0x17ec32442b58896 0x1c143b082b50bea)) (q (w 0xad625884e50e06 0x18342fa82791555 0x11341b082b5105e 0xf2440c8aa908f6) (w 0x3ac51642b59052 0xad44fe895f1203 0x112c074895e856b 0x206415a800706c2))) (q (q (w 0x29663068656856b 0xd8422581291491 0x29ac4fe890094d7 0x20643f6895d1026) (w 0xd1c15a881d1496 0x2aa215ac8231032 0xad440f890188ea 0x10dc4ab42b59032)) (q (w 0xb3415482a705e6 0xc4c409899904f2 0xad615a89fd8f96 0x29ae1c584c50949) (w 0x14142fa82f31501 0x2a064cc8a4d04f2 0x19842a186f914a9 0xfdc00d8003149e)))) (q (q (q (w 0xee4214842d070a 0x1c4c36886df11b6 0x1c0c37d87050eca 0xe161e4835109ca) (w 0x18f452ac1df0ac1 0x2ade3f68a80956b 0xd44411881b104a 0x257c41282b51036)) (q (w 0x5fe0bf876e856b 0x2b263b7807d0f95 0x208c1a88ab712bd 0x5fc2814ab79036) (w 0x204a0bfc3bd079a 0xd443e583131502 0x10b44a984e49503 0x292448982a892a7))) (q (q (w 0x2b3613c82010bea 0xd34568c6bf0671 0x141434d85270df2 0x18240ea85f1033e) (w 0x18b42e485fb0c0e 0x1d3c389873111ea 0x13942cc87030e0a 0x1d3e1e485411566)) (q (w 0x1882569c2bf0f1d 0x2b562f885f90516 0x9e42fa82f10c41 0x1f2c4cc83131026) (w 0x1c1c15a86411046 0x39c16582a8856b 0x2b66478862695af 0xad256bcad70f1d))))))) (q (q (q (q (q (q (w 0x25f42744adb8ae2 0x2b7603e897d876e 0x124c26f89fd15b5 0xa1c2fa4adf95b6) (w 0x266413081b30c22 0xf5c2e985d90ab2 0xd1c04b87ed15be 0xad42d888231032)) (q (w 0x19045668a9295bf 0x1f2c40c88230fda 0xfbc5294a938e0e 0x10a42a3801f07ee) (w 0x1b7c293852d076a 0x1c143b287130da2 0x13944a987030df6 0xc043d6401f86a2))) (q (q (w 0x7c25884b3105e 0x1414549881b1376 0x28ac2bf8585103e 0x20b450183bd0742) (w 0x20843f5881715be 0x20641a38825012e 0xfbe15a85b11046 0x196c26e8a811035)) (q (w 0xfde2d888230fda 0x1f44bfc97f09d5 0x11541a8876f02c2 0x207c3e583bd07b6) (w 0x137426c8a031036 0x20741fb882d15b6 0xd1c15a85b107de 0x209404b88191046)))) (q (q (q (w 0x20642378aa8856b 0x1d9436888da87df 0x13941c286fb06fe 0x107452c882f0962) (w 0x285c1a883c9089a 0x1fac40b85b11052 0x159c2ef88231042 0xdfe3078825012e)) (q (w 0x58440a826b0edd 0x1c1437a426b82c6 0x206c1bf865a87ef 0x15c450b437f903e) (w 0x208c1f7837f1412 0xad430783411032 0x285c20e84a486ff 0x12b21f7c5b10af6))) (q (q (w 0xfbc32d457b8252 0x17c4411837f103a 0x2adc4fe82b50c1e 0x165c1c2437f904a) (w 0x15c441443ef8962 0x26ec1a88a1107de 0x1fac40b8aa91036 0x159c2ef88191042)) (q (w 0x107c412837f105a 0x27f615a8613105e 0x2a0646d88f711e9 0x10b415880d101f5) (w 0x1cbc3a286e50c56 0x1b4436b814f0eca 0x280c1de83b514ea 0xd4454088290b62))))) (q (q (q (q (w 0xdf4554881b1376 0x208c4fe881d094a 0xdfc41680971032 0x109420f85fb104a) (w 0x2aa207dc2b50842 0x251c31346d19032 0xd442a0845b01aa 0x2a8c414878f0f96)) (q (w 0x206c32d89478b62 0xd0407d881f0da2 0x17ec412837f105a 0x3ee15a8421083e) (w 0x2a1a368c5971565 0x18c1c940fb81f6 0x189a4fec5810afe 0x175c3ad853f0e8e))) (q (q (w 0x6cc32482690eb2 0x1be4391859b040a 0xf2c19c876f0d7e 0x7c1de83c3077e) (w 0x27f41f785051052 0x20843f687eb102e 0x124c2b388191046 0x1cb4414401f8962)) (q (w 0xf2436843bf904a 0x23f21e1c5410e9e 0xd441e18a8d0c86 0x166e4c5870e87df) (w 0x149c27588f90e15 0x17540d3853f08a6 0x175e4128823135a 0xc9408780a507cd)))) (q (q (q (w 0x1e3c0c382cb0a06 0x2664189845b1026 0xd443e5882911fa 0x9840d94643904a) (w 0x266429f8a5f0baa 0x1b6438287130a4e 0xef43b7807d0772 0x14143218a0307c6)) (q (w 0x13644fe87cb06a2 0x20b440c88230fda 0x15fa321c659104a 0xfbc540850506fa) (w 0x7c50843ef86a2 0x17ec20783410bbe 0xd44309882f0c2e 0x4fc1088452803f))) (q (q (w 0x15fc1be84a314ea 0x4fe3e586590b02 0x175c13482630365 0x20743e5813f0a0a) (w 0x280c1de83e5003e 0x205c1a883ef1052 0x208c41087ed0fd6 0x207c4dd8659104a)) (q (w 0x1084309882f0c86 0x17ec30b841f084a 0x20b407d881b150e 0xdfc04b82b50682) (w 0x9ac0d389ac803f 0x204a09fc82308a6 0x2664189846715ae 0x1fac40b88290786)))))) (q (q (q (q (q (w 0x12c441287cb1042 0x1c143b086488423 0x4fc1de84e90e06 0x20bc25882111406) (w 0x2a1c2fd86130bd6 0x207c3e5881d13fa 0x196400f84db09ba 0xd041bf882d01f6)) (q (w 0x25c40c8823056a 0x3ee1d084fe803f 0xed209fc4d10cad 0x136432d421186a2) (w 0x7c285818484c7 0x9a60c48998803f 0xad627e826b87ce 0x105420b837f89f6))) (q (q (w 0x16c400f86590682 0xf9640c89f28787 0x1014269812b05dd 0xf0c1a384c507ca) (w 0x17bc2be88231032 0x6d429443ef803e 0xc8438282a70e26 0x12644cc80ed0dea)) (q (w 0x1455282ef0222 0x19642808449084b 0x6cc16482a888a7 0xc4c17982f11026) (w 0x208c3f687cb1332 0x114c2ebc4350947 0x10141f7800506c2 0xe9c262881d07ca)))) (q (q (q (w 0x17bc28283ed095e 0x20a42a0801f0afa 0xf0c1a388250b62 0x4aa1f7c8231032) (w 0x4e627e82ef0272 0x7c21a85ef0945 0x10141f786590272 0x17bc2be83c307ca)) (q (w 0x24c43d64139803e 0x1fb421284b705de 0x13f422480051032 0xd842eb85410cb2) (w 0xf942028139000a 0x17bc28283ed103a 0x17a409f882f0afa 0x16c44148097003e))) (q (q (w 0x208c40c83c3104a 0x61c46f413987de 0x13f43c783bd07b2 0x10a4226845b09f6) (w 0x1d9439787270dca 0xd441df870b0e22 0xfbc09c84031036 0x20941f683c3068e)) (q (w 0x206400f85050cb2 0x4e62d888291046 0x257440982cd1331 0x149c29f86390787) (w 0x10a437387050e26 0x8f4226881b06a2 0x17a409c882d142e 0x7c1f688230a0a))))) (q (q (q (q (w 0x289a09cc5b1104a 0x4e400f83ef8832 0xabc0ed81d0884b 0x31c4af81d18552) (w 0x109420480070182 0x109600f88190fda 0x276a229c9450851 0x44417744a38c82)) (q (w 0x1d243a586f1093a 0x4fc2fd85ed11ea 0x20b422684a3105e 0xe8c1d08ac309f6) (w 0xfb404b858706fa 0x16c44148659104a 0xffc1a3881d0272 0x208c40c801f084a))) (q (q (w 0x23ec524895e827f 0x10143f682010256 0xffc1a3813f09a6 0x208c40c801f084a) (w 0x175e0c4876e8947 0x204c0958a4911f5 0x1f2c4cc83130302 0x17a610088190fda)) (q (w 0xaba321c65909fa 0x2aac0d981d1037e 0x237c5108621041e 0x1fb427f83bd07b2) (w 0x20a441686591046 0x1d2c39585e9104a 0x11d441688f50e92 0x20942fd85b11052)))) (q (q (q (w 0x190c21a8643089a 0x4fc2518ac10be6 0x10941ff8405068e 0x4e400f88191046) (w 0x1f44c7842e827f 0x1e3c3e580d503a3 0xef41ec8aa50ede 0x109626284fb09fa)) (q (w 0x128e1548031054d 0x1d1447a882d0c66 0x113421486df0eca 0xd444ae8813084a) (w 0x5c17685f30bf6 0x13142c384a900be 0x101c40d83470716 0x1fb409f84030802))) (q (q (w 0xfb404b88191046 0x20a432c8825003e 0x27f209cc1390b62 0x7c04b88190bde) (w 0x1096068890a827f 0x51c06d80dd0939 0x1bcc214842f08b2 0xefc388872f0dca)) (q (w 0x205c4148a85105a 0x206441188210fd6 0xc4c412835107da 0xbbc030839281bb) (w 0x109429643bf8b0a 0x1c143728713085e 0x109636b86d90e5e 0xee42f4c07d0edd))))))))) (q (q (q (q (q (q (q (q (w 0x18ea2f7c3bd07c6 0x17bc5018643859a 0xc4c40980dd084a 0x14143e5899906a2) (w 0xfb404b813f0be6 0x105440e8139104a 0x208c40c83470832 0x143a06ec81b003e)) (q (w 0x2e4144413f866a 0xa260ce850c8173 0x10220e6c1970399 0x148430f44098666) (w 0x14360ce8510884b 0x9fa1afc32f06bd 0xccc206427f8336 0x80e0cc8202881b))) (q (q (w 0x102a1c9c3310725 0xcbc1b0440b8666 0x143e290861c86c3 0x1882288c5211225) (w 0x147c2d5461d8a42 0xe5619883948b57 0x157a198c3311205 0x14742b0455f8a3a)) (q (w 0x159628e85648ac3 0x158a2d7c51f0b5d 0x13744fa45638a3a 0x73e0cb81ce8c3f) (w 0x27a2310c5211409 0x67451246bf8666 0xcbe1978a3c8da3 0x266236bc4211451)))) (q (q (q (w 0x136c56146d9862e 0x182e28c860a8dbf 0xe221abc32706ad 0x14542a643898652) (w 0x6460c881b68a9b 0x7ba0dbc32b07f5 0x65428441ef8326 0xfee0728a90832b)) (q (w 0x28da284c2bf140d 0x133c52d41a5834a 0xca61948a528dcf 0x293a27ac4f51475) (w 0x240e1432b8656 0x198633080028387 0xa331c6630005 0x19c401140038cbe))) (q (q (w 0x197e34a819e8047 0x67a338c697033d 0x1a6c0cf46958d32 0x1a5e3548282833f) (w 0xce2141c6ab0505 0x1b1c1b543398d76 0xdae362836a8d33 0x1a5a342c75b0d09)) (q (w 0x1cbc34c46978eb6 0x19f6382867c8d33 0x19ea343c7050d0d 0x1adc33f467b8d6e) (w 0x1a2635b86888cff 0x1a82141c6b70505 0x1d54338469b8ea6 0xce63aa83388ce3))))) (q (q (q (q (w 0x1af234ac7430d29 0x1c9400146a18e86 0x19ce37c86728007 0x1982354c6f90d99) (w 0x1be456846618df2 0x19d635686748d57 0x198a352c6ad0d49 0x65c00b46638d5a)) (q (w 0x6760ce8016832f 0x5a0ccc199002d 0x68c00b419b8336 0x1ab63e480168347) (w 0x5a35bc801002d 0x201c00b46bb9016 0x1b163d580168d7b 0x5a363c80d002d))) (q (q (w 0x1db400b46cd900a 0x2600481b2802f 0x6ca007c00f0365 0x1fdc0d940138026) (w 0x144c19681948367 0xcb643687fe832b 0x1432289c3350511 0x146c368450d8a36)) (q (w 0x1b5e29086d68da3 0x6ca0cec3350339 0x1f4c35641b390da 0x1ade43786b68d5b) (w 0x1af235dc8790d75 0x1ecc36246bd90ea 0x1b1e43d86c68d8b 0x5a366c8730d99)))) (q (q (q (w 0xf7427a40178eea 0x70e28f81c287bb 0xd1c1ff840101b9 0x3764118819003e) (w 0x98c32d84db07c9 0x114c47a43e58682 0x37409c83e488a7 0x184400940dd803e)) (q (w 0xf9656780dc8273 0xaa4147820f0025 0x17cc29e81df039a 0x1c06080c706be) (w 0x19bc1c983410812 0x18c1f284db09b2 0x142c4bc85b70afe 0x206404b801f01ba))) (q (q (w 0xe0c10840dd9046 0x206414481848423 0xfbc1f2c0dd030b 0x208c1a380dd0512) (w 0x260436943ef9032 0x1bd61de821089eb 0x85c0d385630bb5 0xa2451346f9939a)) (q (w 0x66a381c0dd1032 0x1272382c00f0012 0xf5c2de470b8706 0x1c3e4e788f48b7b) (w 0x1c4600380c1143d 0x1922391caad0f59 0x1c9624c89330eae 0x134c268882f0e46)))))) (q (q (q (q (q (w 0x208c40c84fb095e 0x16f41f685fb103a 0xfbc38183e50cb6 0xc8417244d181ba) (w 0xaa4157828f03b6 0x257c552848f086a 0x80a391c6d709fe 0x314177872f841e)) (q (w 0x1d262048743801a 0x16f4268872308ea 0xfbc1a080dd0cb6 0xf9638183e50bda) (w 0xa9c154803101dd 0x257c552848f0c66 0x17cc2de84ff09f6 0x20641448ac10cb6))) (q (q (w 0xfbc262834101ba 0xf961f284070806 0xfbe31589450855 0x61606e83e50309) (w 0x20ba1f2c6f5104d 0x25341dd44d185ee 0x18ce20b8a448b7b 0x1c0e2f984190bf1)) (q (w 0x299c3d647239582 0x20743e584af09a6 0x1d242fc474b89b2 0xa2439187499582) (w 0x61426c84db1032 0x16cc32d418581ba 0x105c2108a868e47 0xc1e1838a328e9f)))) (q (q (q (w 0x2b042fa841f06fd 0xd1c3a7865b0b66 0x1d4e40c81851046 0x174c2ed82171399) (w 0x196c2d9826a8ba7 0x105427e84fb030a 0x208c1a3874f0ea6 0x21a424d47539032)) (q (w 0x1d661a486ec8eab 0x126c24e84b50655 0xf8c56483b68657 0x1c7c53044b5877a) (w 0x1eb438fc50514ce 0xe0c25784cf0c66 0x2040a4832a8c67 0xed41db83530696))) (q (q (w 0xf342eb85028657 0x24bc1fb832b077a 0x1c0c2828a610e42 0x1fac4108ac11332) (w 0x20a43e586330706 0x206c40c8823068e 0x1d4c26c881d09b6 0x126a2ebc0dd104e)) (q (w 0xbbc08882f51542 0x260438d856f03da 0xf8c2f483b68c67 0x1f40a645e9877a) (w 0x1dbc068875b822e 0x6040c482af0f5a 0x174c281852f029e 0x18cc34686d30bd2))))) (q (q (q (q (w 0xc4c38188130a0a 0xe0c3e58ac11332 0x299a2e9c641104e 0x1d3c2e94765896e) (w 0x208c1a381850bae 0x136440e86591032 0x174e38380dd0ea6 0x174c20a841f150d)) (q (w 0x174e4118819068e 0x124c3e5871f0e91 0xeda2ebc8270706 0x1dbc49583cd00fa) (w 0x266453381890de6 0x12bc26987ad0f96 0x299a38fc383145e 0x1eb436984b71302))) (q (q (w 0x266403e8181076e 0xef41ec876f0f96 0x20a41c1871f09f6 0x1c7e517865b0b66) (w 0x174a334c6690639 0x37441381850e3e 0x1d940bf87ac8e3f 0x1c841fb874b0656)) (q (w 0x14143198a610da6 0x208456087491332 0x206c24983410fd6 0x209c1c187cb09b6) (w 0x5fe06e871f0ba6 0xabc2fa80c10811 0x29a42a7852f0dae 0x1dbc06a875a8657)))) (q (q (q (w 0x6040c4878f0f5a 0xcac281814f154a 0x141440986330d1a 0x2b043a489990626) (w 0x190424981851046 0x209c1c187cb1036 0x5fc41483d701ba 0xd0438f865909b6)) (q (w 0x1414530417f8ba6 0x1bcc36b89e50be6 0x2b042eb8a6708ea 0x37441383830f96) (w 0x31c204432b895e 0x134c19587ac8a5f 0x20a40bf85d30682 0x134e3b28a948657))) (q (q (w 0x1f41db86d31302 0x2664528876f079a 0x17d22ebc3830f96 0x144415446338c3a) (w 0xcac2eb46d78bea 0x37441485d3104e 0x1c841fb84d28657 0x2664282838314c2)) (q (w 0xcac26d87490f96 0x209c24985d30682 0x191a195c0dd1052 0x175e2e384d393b2) (w 0x26d417884090c65 0x3ba38fc48f0596 0xaa430880130012 0xb3431c826704c2))))))) (q (q (q (q (q (q (w 0x1c7c2a78a63090e 0x2b044cc83131026 0x208c32d84db0f96 0x267a38fc1850b66) (w 0x1d2600780130012 0x1c7a3a5c3ed0be9 0x19040bf832b07ae 0x1c1c24985d30682)) (q (w 0x8540f2874882ff 0x1a3c22d88e88657 0x344072814d0f1e 0x54c03e81cb145a) (w 0x4943e5899f0f5a 0x257c41681110252 0xfb42548a510ede 0x1294201881b080e))) (q (q (w 0x267a347c4d9098a 0x9e409482a70396 0x12a4203868f059a 0x257c26c83a1094a) (w 0x1c6c2b4471f898a 0x2b5436985050e9f 0x123c1be8403076e 0xf341a088230d1e)) (q (w 0x1f2c03e8aa509f6 0x20bc2c68a510ede 0x209c38f84ff1486 0x205432d85b31052) (w 0x136406e84c50db2 0x4e407740dd830a 0x14cc0e581c10be6 0x1b7c17982a9054e)))) (q (q (q (w 0x2a9456080dd059a 0x257c32d871f09fe 0x61441186d9102a 0x267a06ec4c509b2) (w 0x267a09cc0e901d6 0xfb4253468f86ba 0x1cbc51a471f8222 0x5fc06e881c8e5f)) (q (w 0x3c4cf40dd8ba6 0x294087417f8012 0xa642f245d3864a 0x1d144a189c5085e) (w 0xac416586291026 0x114c22d878f0ba6 0x20a42a083e706a2 0x178449386448533))) (q (q (w 0x174e2fe85070b1a 0x17f41fa82991049 0x1d4e554881a8533 0x105c211841d0532) (w 0x130c40e84cd105e 0x20ac40c8823068e 0xa6627b84ef01ba 0x239c2e483190c51)) (q (w 0x19243af875d1372 0x17f42578299102a 0x133441780dd1056 0xef440c8823068e) (w 0xa6641288290a82 0x27f218cc9550c91 0x163441384238b16 0x1db639c86d48eb7))))) (q (q (q (q (w 0x141c37a87758bc2 0xfd432d85b1104e 0x20ac40c8aa91036 0xee23d5c82501ba) (w 0x125a3d9c07b06aa 0x10743d547c989ea 0x37441585fd082e 0xa6427784cd105e)) (q (w 0xd1c261881d105a 0xf9214cc8191046 0x2aa432d881b0b62 0x23d21f2c8251032) (w 0xfd422d84991572 0x1fb64aa870c8f57 0x1e3c08b87ab0ea5 0x107425781870f96))) (q (q (w 0x207426787ad082e 0x37441585fd0986 0x208c1a384cd105e 0x1eae41488251032) (w 0x239c5528ad30c51 0x1eac40a86490eba 0x17f420e84af0a02 0x133441780dd1056)) (q (w 0x150440c8823068e 0x19123d5c8251052 0x24cc4fe87570b16 0x45c2e98499104e) (w 0x136c40d87cb07ea 0x1eb425787ab0cb2 0x17f4261881d099e 0xd1c266882f1056)))) (q (q (q (w 0x37409f88191046 0x12622e9c8251052 0x45c32287ab90d2 0x206c3e5858b07ea) (w 0x208c32c84db1406 0x374415882d0bfa 0x12644c1842a8fef 0xfd422d80d50fff)) (q (w 0x196c2d888269003 0x1d4a402c5e10a0e 0x1d5c4e2880507ea 0x20ac2fe84170c92) (w 0x1eb43fb882501ba 0x2074266882f099e 0x20b42e984af0986 0x20644118347083a))) (q (q (w 0x21a424b42998532 0x209c2c683830c8a 0x1d4e32d85d38b6e 0xe0c32289770769) (w 0x2b3c41347f78b1a 0x206c22183490fee 0x12bc3a9c75307ea 0x107427783bd105e)) (q (w 0x17f4261881d082e 0x20bc06e882b105a 0x20644118347099a 0x1dba277c8290532) (w 0x1d4e0c48753079a 0x14043a986d91029 0x20b4257882f0bfa 0x1d4e41480dd1056)))))) (q (q (q (q (q (w 0x178432285050eb5 0x1bc449987390eae 0x1f2c1fa81170932 0x1d4c32c84db1036) (w 0x105c20e84af09de 0x130c40e84cf0f5a 0x374415882d0bfa 0x208c1a384cd105e)) (q (w 0x13be41482991032 0x178432285050845 0x1bc449987390eae 0xc6434644238932) (w 0xfbe06c83ee8ea7 0x1f2c1fa81170e49 0x13bc39184db1036 0x12bc41685fd0532))) (q (q (w 0x133c3d684cd105e 0x208c1a384c3103a 0xa6606e882b1032 0x8441c1874f0da5) (w 0x27f441385070b1a 0x257a266c81d1032 0xf0c31d44cf859a 0x208c1a38421083a)) (q (w 0x240214cc2991032 0x1d643fb43c389b6 0x208c40c88270a1a 0x20a4415882d0bfa) (w 0x1c9649583ba89df 0x1d3e2e189050769 0x251c16c858b0999 0x124c412813f0a82)))) (q (q (q (w 0x37441585fd1052 0x2b3c14c84fb077a 0x108c53f87ca8eb3 0x124c40c87590cb2) (w 0x37441585fd07ea 0x1d6e0c089988eb3 0x20bc3ac84b714f9 0x45c4004759905a)) (q (w 0x10ac49f814c8fef 0x1d665218758900b 0xdfa135c26b09f5 0x1d6440d829909b6) (w 0x162410985ae86ff 0x209425b84ee8eb3 0x286c53c84cd0f5a 0x124c4158a43105e))) (q (q (w 0xef440c850d1052 0x140c32c84db1036 0xdfc06e829909fa 0x13be14c826a899b) (w 0x45c403c9810939 0x60421587ad0dc2 0xfd422d838301aa 0x136c40d87cb1332)) (q (w 0x20ac552878f09de 0x209c41684cd01ba 0x19bc412437f86fe 0x13be06c842a899b) (w 0x26e432b858b0b85 0x10a42fe86e5105e 0x114e2a0835108a6 0x29f42fe84b70ba5))))) (q (q (q (q (w 0x20942db8307105e 0x107c226882908a6 0xfd440c8823068e 0x20ac27f865b077a) (w 0x11b440d829901ba 0xc1e40c8823068e 0x23d4282853f0999 0x27543a285e10c4e)) (q (w 0x10ac2fe86e11286 0x1f2c52180d5105e 0x37441588190cb2 0xb40cb44539036) (w 0x114c1838998899b 0x11fc3c7844d1052 0xd1c236881b07ea 0x37441588191046))) (q (q (w 0xfba183c37f105a 0x12dc26843ef8572 0x114e3e581171002 0x12dc2e9c6670c55) (w 0x114c4cc46678bfa 0x1e3c183875b0f5a 0xdfc236847f1036 0x20b440c8823068e)) (q (w 0x5fa183c0dd1056 0xbc44da832504ce 0x5fe41182cb05e6 0x4741a9834b0651) (w 0x24ac0a685ef0bd2 0x10ac37486e50cda 0x1e3c22d80d502b2 0x2664189881302fe)))) (q (q (q (w 0x136c40d87eb1042 0x1f2c1f1876f00fa 0x5fe3558716823b 0x136c40d83f50239) (w 0xd1c20784fd0a06 0x20b414c88191046 0x47618380dd1056 0x1dd2194c9d50bc1)) (q (w 0x20bc37a85070bfa 0x16cc1ee8827104a 0x206427f865b0b62 0x2b121bfc3f51046) (w 0xaa4153866f04ce 0x1414158853f064a 0x1784315862704de 0x250c4ea87450bca))) (q (q (w 0x10ac40985fd0dc2 0x290c06a8313105e 0x20641bf86590f96 0x20ac40d83f5089a) (w 0x11fc3c7829901ba 0x2064411834708da 0xc1c416811d1332 0xdfe25b87f6823b)) (q (w 0x26640c087ad0f96 0x20121eecaa50f1e 0x1dbc06a807d022e 0x6040c487ad0f96) (w 0x1e3c22d8999029e 0x12d2229c3f5154a 0x17f42f0873b1256 0xfb420c8657105e)))))))) (q (q (q (q (q (q (q (w 0x209455483830a0e 0x16c42d985cb104e 0x37441588190cb6 0x1f2a25ac4db09f6) (w 0x12d440d45cb8bde 0x2064411834708a6 0x114e06e882b0532 0x10a42b489e50dc9)) (q (w 0xfd41c183510a0e 0x16744138723104a 0xf7441786570b16 0x113406e882b0532) (w 0x11b440d84f1083e 0x2064411834708a6 0x4764168307023a 0x13ea183c4d909f9))) (q (q (w 0x9ac18343dd87ce 0xed2135c4d90532 0x114e1a888f511ee 0x295c2298acf1049) (w 0x114e252837d1032 0x1c1c1de88290bfa 0x113406e882b09fe 0x9ac20a846d1036)) (q (w 0x136440c8823068e 0xf3422944b58532 0x23d44e18a6088a7 0x114a2f4c5fd0a0e) (w 0x20a4416882b0bfa 0x12d4134876f09a2 0x105440d86d9102a 0x374135844d08da)))) (q (q (q (w 0xa6440c8823068e 0x47440e84d9105a 0x114e1fe8aa884d7 0x1f2c36a80d512e5) (w 0x12d6252837d076a 0x10a4372892b0b95 0x116c1a884b507da 0xef43c784531036)) (q (w 0x206418384fb154a 0xc1e26c8723104a 0x13fc1de83510969 0x114e26c8723104a) (w 0x3541a8807d1281 0x53c134876f0f96 0x129c3c7811108a6 0x11b420a847f1036))) (q (q (w 0x1c8c4128307089a 0x2064411834704d6 0x207426c882d0532 0xef427f411d823a) (w 0xc1e2c889d084d7 0x114e2cc859710d5 0x9b6192821504d9 0xcaa236c59510d5)) (q (w 0x18f431d83250c36 0x26641898813059a 0x170a195c7cb1046 0x11f4195447f8b1a) (w 0x20644118347023a 0x45c2fd84228657 0xb343d6863b096e 0x19643e589990302))))) (q (q (q (q (w 0x108e40e895f1032 0x13ec32d85b107cd 0x108c1fa881a896b 0x37441584b509b6) (w 0x208c1a3847d0532 0x47419582691032 0x18643214423903a 0x11f4211882f1332)) (q (w 0x257c40c8823068e 0xfd41944423823a 0x24041f2881b0da6 0x18dc28385fb0832) (w 0xf9c2d985cd104a 0x37441584fb0cb6 0x2064411834708fa 0xf96377814c8653))) (q (q (w 0x6043d681170eca 0x1f2c4cc80d500fa 0x53c19484db1036 0x9a43b78aa50f1e) (w 0x2074195811d0532 0xca63838423104e 0xf9c52b85cd01bd 0x196c23e84fb096a)) (q (w 0xa64134832909b2 0x20644118347023a 0x17ec31d40df8656 0xa661a88526823b) (w 0x45c194c4b70931 0x108e06387108657 0x112a25ac7390de1 0x1cc1db45cb805e)))) (q (q (q (w 0x1b6641187488bdf 0x16dc100868f0dd9 0x25c41189790a16 0x125a347c01f080a) (w 0x16dc1f6857f06fa 0x18a2376c01f0a16 0x1bbe2a585c903aa 0x103237ac58d0c89)) (q (w 0x1c1e22484430182 0x1752388c33d13f9 0x23b238bc5d906ee 0x1c4437647398b6e) (w 0x124c40c85b70a16 0x1c46285857e8ddb 0xa0430547498b6e 0xffc2f8460b8c5a))) (q (q (w 0x182c313475b8c26 0xe741cc83b48c17 0x13c00d86628733 0x6dc36e83b9076a) (w 0x2ce214842d0166 0x20641a38401003d 0xe2c2bf41b79046 0x137432d439d8b3e)) (q (w 0xed402783888dbb 0x248c27347758772 0x17f437a47f78c92 0x4a41c884a88deb) (w 0x4a41c884aa900b 0x14f41b885369017 0x205653b84e6901b 0x102a434c35d0891)))))) (q (q (q (q (q (w 0x29ac435c4a9018a 0x13641a084c50716 0xe4c006840890df 0x1d0e063874290e7) (w 0x16ba43cc3510859 0x237e2c4857f03ee 0x4ee086813b021d 0x23a61e085970b85)) (q (w 0xa9a476c3950951 0x2dc06748f784f2 0xeda05bc10d021e 0x12f427448f9930e) (w 0x24062fd863891fb 0x1b263ba86c91105 0x171a0bfc17f0a99 0x248c3254883920a))) (q (q (w 0x10ba485c4e91207 0xd1a06dc3f901b6 0x1392237c47908de 0x19ba227c4b9089e) (w 0xd1a23cc53506de 0xc92240c4890902 0x1084507491385be 0x10741d388dc9263)) (q (w 0x21ae43584a491bb 0x242a49fc5a3068d 0x16dc09f490b897a 0xcfc1bb8a0e9283) (w 0x1b3e33186ce928f 0xee43ba80810106 0x7ba040c35101b6 0xaba041c65f0d36)))) (q (q (q (w 0x1a6e074865f84ee 0x10924a6c2c70c75 0x155c055495d8526 0xcfc1a080de92e7) (w 0x15840d4842492ef 0x1d841de866a92f3 0x260e13b899e8cd7 0x24d627389350935)) (q (w 0x7a4c3c3f5157d 0x16dc1b784790866 0x10ce40c87390a16 0x262e1e4858d1565) (w 0x270e1d583a50949 0x1dd21d3c3a7068d 0x16c435488290792 0x14140ca857f0e12))) (q (q (w 0x1b9449588ff0a4e 0x1d2441283510852 0x6dc1f683970716 0x177c2b3801f012e) (w 0xf2423f41b7903a 0x1aa635c819488ff 0xcdc1f986cf0711 0x2cc214804f0036)) (q (w 0x25ec4a188db0772 0xf2427289530df6 0x296418084d48037 0x17c429785f2809f) (w 0xe2613c8ac6866f 0x1a9a1f9c1e50ac1 0x186450b44d58ce2 0x153c4d4452f867e))))) (q (q (q (q (w 0x115c27746b98ab2 0xf540b684e889df 0x236e52085c68d9f 0x19224a9c18b0649) (w 0x23c427349db8bfa 0x27a61f6844a91e3 0x1992361c3390d85 0x189a120c241048a)) (q (w 0x3a422249f3939e 0x105400f49f5880a 0xe9437c448b8916 0x154c52f46f99406) (w 0x281613e82ee9407 0x1d0236bc2790dad 0x290427547418d56 0x2b642754a078b86))) (q (q (w 0x286e1e885491423 0x172250fca9d0e79 0x28861ea8a3f1482 0x10a2512c3f50855) (w 0x9bc1534a2787ea 0xe0c3e482109453 0x28ce17886d88f93 0x18d419281e5042a)) (q (w 0x1a6404a824a946f 0x19c41a686a70772 0x2084301860508a6 0x172410587eb102e) (w 0x23ea34cc9b90b86 0xfb421a8a6d0222 0x20ac1c2801f1036 0x208425886490d32)))) (q (q (q (w 0xde418b87eb102e 0x1bf44aa86fb12f6 0x26e423f882711d2 0x11340a784eb0e02) (w 0x206a353c3c90a7e 0x20ac00f81b70806 0x1eb425e86490d32 0x74c353881d05ea)) (q (w 0x209c2db88250ac2 0x25ec4dc895508fe 0x13ac37d87010dfa 0x113418b88290792) (w 0x196c0a783790a7e 0x12f448184e68d4f 0x20bc3538a3691f7 0x2ac42e446a7903e))) (q (q (w 0xc0c3d684bd0792 0x8ec0f282150db2 0x28ca51bc53f064a 0x1a644124a3b85e6) (w 0xc5c51d81d30aae 0x12f432486fb12f6 0x1bf44aa82f50f5a 0x28dc0a784eb0e02)) (q (w 0x206a34cc53f0792 0x1bb42188825070a 0x208434c882b003e 0x24cc1bc87eb102e) (w 0x11fc41388e90df6 0x1eb425e85c30b16 0x13ac38089b905ea 0x28dc29f83c9029e))))))) (w 0xfc44d0c6a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,155187536811564007439316677409691230814242),(15,338959955742146611212782618317806002462766),(17,125730867955240634914242567),(29,693282995252667918627511648273),(35,109412682498185),(39,626472924476854022259917619404),(64,3813882065300745560858799776979027927192846367),(65,247603725590029681966163705866),(75,8966185102140568354862),(85,1121523865061089449),(89,465561775529085388878530137027915274534946),(91,534854176828936409132123234440),(92,116560246309013),(109,12618090908207934595091),(110,1094498417932353582),(111,1013422079767593006),(125,8302034753246612512928),(142,136903694680181),(156,7932924206094562181166),(157,8154433759264942268552),(159,16242229475),(175,1008885485730537503),(191,2434149150677748508063339809095720),(194,8966153571445618622510),(200,10846928735012546469894),(202,194621209395299),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,69520355895311878990446726),(217,107214464712872),(219,40380067233452285606667779368188305454),(225,5111756551216299013700069774164103),(230,819750800968704134),(231,1035929631336022183),(232,26297162202972728093491217),(243,9187550532427432263849),(247,1342097980676988938),(257,1053937981860438154),(264,12322906983029065572432),(286,616567892894588977933727752392),(288,123616834470152191827386402),(305,15973753051),(308,123706736386193),(309,1013431976714305617),(310,72542670448848202592682128),(319,1089971177462849682),(321,15975402816179129434132),(324,128658297348290),(332,1612345848116297815),(346,4868335444997579851767828482425006),(363,1715933586945441880),(364,37783212016548400826384464),(387,153825742750172190511994113535416440274950),(396,229256563949660),(404,12765709898993713258522),(405,12765709898993713274909),(406,125903880405126),(407,119311374540934),(408,1026940026280878283),(411,9003105606939157643476),(412,14499591248083033849922),(427,12027736550504451858438),(431,117661167575174),(432,126457260597382),(437,124523196739434889154707464),(442,1013431976714641568),(447,309521584070549423607439925273),(452,8966153548904489402536),(457,119860459298954),(458,128656552321162),(460,183624683593798),(462,8892402629447102718157),(467,8412710709691464351938),(479,589330793994149885498753433770),(481,75264118786712700272050370),(494,594279229125681134248666923152),(498,12802184519386679918606),(503,36574286084332234618626073),(505,1080992019110232241),(507,3514715),(509,100616656593031),(516,981902380739747986),(517,1089988771796639890),(518,1089990970819895442),(521,8412728726838417309849),(529,1035943925054292115),(530,1135041812513849524),(537,73450914556265487559671854),(551,12987070831177098764368),(553,20771479616325677961960456857401491490),(566,170159296362377242199287870806293202927650),(567,9187505488733838868674),(568,869295345343209638),(569,8412728726839155589314),(572,71939646596776410427867330),(575,13577366650333239771233),(576,9187505488733100589209),(581,5030639291597363981055785493184558),(593,101167352135815),(602,3039579),(614,873790146729861258),(615,1121502422503899182),(616,106114550038574),(617,202868284883052),(618,11252964273515818975266),(631,12618009843415447429145),(634,2842959),(644,7084297404314104045593),(646,133056612294850),(647,1135043461982863540),(648,1135043461982617785),(649,15705358563),(663,76473745650164372365574357),(678,13282196222757367775272),(687,1117024664621465800),(688,1080992019110232232),(689,1117020816129196200),(690,1117024664621220008),(696,16175161566),(701,999919527894007947),(717,2941263),(725,1080994218401956012),(726,9298226494919463903404),(727,1135039063399170220),(734,188571210792974),(741,8191322758105713991815),(745,4612231017760148881464),(747,4612208498113818263600),(756,309521584070648513799190675530),(759,183628039061578),(773,931043344219167655751412547668),(782,1135043461982617780),(783,1094495120404332698),(784,1103501219409182857),(793,76171477315273469722001586),(799,1121520015226888345),(801,1121530462130938039),(806,36574175471427834488602680),(814,2028448957264014187361744988487686),(815,100616455241875),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,37783396492986990253768733),(820,1661864000386105376),(821,1715986363503575072),(822,3547423),(823,71939646596776410226426050),(824,14499591230488700059682),(825,3318029),(826,3350797),(828,3514641),(829,3547409),(830,3514649),(831,3547417),(834,3416349),(835,3514653),(836,3547421),(837,240188175866838093827227697166),(839,5030639293108927146994638110703662),(841,1071985915675852942),(842,14647165183078376472610),(843,15385107005820423782420),(845,118209782268051),(846,1860035030454681622),(848,14647165200672710262850),(850,3350827),(851,41875732781497806313521832814527758382),(852,282282369181081207639739269186),(853,14942313105852063088706),(854,80273610948638),(858,3547457),(859,1035908187906162790),(860,9187564044322335940742),(861,1089951383434608754),(862,1080944184179867760),(863,1103514963975757970),(864,15052993570294320398402),(865,12064621030353373036610),(866,702641815480746012),(867,1116972981198831736),(868,55497419007053436558229601451265015874),(870,1053922586415644778),(871,12987016787981905403921),(872,131406874820783),(875,76171477315273469722026134),(876,810743601982406702),(878,15973703895),(879,1121520017039089872),(881,824256049930616982),(883,8855450587357031080093),(887,113652604392412726822567977),(890,114852565094406983399596124),(892,41875712501565594266667604023073923272),(897,133605831123122),(898,68915929865480813025755282),(899,73148203422957272563351750),(901,1558304301049856026),(903,14056963983500848717912),(904,8966189606292300816586),(907,1085498367919333552),(908,3383659),(909,3416427),(911,999920078252826651),(913,16175128798),(914,233651187531790),(918,13208413754460270772294),(919,8966171562752638926986),(922,1860050425496748114),(923,3039591),(924,1094503917638443206),(928,13761721485134651785282),(929,128657021845651),(932,1094504467595583690),(933,134156727500883),(935,4169450606598088638534),(937,157788308144220),(938,1715922041670549530),(940,623994324130726197704858894538),(941,1139544311555875029),(946,12765709907790410276893),(950,3039567),(954,100957481266341228285886534),(966,684627416971264024),(970,106115020226720),(981,1715922041670615066),(985,1504258905759424519),(996,32342566118351713927315536),(1014,3121511),(1016,869294795519344686),(1018,864771402066083904),(1019,4612208489316651565088),(1020,963869287847886934),(1021,981864992377716826),(1022,1008886590141939808),(1023,27808651554922487624187926),(1024,299616249518986732073845473305),(1026,1058467972988493963),(1027,1878051077896093722),(1029,1058466873409683595),(1030,1071983720075436198),(1032,1135006073687965820),(1034,29319845722928921511723030),(1076,8523395679932774531207),(1077,73148203431966121018425546),(1079,8929282601297611768013),(1081,8043744303020015976651),(1084,1540287703315832854),(1089,1508768004824498224),(1133,1589832798117167152),(1134,1026942225639678146),(1135,76171182144862937689981130),(1136,3383655),(1137,9150666047626010296409),(1138,2941215),(1139,3449209),(1140,1657393389933232205),(1141,309521583996834513706558095408),(1142,70730351792736861997449354),(1143,12215238721),(1144,1697910392007360544),(1145,299615645461932312132019552281),(1146,13872496542763753201752),(1147,133603012305062),(1148,157785287901198),(1149,4612172460519363706909),(1150,12987070831176628568093),(1151,3481959),(1152,136904768422005),(1153,194072191795292),(1154,3023183),(1155,828762948495417479),(1156,129204092256286),(1157,4612172460518826835997),(1158,12987016787981636935697),(1159,12886392896),(1160,1094481374092542086),(1161,1121502421899804825),(1162,3023207),(1163,71939794188715908004135051),(1164,8154325639884241059904),(1165,68917073743779359821660314),(1166,8781695141208057634991),(1167,10537107520),(1168,134156727894197),(1169,3121505),(1170,1715924790516776992),(1171,3121523),(1172,3514721),(1173,3481935),(1174,1085473625417785504),(1175,3514703),(1176,623997044472097264001439473880),(1177,3383643),(1178,29319845736440269612777498),(1179,1134987379708313724),(1180,8781690611216795689130),(1181,122060556427459),(1182,3449175),(1183,76473302905787504613982402),(1184,133056947904739),(1185,3383639),(1186,3088727),(1187,76171514204266814009647305),(1188,36574286084332233813327894),(1189,819735405792378934),(1190,1121530462130856117),(1191,3247018814125625229326),(1192,9150593984536427307062),(1193,67706967170390784600113296),(1194,3416445),(1195,9187573042176412975271),(1196,963876435008340014),(1197,9298028306845622304814),(1198,138554908754132),(1199,12215238702),(1200,1490991),(1201,1491118),(1202,12214345758),(1203,15973753047),(1204,133606032556210),(1205,1071985915743035558),(1206,122060220686486),(1207,105564793733175),(1208,1071986469458493615),(1209,1121523315305275561),(1210,14056855883913974382624),(1211,123709353738286),(1212,623995835435588178280642674888),(1213,3383631),(1214,3579082725450802528270),(1215,3579064711052024610830),(1216,3416411),(1217,6752314570977768947758),(1218,1544785255830536218),(1219,12618090917005437370455),(1220,31435871735624143372337174),(1221,37783101309060161311834200),(1222,1121523865665331384),(1223,188571613446158),(1224,64680778336666088837922830),(1225,1044962120432017583),(1226,8781690611216728539278),(1227,8929088872837496332352),(1228,1573038),(1229,130857387450534),(1230,13208413754460270542886),(1231,783706608773414958),(1232,529896368500471543287483908110),(1233,1089999759597133854),(1234,8265123215508995563547),(1235,16309330130),(1236,1035923583082487942),(1237,8892402614600339890343),(1238,614091106047893552814687125672),(1239,8781519474430888452238),(1240,16711983288),(1241,101167351906451),(1242,101167351931027),(1243,1085498366644265136),(1244,3481969),(1245,9150548926544216793134),(1246,9298167939323382202461),(1247,130857655943341),(1248,1135039063399211180),(1249,1067475172176052429),(1250,3383667),(1251,3039601),(1252,4612208499212256165938),(1253,1855549573910167608),(1254,1135037413930401964),(1255,3121529),(1256,2028404384168011861222355525255174),(1257,1135043453391888414),(1258,3416435),(1259,1697920838911410226),(1260,3121521),(1261,1711436585998639196),(1262,14020088509751603503133),(1263,1071985919098314891),(1264,1071985919098216587),(1265,999920078253867155),(1266,3481963),(1267,130853629173902),(1268,999917328065019987),(1269,122060489121946),(1270,71939646493174924548374592),(1271,1711436585461702748),(1272,11946639403),(1273,1715937986267119704),(1274,8966117537701804040339),(1275,13577366650333239574576),(1276,3449191),(1277,68917073748282960657318082),(1278,71939794188743398680789186),(1279,8560262133286209257536),(1280,70125667395848190443806784),(1281,8892402629997193863337),(1282,133602072543379),(1283,34156139369260888915312672),(1284,9187505493132019597506),(1285,9150449853405299318936),(1286,1697914241036337190),(1287,76171514204269013838266580),(1288,36574286156395326617550880),(1289,13872496542762007986201),(1290,9002983991055238496320),(1291,75264635363109006095352008),(1292,1121515066820534441),(1293,36574286196927723263828000),(1294,69519986937908557633470598),(1295,3039575),(1296,34155991763778151360233489),(1297,3122240455364105195389349438561857214248787978),(1298,12618090910408166268950),(1299,12618090910408166268998),(1300,101167352037427),(1301,8892357587952331268290),(1302,133602945056918),(1303,1013431976446238880),(1304,74961702850856956909060248),(1305,869290397138223150),(1306,133602945089690),(1307,38717680337903708204409495651535749166),(1308,106115221528736),(1309,106114550399022),(1311,12987016787981636993041),(1312,3023201),(1313,2072750),(1315,136905573990569),(1317,999919527894032538),(1318,133605831098551),(1322,8855486620552901755047),(1323,70730351792736862400512194),(1326,190773656911964),(1327,8892402629997260972201),(1328,13356005721448725102666),(1330,29319698144468883111936022),(1331,12765628834750780399645),(1334,29319845736440270149648410),(1335,134156727894199),(1336,1657386792527863856),(1337,1585329197751697440),(1340,1425565),(1341,40380128167354433422094101580569010347),(1345,1094503914349478027),(1348,34156139369264188121284678),(1349,8892402627248079052966),(1351,134156727763127),(1354,106114549399580),(1355,8781695141208057634985),(1356,226507784880236),(1357,7121226907513036447790),(1358,3514711),(1359,8966176072399915933830),(1362,123706736386201),(1363,9187550532427431993513),(1364,69521425955105635693035714),(1367,999917878962176135),(1370,616566683599825468032359530663),(1373,4169450606599229489222),(1374,1562802403186180128),(1376,133602676686894),(1379,8486331036855090659496),(1381,1585329197751697496),(1383,15772475614),(1386,76171477315282266889027794),(1390,29319845686892974311727121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac2ab80811049 0x206c3e581b71476 0x209c00f881d09ba 0x250c4dc847f11d2) (w 0x13ac37d870112f6 0x14fc3f588170792 0x18d451b814f06f2 0x2b04415401f889a)) (q (w 0x20a400f86a6836f 0x122a00fc81f105e 0x17f4413882b0d1e 0x255432586490b1a) (w 0x1eb425e84e70dfa 0x7a4192814f05ea 0x20b42af856503ca 0x113440f882f1052))) (q (q (w 0x109200fc01f06f2 0x11fe31c8385883e 0x2b0418982a71025 0x1b640ec848b8f96) (w 0xf5446d8a3e8abf 0x1a6614986388d1f 0x1fda353c4250c71 0x236e3d686ed897a)) (q (w 0x1fda51bc14f05ea 0x157a3fbc4bd02da 0x28dc2128325042a 0x17ec226882f0d32) (w 0x207c2678639083e 0xb5c3244699803e 0x17f417a87ad097a 0x12e432442d79056)))) (q (q (q (w 0x18ac37782bd08a6 0x1bfc4dc895511ce 0xf5451f87010dfa 0x5f40bd876f0f1e) (w 0x286c3f588171042 0x17f446d814f0bfa 0xbc42af44b9829e 0x113441682d7042a)) (q (w 0x141429442d7903e 0x2b0424585f3036a 0x10cc41285410abf 0x2554325858d104e) (w 0x139c37d86fd11c2 0x17ec2fe84bd1056 0x53c17a8a370f5a 0x207c41482d7064a))) (q (q (w 0x172216bc82d089a 0x17f42e944338792 0x181c2298a708ddf 0x18ac2a585490c12) (w 0x1bfc4dc88e70c5a 0x1fac40b88210e02 0x192c2e0862c91b7 0x1bfc4aa88e711b6)) (q (w 0x12f42e0cacb0dfa 0xb5c15882f50f5a 0x20a400f8699105a 0xb5e226881f105e) (w 0x1a66304860708a5 0x1bf446dc95513b5 0x18b40ea84329437 0x12e432241d58a96))))) (q (q (q (q (w 0xb0431644338bfa 0x15242e444b98a96 0x75434c43d187a2 0x17ec31d882d07a2) (w 0x255447386490c96 0x1c0437e86ff1372 0x8ec3f588171042 0x20b20eacacb064a)) (q (w 0x192431285fb0c76 0x1bf44dc89550b92 0x1dbc1ea84e90e02 0x1b643d6826502ae) (w 0x8ec3e582f105ea 0x2a6c0ea8325042a 0x157c41241d59052 0x1a6424585490382))) (q (q (w 0xc4c51d881303a6 0x1fac40b88210f96 0x20b4219882b0bf6 0x28dc32585fb0c76) (w 0x1bec37e88e112aa 0x7540a7882909ce 0x10ce417881f05ae 0x29ca08ec11d0c91)) (q (w 0x4742afc7611252 0x1a643254813829e 0x74c37e89550c92 0x1dbc1ea8a3b09d2) (w 0x118c233878f0306 0x20842198813105a 0x53c41487eb102e 0x20bc40f82d703aa)))) (q (q (q (w 0x75640f882f1536 0xac426785c11059 0x257a16bc8291536 0x20b4233878f0596) (w 0x207c0ea82d7099e 0x3040cb41d5905e 0x11dc22442d78062 0x133e2fa88468867)) (q (w 0x126a2e0c97b0771 0x119c42448138706 0x28de1e584e892bf 0x152e2a4854b08a5) (w 0x133e2fd85fd099d 0x20fc009800f1295 0x29162598a6c947b 0x17c251ec0091479))) (q (q (w 0x8da524c41f082a 0x97411a4a4f8112 0x294e2858a4894a3 0x102252cc2510469) (w 0xfd44c24a5b882a 0x10744fd4985944e 0x289e2fe884693f7 0xe4a4e5c9431395)) (q (w 0x298e2c48581074a 0x2ca305c7410c15 0x2ce4a1897b0422 0x23d23a0c83f1479) (w 0x142c3ac4a3d91ce 0x18442f947118e22 0x1894322475984ea 0x189639387570b86)))))) (q (q (q (q (q (w 0x1d02534c1bd0465 0x204a535c2f305e2 0xeac2c248139266 0xf544ba89ee94e3) (w 0x24c6498863692eb 0x25e65078979142d 0x178253ac9c70b85 0x9444d64a778e6e)) (q (w 0x1cdc2f14a7d834e 0xd1c20e84a68e6f 0x8541438308883b 0x2a0615182ee94ff) (w 0xe9a542c0bf0335 0xe9e25684a9082e 0x1114543c36f06c1 0x100c2fc4a8d8896))) (q (q (w 0x2a4e121819e9523 0x107254dc9d913dd 0x71c156441d9496 0x6640cb82389543) (w 0x14f40ef81cc9547 0xbc413f41cd8a6a 0x29042764aab85de 0x26c445b44ed93ee)) (q (w 0x251e4a389789483 0x2ab61bc83710891 0x291c146832105c5 0x194c4ae4ab18c76) (w 0x11140178a869567 0xeac2c34a878896 0x16ba55bc38b0952 0xbc29e4ab98436)))) (q (q (q (w 0xd6420e4abf805a 0x2b0e4b6844b088a 0x15ec20584170951 0x2b2625784a8958b) (w 0x191a4e7c9cf0c8d 0x1a44e84acb8b1a 0x32409949d180ce 0x141c2f14acd8232)) (q (w 0x2b4e173858695a3 0x2b5e2d186570746 0x2b4e32b849f15a5 0x2b662c486590951) (w 0x15ce2b984a10cb5 0xb9c32a82e915b1 0x11bc19b8ad30ae6 0x17cc2f88ad70666))) (q (q (w 0xb8a2b9ca490c1a 0xbdc19b804f08ee 0x6ac28f8a4115a6 0x188c52485730362) (w 0x18342f985f115ae 0x147417f8704809f 0x18ec5238637050a 0x17c419980c7009e)) (q (w 0x1622027c60d0be6 0x1daa171c581074a 0xee2042c07f010a 0xf342e4457386a2) (w 0x23bc4b788308c1b 0x23be17385f29063 0x7a4b7c3c9140d 0x11d453c830912c2))))) (q (q (q (q (w 0x69c0278ab7066e 0x16e432c85610352 0x29241bc834705c6 0x7e28e85f10666) (w 0x21543e781610ee5 0x17cc174801e940f 0x1314254401f91de 0x612477c4d90716)) (q (w 0x136432d85b912c2 0x7dc2c341858906 0x123417087050b4e 0xa1419e83430716) (w 0x20fc185885885c3 0xb84246834705be 0xda16fc333018e 0x24ac1dd807301e2))) (q (q (w 0x11341a884290dca 0x20dc188881a806f 0xc444204037806e 0x73c01b830b904a) (w 0xe4432d819b0b72 0xfb4199837d0942 0xc440ea4037818e 0x12ec36441cf9062)) (q (w 0x212c1e4801b089e 0x20cc41e88451076 0x24ac37d81cf0fde 0xd4421486e51286) (w 0x73c41b401b889a 0x237c2dc830b0036 0xdbc244837b006e 0x61417082df06c6)))) (q (q (q (w 0x177c2b384930806 0x29241f68333009e 0x17c4063801f0c72 0xb74382401b8be6) (w 0x20fc418828505e6 0x10c432d85b9039e 0x18e400d833708ea 0x31c199804f003e)) (q (w 0x6e52485f30be2 0x1c1200fc3130fc5 0x147c2d3855704ea 0x12843a4871108f2) (w 0x2b3c2db8431066e 0x17c40638333009e 0x6e00d8a490be6 0x15744db81e10c71))) (q (q (w 0x7dc28f8705068e 0x12842bf85890eb2 0x16c42188337073a 0xccc524801b0ae2) (w 0x6e2f985f1018e 0xde2d885a10b01 0x1f7c3ec83511575 0x1602027c7d50fc6)) (q (w 0xa1438281f70436 0x18dc28e8a470c76 0x17c419980c70036 0x2584560401b8be6) (w 0x61600d85f30b72 0x16020e7c3c9076d 0x126a142c2e31572 0x6da16fc4b3157a))))))) (q (q (q (q (q (q (w 0x198435141b7862a 0x19cc35142e183de 0x12e02581ef00da 0x22d400780090d75) (w 0x94c12680088617 0x94c12687048623 0x10c63ee801286f7 0x1f7400780090d59)) (q (w 0x1d0418984318862 0xb6c16a82cb089f 0xf342ec884485ab 0x13d41db4479877a) (w 0x65c11944898936 0x6cc00780090332 0xb5617982d48943 0x133225dc45514d9))) (q (q (w 0x133611a823300b2 0xb7a244c3830911 0x4c25044f58706 0x168618789648943) (w 0x24141db4673921e 0xf341c189f70d47 0x1b2610a84308d77 0x181c1e7858d0d51)) (q (w 0x17242e2836513a6 0x26e429585290c52 0x1ac435988e111ce 0x1ea40b5831d0d5e) (w 0x1f6c3e8864105fa 0x71c3ef8541036a 0x1f9c21881f10466 0x1d544f743658492)))) (q (q (q (w 0xd0436b46a98706 0x1f842c083bf027e 0x3143eb84b70d52 0x1ea41778111024e) (w 0x21c35682fd0436 0x8d43e983650ed6 0x7c411981c7038a 0x26b21b2c7e90862)) (q (w 0xbfc1b287e30436 0x8cc0e382a1053a 0x7c43ee82b10d92 0x275c31443658862) (w 0x1f944d189d3077f 0x1abe3f3826f04f2 0x1f92358c9cf0c51 0x1ac42fd89d30be6))) (q (q (w 0x1f843f4858d0d5e 0xbfc357c7e70a82 0x16d436887df0fc6 0x10c41b285b90b76) (w 0x266415887d30f9e 0x19cc16782d3058a 0x4c3fa436585aa 0x7c40fd80090d67)) (q (w 0x3c35946c990b2 0x1332359c8590012 0x1aca36bc5b504a2 0xd94187874185fe) (w 0xb5433982c5059e 0x16342a086b09063 0x243e2da8a7c91bf 0x21642fe88df10be))))) (q (q (q (q (w 0x2596187885b10c6 0x291e2f987030a21 0x159c289896510c2 0x259618788650562) (w 0x12dc2fd87550c91 0x31442985f50eab 0x13341be813f024e 0x21742dc89710b02)) (q (w 0xa74177811112ca 0xc3c432884f038e 0x17f4537886092cb 0x216c42f88df0bf6) (w 0x16ec2da86d110ba 0x1ec44b282330b72 0x219410a82fd0436 0x218c36486b31062))) (q (q (w 0xb3c1b2830f109e 0x266433982c505a6 0x8ca169c2d50562 0xea44e642d58b6a) (w 0x18aa1b2c5d50bb6 0xe0c4be483191e2 0x20341af48f18796 0x216c1a8885092cb)) (q (w 0x7840ed823292fb 0x12ee1fa84ba9493 0x29b62568a4b0729 0x28de3b08929146d) (w 0x237a478c4b311e1 0x16e432d4a7d8bfa 0x7840ed8230956f 0x12c425987c49577)))) (q (q (q (w 0x2b060cb82ae957b 0x23ca569c6d10be5 0x28ac2ed4ad7879a 0x2b6e1e5897e95b3) (w 0x2a4a56fc5bb1519 0x15244fb8a938d56 0xf2416f44b98972 0x1d3e2c6874e95c3)) (q (w 0xaba392c7250de5 0xf2c2754ae3838a 0x298e2dc8a6295cb 0x2272573c5b70a75) (w 0x1ed655e87b5097a 0x2af63c385fd0f05 0x144a574c5fd1131 0x20aa575c5b10b66))) (q (q (w 0x1eb4417882d0cce 0x13f451784d695db 0x12dc1fa87fe95df 0xf3403f894e8fff) (w 0xd44532407f86a2 0xee44bd836a929f 0xdae1e3803d0a8e 0x17221e3c7250935)) (q (w 0x25ec39883b906ce 0xf405086770cf2 0x1fc41924547879a 0x19e63c882d30cef) (w 0x1fc616983250ce5 0x934578c2f10861 0x258c3c587f104a6 0xc4c33c47f18ce6)))))) (q (q (q (q (q (w 0x258c10e86730fe2 0x1fc60b688f08cf3 0x23c64a583130d59 0x1a4a531c1fd14c5) (w 0x113428046938b72 0x1d2e2fd874a95e7 0x2bd619e833f09ad 0x20ea3dac7b51379)) (q (w 0x21124dec7d90626 0x274c418401f803e 0x1ea43f2846702d2 0xcac41c4af78fce) (w 0x2be618983ed080e 0x211c2fd89110bea 0x24cc4aa89db0c92 0x119c27386fb0dfa))) (q (q (w 0x5440068015000e 0xbdc42584bd0cf2 0x19cc17a83130f5e 0x2bf616e832495f7) (w 0x1d1457c8a270c55 0x10ac37089431302 0x278a513c31307da 0x12bc25b883909b2)) (q (w 0x133c13e884695f3 0x289c57c85d30dde 0x289e18980d508b6 0x540038911148d) (w 0x29f44214af9801a 0x210457c85b9108e 0x16d42dd86d1003e 0x289c41b84db0cb6)))) (q (q (q (w 0x2bec41d83250562 0xc4c42587af1092 0xbd400a867912c6 0xbc42278afd05ee) (w 0x1f82513c67305e6 0x16e400f87df11be 0x1f7a53ec5b50b76 0xd9400f88df0a6e)) (q (w 0x29240fe87e10a1a 0x1fa43f289d314fa 0x76c3e687e70572 0x14142b54a7d83d2) (w 0x1f7c3ab87190a6e 0x2bee2c688df0c8e 0x137c1ef8af50a05 0x101c045835f065e))) (q (q (w 0x196c29d85f5080a 0x2be257ac00d000e 0x2bec2fd8af50512 0x7f43f08365003e) (w 0xbd4524823703da 0x1f343f382b90fd2 0x29f448881e903b6 0xbc42278afd144e)) (q (w 0x19e433982f305ee 0x54006800712c6 0xa243688af88513 0x5433c896314fa) (w 0xbc42278afd05ee 0xc94513867305e6 0xbc422740158ce6 0x54144c24d04a6))))) (q (q (q (q (w 0x1d9200ac9630ce6 0x19ca513c7571266 0x16d42ea4af585e2 0x18b42c5854b108a) (w 0x1bfc4aa88e70c96 0x139c30386090dfa 0x20cc23384bd1062 0xd922a5c83d0fde)) (q (w 0x1bfe16a85b503fa 0x17bc2e183810971 0x1d744bd89b911ce 0x1fbc41987570ebe) (w 0x1dc41e6858d107a 0x12e630486070112 0x12bc25b891b1071 0x174a2f7c83f106a))) (q (q (w 0x210225cc9ef0972 0x170c26d852510d2 0x26e441b83b90ad6 0x113422d897b0e32) (w 0x27bc25c86250ebe 0x1dc42c683cd0bde 0x1cc01580891086 0x7f40fd82eb0332)) (q (w 0x19e4524823703da 0x1ebc1588835002a 0x7c57e884905ea 0x29ac0ed81e90dfe) (w 0x258c320867305e6 0x18b41de8af28973 0x1d744dc88e70b86 0xba42f789ef0ebe)))) (q (q (q (w 0x17ec2fe884715a6 0x210c46f85410b1a 0x19642dd85b91082 0x1ebc15888350972) (w 0x7c57e884905ea 0x29ac0ed81e90dfe 0x258c320867305e6 0x544424854b1076)) (q (w 0x29ac3d78afd03d2 0x19e44b182b105ea 0x87433b83130ce6 0x12e6189867312c6) (w 0x19cc25c82f71095 0x94c22744b98626 0x258c57a84b9049a 0xa244b144b98ce6))) (q (q (w 0x72411b42898ce6 0x6ec52741c9957e 0x7c40fd81990862 0x21c0cb454b8fa6) (w 0x152c11a82330112 0x2424534454b8fa6 0x25d43ef87e10b6e 0x87423384bd15ae)) (q (w 0x246c3eb45ef82ca 0x1f743e984af096e 0x15ac2828a468c4b 0x18944f787570e32) (w 0xbac17387e10b1a 0x19de3f481ed03fa 0xf343128a9b0b85 0x1f842a082e90b1a)))))))) (q (q (q (q (q (q (q (w 0x1b442dc87df148e 0x1f6433b82330b76 0x1fa415887d30bde 0x1ab22f7c7e703b6) (w 0x2aec33bc089010e 0x152c3688a4705ce 0x1bfc00f85ef0ed6 0x2bf40ed81e914fa)) (q (w 0xbdc17884310f52 0xa2419282f305ea 0x19cc00a84b90fa6 0xc2200ac9630cf2) (w 0x8c40ee80a700de 0x9540d381a9010e 0xa260448230814f 0x29a2f7c2550376))) (q (q (w 0x17bc12a86ad064a 0x19e638d8a60814f 0xf661ec83df068d 0xf7e0158031046d) (w 0xea431048358cb2 0x18f42ea863903d6 0x196416885590372 0x211610984308c43)) (q (w 0x1f4c2e8862105aa 0xa9c41a8a848ba3 0x9442184621855a 0x1d543eb483584ae) (w 0x1ea43f481270bea 0xbfc08884cd018a 0x9e4177821505fa 0x282431d47558fa6)))) (q (q (q (w 0x191c25889d30fb2 0x1fa43ee87d30c96 0x18ec1bc8a5490d3 0xcfc55a49758c72) (w 0x293e4ba8425083e 0xb0415e846908a5 0x29f629487de94ab 0x238424b837d0e92)) (q (w 0x12c432487571266 0x177c20181950fae 0x20120cac3ed0fc2 0x12bc25887d709ba) (w 0x17944e287570c92 0xfb43f081950fca 0x106c0bd80b8832b 0x1ab4013810b021a))) (q (q (w 0xab406381b5032a 0x1f5423580e70552 0x1aac384878b089a 0x1f6c3e883390dd6) (w 0xfa419e83ea804f 0xce62a085c4832b 0x10ca1f4c5eb027d 0x28ac27d43eb89b6)) (q (w 0x17542e885da8867 0x16d412b81b90cb6 0xc5c2ac85a11332 0x11ac17b87ce88d7) (w 0x125e22187d488d7 0x11ae17d846b0861 0x1b822d0c5f70fc9 0x11f431e45d192aa))))) (q (q (q (q (w 0x25e22f5c64112ba 0x16e415a45f79456 0x10844fe86590b62 0xddc31785f70682) (w 0x19043ee87d30bd6 0x1f243f0813f0926 0x12dc3ef87e507ea 0x18c41e187d5077a)) (q (w 0x1f7431785f70832 0x15840d389c10fa6 0x2a2215ac64106ee 0x27f43f089a30b1a) (w 0x1ea44e086e70cb2 0x1f8c2b082b5034e 0x11f41a08493077a 0x183c09f86190fd2))) (q (q (w 0xf0c3ea83510a7e 0x1f7c19f84190fa6 0x8442cd8526856b 0x8461a887e11346) (w 0x1f2a2cdca770a4d 0x214218858303e6 0xf8c2ac85cf0b9a 0x15fa0f9c61b056a)) (q (w 0x2141d487cb0b72 0xdf40f983d9068e 0x1f743e983b50772 0x7ce09f8377077a) (w 0x34414d82ab0f99 0xfd42f2842f04de 0x1c1b0429b836a 0x136c20c840d0e0e)))) (q (q (q (w 0xa6c29542ab8786 0x1b544ea893d13f2 0x7cc108429b8da6 0xaac3ea83510536) (w 0x17ec1de87d30fca 0xddc318853f0926 0x296a0f9c7df0c5e 0x2a7c2c4421188de)) (q (w 0xa6e28585b70fa6 0x1022155c4dd1585 0x1ab215ac35f000e 0xad21e1c35d080a) (w 0x1ab21c5c3470716 0xcf41ad89fd080e 0x17e438183c30716 0x1f4c2bc806305ce))) (q (q (w 0xf6628585b70fba 0x21cc20383910d59 0x17c43288ad48af3 0xcfc1ac835b0af2) (w 0xf6417185810fba 0xd7a2c1c50b0b6e 0x1c06180bf0556 0x69c01b85648557)) (q (w 0x1ab41ae81c30cde 0x17c430b86130556 0x1c0c2c083910802 0xf641718583068e) (w 0x142c3e987dd0b6e 0x173610d84308557 0x17ae28585b70b02 0x14dc0e081bd12c5)))))) (q (q (q (q (q (w 0x17ac0d385af0aa6 0xffc3ad85f10c2e 0xaac1c9800506be 0x16041718583068e) (w 0x16dc3ee87d307b2 0xa6c38142ab8a16 0x8042c4429b8a16 0xf6628585b70556)) (q (w 0xf0c14d893f15a9 0x142c3ee87d306ba 0x2b5214dc2ab0e92 0x142c1a382b50b46) (w 0x84c13a81c2856b 0xd042db85890e92 0x182a1aec50b0e06 0x1d142e183c50782))) (q (q (w 0x10a437289431372 0x106c085878b08b6 0x15942f881e907da 0x19042ce86130fc6) (w 0xad42078a5306ba 0xd7c29f80290066 0xf6414d87d50cde 0x1f6c3e887dd0fa6)) (q (w 0xd2428585b70bbe 0xaac3a4858b0fce 0x185c30981c2856b 0x70e1a084010be2) (w 0x1b2c22884590d41 0x25ec4a187750852 0x1dac1e685c30e4e 0x2b540f283ed0152)))) (q (q (q (w 0xea42d187e30aca 0xd1c1cb839d075e 0x14fc55f80290386 0x1f4c3ea866f06be) (w 0x159c3ed87d10fba 0x84c2c587e70692 0x16dc15585890e92 0xa615a84930a16)) (q (w 0xa430f805f0535 0x16dc1558589056a 0x193c25540298a16 0x17c42fc8ad50186) (w 0x116c1f741c3880e 0xb5c05d810b0f16 0x1f3413e85f907da 0x185421881db0382))) (q (q (w 0x16243a482130fa6 0x9f62fd850b0b6e 0x116c1f782a90f99 0xb5c05d810b0f16) (w 0x2b5428883ed018e 0x70c19b85fb04fa 0x20343ea83d90d5a 0xdbc1ac835b06e6)) (q (w 0xaac3a48029067e 0x16dc3ee87d30fce 0x79c21840298a16 0x15e43a485890426) (w 0x16dc19e836f06b6 0xa4308860f0a16 0x1d242ab88448177 0xd1c1c5866f05c6))))) (q (q (q (q (w 0x1f743e983c30176 0x1844307850b0b6e 0x155c53d40bb8052 0x142c2db87d30862) (w 0xd1c17181f70052 0x183c2db87dd0fa6 0x142c2fc80290c22 0x42c1ad89108217)) (q (w 0x142c3e980bb0bf2 0x17cc13c81848177 0x2ee014850b0176 0x18dc21d855506bd) (w 0x1f4c2f88211159e 0xb8c00680050fba 0x7e42db85890722 0x42e28580290176))) (q (q (w 0x1554406829d0c79 0x42c307834706de 0x2a9c21881f905c6 0x2ec3ee87d304e6) (w 0x42e28585b70052 0xd1c1b781e70b99 0x184454f858105c6 0x16dc3ee87d30c1e)) (q (w 0xa405d80050a16 0x142c2db810b0036 0xd642bc401b8052 0x1f4c2c482e3068e) (w 0x2ec00285b70fba 0x142c00d87030bf2 0xd1a00dc0bb0402 0x1c42014c59f0aa2)))) (q (q (q (w 0x18540148565067a 0x9cc2f987030c22 0x7e43a481cd0862 0x1f4c002806303fe) (w 0x16dc29e81df0fba 0x2ee00d87390a16 0x2b5416b82a912c5 0x1f4c30a87dd0c2e)) (q (w 0x1d64490828b051e 0x16dc00d853d0176 0x87448440bb8a16 0x7dc21840bb8176) (w 0x16dc29e81df0176 0x2ee00d87390a16 0x169421886151241 0x6c39c853d03be))) (q (q (w 0x16dc28580bb0b02 0x42c1718ab88217 0x16dc28580bb0b02 0x10c413a87028217) (w 0x1f4c08580370052 0x1ce429e81df0fba 0x142c05d85810036 0x18f43f3401b8b6e)) (q (w 0xa9a014c44d08aa 0x26ec40f4037859a 0x212422d87908177 0x6160c885288217) (w 0x1e6a0e1c2cd0c79 0x22a20e6c45508b6 0x79e0e687a508ae 0x7e644084670f2d))))))) (q (q (q (q (q (q (w 0x94c108c2c90649 0x9ce22d88628427 0x1d5c47083510a55 0x26e430642758c92) (w 0xcfc1a083e684fb 0x24c450784fb0537 0xad625b86a88557 0xcde0f381f91111)) (q (w 0x8c21adc5bb1329 0x1ab21aec1b904a6 0x249c323435f81d2 0x110c1b88aa88717) (w 0xe763f6852886e3 0x17e21d7c70d0a51 0x16c11943c38a26 0x1f8435487e287b3))) (q (q (w 0x11221f7c5b90b6a 0xf5447e43ff86c2 0x60c0bd876b0f52 0x39c3ea4401829e) (w 0x76401482ad080f 0xc14181843103ca 0x10c220dc2cb064a 0x245a21dc3050606)) (q (w 0xf6411b41ff83fe 0x99c130843087b3 0x11461f1808484c3 0xfd45128a1f0bcd) (w 0x7940ef823688b3 0x14ae2ac83648a23 0x15462a084530d61 0xcda2aac3130fc1)))) (q (q (q (w 0x196a19bc44d0c7a 0x129c3da45798b76 0xd2c0bf4583895e 0x1f620bfc515064e) (w 0x57e0af876b02ee 0x1b420bbc3350a19 0xccc16b4327866a 0x14362108ab285af)) (q (w 0x25c228ac51f0b59 0x57c503459d8b72 0x7360e681f88b47 0x1c120fcc5b31405) (w 0x82402545a58026 0x8262dd8a688097 0x2b7a2d6c0eb15c5 0x16e40ff45cd8cb2))) (q (q (w 0x17ae49d8a5683ff 0x14ba2fbc9a715a9 0x27ac1d34345868a 0x64e0c982e0874f) (w 0x14aa170c9b112e9 0xd440bf452b834e 0x114e28b845282ff 0xdaa28bc5170d31)) (q (w 0x27ac20e436b869a 0x234002808e883b 0x3c400380f2811b 0x16040318392811f) (w 0x6cc2d240638afe 0x3ce0d7890e81e3 0x18721b5c46906d5 0x17ca1c9c2f705e2))))) (q (q (q (q (w 0x172a297c7030c3a 0xfd4522457f8056 0x1ec1a983b88b4b 0x172e2bc884080f7) (w 0x147410d84a10db1 0x642305c5db0bb2 0x273c31340218042 0xb2416184a08323)) (q (w 0x184650486428c1f 0x18a309c33d1399 0x19721a1c3430a3e 0xb0c36c43f987f2) (w 0x147c2ea46158592 0x28c2ec46178a3a 0x83c49c80f28c33 0xab230dc5b50436))) (q (q (w 0x624045461d8056 0x193e279865a8c63 0x1dca2b1c6130ac5 0x25544f7461395b6) (w 0xb8234cc6fd0cdf 0x3142fc46a1838e 0x1b460e082e08d97 0x1332373c43501dd)) (q (w 0xd444c4405f80be 0x14dc40685648dd7 0x1f6413187d68acb 0x1c264e5842c8e0b) (w 0x253a388c3510a82 0x6243b547398792 0x1d261e483cd0fb2 0x9aa3acc02b01dd)))) (q (q (q (w 0x150446c426b895e 0xd444ce475b918a 0x105c1ee477591c2 0x2a4a1eec33f0682) (w 0x145c2e185c5079e 0x1c9c3a288f50c0e 0x9f43a643cf8a82 0x1c3e38789da84fb)) (q (w 0x1dca3cbc4b31269 0x2a1415347a5879a 0x18e414582a88f93 0xd444c987de8fa7) (w 0x18e43f347ed8692 0x16ba406c53f0a82 0x2352171c58105c6 0x2a8a422c8c10a82))) (q (q (w 0xc4400788738026 0x23f612682530366 0xc4400780130d6d 0x1b1a188c253049a) (w 0x22dc004800f0026 0x93416182cd1213 0x259429e424d83c2 0xeb61d68070921f)) (q (w 0x221e44385fd1115 0x6e416a82e70549 0xc8417982f10942 0x24462da825b0c2e) (w 0x23ea318c0070c61 0x1e2c2ec84670b16 0x26f404581830146 0x24440a780070c62)))))) (q (q (q (q (q (w 0x8dc17a87a90fd2 0x1bfc2ac87e707b2 0xbc417984a105ee 0x245e2da825b0c2e) (w 0xe04303860908d9 0xedc324864b069a 0x1bf44bd89550772 0x12f41e584e90df6)) (q (w 0x182418c86d288db 0x12dc1c18665076e 0x12a420787d70d82 0x13cc27b8a2b072a) (w 0x16542ec83bd07ae 0x1f4430b858b0b26 0xc663f087db0f8e 0x1ac44e9852f0fc9))) (q (q (w 0x1e2c15c836b0632 0x2c23689bd030e 0x245c2a586ad0ed6 0x1f8428987e70fbe) (w 0x1cc29f85590aa6 0x1bfc17581fd05ce 0x1f4416a823707b2 0x1f340a787db0f8e)) (q (w 0x1ea417b87e91222 0xbcc25081d305ea 0x16d412d861705e2 0x103e2da864e8633) (w 0xef4207890b1379 0x77c2ea85db0b16 0x12843f487a90632 0xbcc17b82f105ea)))) (q (q (q (w 0x53c2da825b0c2e 0x193c2ed43199222 0xc94179860e881f 0x16d412d8617002a) (w 0x2bda304c3210c0f 0xae44de84bd0a5e 0x154c3f385130c62 0x7f41b2852b0a22)) (q (w 0x3405e80bf05de 0x10c417b87e90b6a 0x1ea412d82f305e2 0xc643c587cd05ea) (w 0x162c481490b8c0e 0x240e1e585d509d2 0x1dac4de81df097a 0x23c42a5818707b2))) (q (q (w 0xbdc3f4814f01da 0x1ea417982f10862 0x181c18c83df05ea 0x1682488c25b0b6a) (w 0x115437685fb13a6 0x14ac2a987e70a26 0x7f44de87d506ca 0x242c177818701c6)) (q (w 0x244405e80bf0182 0x181c18c814f0b6a 0xbc421882f70fd2 0xbd43d4825b05e6) (w 0x168617382a68633 0xc64303c1b905aa 0x182417982f10862 0x6e4153431984b6))))) (q (q (q (q (w 0xc8417982f10026 0x2fc2da825b0c2e 0x29ac31885108c13 0x96c2ed800d0b6a) (w 0x18c618c83130b6a 0x23e60a6838311f1 0x20e40fe81171086 0x22c4f1807d046a)) (q (w 0x136c31883bd09ee 0x6240c38771011e 0xf7c06883190626 0x304006825b0b6a) (w 0x13d227bc609029e 0x137425644f5822e 0x210c1ca84f51072 0xf6c051823503fa))) (q (q (w 0x342da808f0316 0x1ebc0a780c1017a 0x23e1de83131076 0x21244a884cf1421) (w 0x7f41b2852b0a7e 0xbdc535884b05de 0xef404780e305e6 0x2fc05e85b504b6)) (q (w 0x13dc41d814f0182 0xc6418986090f5e 0x15644a888fa811f 0x38c17b8a6b1096) (w 0x257c47d40e39076 0xbdc535884b0ab2 0x162c071879107b7 0x20ec04785db0bb2)))) (q (q (q (w 0xc6418987af09ee 0x18240a7825b0b6a 0xb3430d408f85ea 0x185c19284b90c1e) (w 0xb52071c5b504b6 0x185c30782a103e2 0x128225cc25b0b6a 0x12e417982f10c0e)) (q (w 0x12e612d85b50c2e 0x45c13f861f1071 0x212c25e868b05de 0xf2c03e805d05e2) (w 0xbdc3b8883b0f5e 0x61c0bd8235099a 0x3b400881fb0306 0x23c25c894b01ea))) (q (q (w 0x16d412d80d107be 0xc64071814f0626 0xf640ef8902811f 0x22c28840ed8b6a) (w 0x16d4325858b0baa 0x5ec3d784bd01da 0x20ec53582f71096 0x53c0c18771030e)) (q (w 0x96c18c831301c6 0x5ec3d784bd146e 0x61c41d82f71096 0x38c0a781830ee2) (w 0x2102076c3190626 0x154c421884908da 0x1bfc0fe80730ab2 0x3b40dd82d5046e))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc535884b03a6 0xbcc17b87711076 0x96c0c1818702f6 0x20cc071814f0b6a) (w 0xc64189883d0fde 0x3d626c84a881db 0x1d5c4998a671072 0x173c28a864b0df2)) (q (w 0xc4c42588430b16 0x20e408b848884ff 0xf5c2798395074e 0x185c13f85d908f2) (w 0x1be213fc3131086 0x136425483950742 0x9fc25784b71072 0x1ebc0c5855b0aa6))) (q (q (w 0xbac0f5884b0a56 0x185c19082f705ea 0x7f40d380ed01c6 0x16d411b807305aa) (w 0xc64189877104b6 0x6ec11b80250112 0x29ac00285b504b6 0x29aa012c3190626)) (q (w 0x16d40c4808b0a22 0xc64189802501c6 0x162c30c8510804b 0x20ec0c583db14d6) (w 0x53c2da825b004a 0x1ebc076879101c6 0xd92012c3190626 0x16d412d802505ee)))) (q (q (q (w 0x9617a81fb03e2 0x29ac17981df06c9 0xb5418c831305ee 0x9612d85b5004a) (w 0x28c2ed81df14d5 0xb5418c80e30626 0x16d401281fd046a 0x77c20740a384b6)) (q (w 0x16d416a831314d6 0xbd4051818b04b6 0xc64071802503fa 0xbc4250402581da) (w 0xb540dc80a385e6 0x16d4071c25b0c2e 0x6e415240ed804a 0x7c430782e70146))) (q (q (w 0x16d412d861701da 0x21e2012c025011e 0x107c4ae408f81aa 0xbdc2ac81c30c72) (w 0x26c4143827901e2 0x944b182f3059a 0x29343a186e681db 0x123213fcaeb0b62)) (q (w 0x196c4db864f086e 0x41c212827f0bb6 0xc940e18639083e 0x9fe17882cd05ee) (w 0xbcc13083150db1 0x1ae413f826184ce 0x3b415482a70062 0x3b60128963059a))))) (q (q (q (q (w 0x99e07784370cb5 0x1ab2076c2f101d9 0x12ea13fc99f062a 0x1eb440f881b022e) (w 0xc54415882d103a 0xe9e23388fa8633 0x1e2c3f387a90fb2 0xf8404b83150fd2)) (q (w 0x25e2c5814f0316 0x176c04b80e709bd 0xa9c1c481df0baa 0x142c19183210552) (w 0x258c13c865b0a5e 0x16c401282f101da 0x39c15443db85ea 0xbc4012826087c3))) (q (q (w 0x3c009827e84c3 0x4e4156440f8012 0x11b4245831888db 0x1e2a23cc963062a) (w 0x274c376846707f6 0x1ea43ec88f70fca 0x6fc23c87e90fce 0x11e63da896304fe)) (q (w 0x119c22a84070f15 0x1f643f289d30dda 0x101e3f487e70f52 0x17f43c784670dd9) (w 0x1eb440f882f01ce 0xc5418c81b7105a 0x258c15682a7080e 0x45c16f44898f6a)))) (q (q (q (w 0xc5440e87ad103e 0x1f94492886885bf 0xdf416f87d70fb2 0x162c2cf83bd0b12) (w 0x7042ea85db027e 0x16c44b1848903be 0x8041ed850f0f6a 0x103c17a814f01da)) (q (w 0x16c4130861705e6 0x101a16fc02505e2 0x1ed44b180e90632 0x11e413b83db0552) (w 0x258c179840f05be 0x185c17880ed004a 0xbd40a785b104c2 0x18a16fc2f70642))) (q (q (w 0x17640fc83d7027e 0x16c432740638b62 0x276c22d89f283f3 0x1e2c3ea84b713a6) (w 0x1f9c3eb87a90fca 0x156c06f83150fd2 0x7e42ed43198a7e 0x3b4031859f0632)) (q (w 0x103c17b8aa50302 0xbc4130861705e6 0x942d882df12ce 0x23dc27989aa80c7) (w 0xbcc20780630cb6 0x944b182df0642 0x16c4130861705e2 0xbcc164840e80c7)))))) (q (q (q (q (q (w 0x16c430b8063064a 0x984178802512c6 0x7e618a843080c7 0xc9417982c90c2a) (w 0x984178802512c6 0xc66400881a85bf 0x1d5a1edc279148d 0x1b6223cc6451026)) (q (w 0x9417981f983f2 0x289c324448b85e2 0x12ee25b85fd0973 0x133e29781c10a25) (w 0x20ac0db84f391ee 0x207441787ad0976 0xb2418a882d104e 0x13ce13c84f28977))) (q (q (w 0x126c2b7811113e1 0x268c2f1838304de 0x1f943f081c10fbe 0x1f7c26d87228937) (w 0x178c1fa89a30faa 0x1224153826f0bca 0x19243ab89c512c6 0x1f5c25b87e513a6)) (q (w 0x271424d87e90f52 0x19243ab89330e32 0x12dc27987e513a6 0x12ec3eb87e90f52) (w 0x122c16482f705ea 0x3b4012896300c6 0x18e16f814f05e2 0x2714244ca290bc5)))) (q (q (q (w 0x1f944e989630eae 0xaf406582828917 0x2141b586ab033e 0x122439f82a704de) (w 0x2a940c4878b0ed6 0x164c25e84bf0fb2 0x122c32386490b2a 0x1f943ef89d31346)) (q (w 0x1f843f387e90f52 0x1f443e387db0f96 0xbd417b80ed12c6 0x102a244c02505be) (w 0x25dc2538433086a 0x12bc25e881f09b2 0x178c4e287570c92 0xab4137827705d2))) (q (q (w 0x141c4158819054e 0x1eb441588250bfa 0xc544168827105e 0x18c07689630912) (w 0x6ac01282f505ee 0x16cc545443383a6 0x1d5a219c1770866 0x270c32383ed0e6a)) (q (w 0x129a244c58b139a 0x4e4221812911ba 0x9bc1f6881b0552 0x178c2f0834906a2) (w 0x206447089c50a5a 0x207c4bb8a2a8917 0x122c3ab8649097a 0x17f428384890bba))))) (q (q (q (q (w 0x20bc3d6882b104a 0x196440c882d104e 0xaf4315448b86ca 0x1f54355845b033e) (w 0x1dac2f583fd06d6 0xf5c51584510f16 0x24ec3ec8aa50312 0x164c25784bd097e)) (q (w 0x1d5c32386490b2a 0x9403182df0e8a 0x1f1c3e881d30356 0x3b43f387e10fb6) (w 0x13e420343d7862a 0xfb43ea82a90886 0x17841a4835104de 0x23844e2852d0bc6))) (q (q (w 0x268c24485dd07ae 0x1ea43f287df13a6 0x196424583150fd2 0x6d40ef81c106ca) (w 0x53c07689630866 0xbd417982f700c6 0x6ac01282df04c2 0x1f640e686ec87af)) (q (w 0xee404284510306 0xef416f814f06a2 0xc543ea80ed0fce 0x1ea4031857109ba) (w 0x20920e6c2f5062a 0x4d2219c7df062a 0xee41da81490736 0x206c04083510732)))) (q (q (q (w 0x1fac40b87ad1056 0x25ec4a181cd0f96 0x191c3b187570d12 0xb7c17a8493029e) (w 0x18c2d886dd0ace 0x20ba040c3bd004a 0x1e2a1ccc7e9062a 0xa9422d8407154a)) (q (w 0x14fc0ef82e70c4e 0x1b5452f858111ce 0x53c04081cd0b16 0x1f9c1cc82df05ea) (w 0xf5c2d886dd0faa 0x1f944e9896300c6 0x9417b80ed062a 0x1f62040c523027e))) (q (q (w 0x116c22a878b154a 0x14fc2c58190839b 0x10cc04085db0bb2 0x1bb43ec84d90e46) (w 0x1f943ea89d3039a 0x3b418a87e70f52 0xe6416f82f5029e 0x16c436e826105ee)) (q (w 0x206012806307ae 0x25dc06f855b15b1 0x20642d881ab10de 0x207c05d86ec8323) (w 0x1eb441585fd0322 0x16c436e8081105a 0x18c0a780ed07ae 0xbdc1cc82df05ea))))))) (q (q (q (q (q (q (w 0x682040c02504c2 0x25c17789b50252 0x17542ed864f0aee 0x6fc0ef85b1066a) (w 0x9e447b84f30a5e 0xbc407689630102 0x98417a82f700c6 0xbcc0fc802505be)) (q (w 0x20c2012c2f1004a 0x92031c467097a 0x1852012c2df0642 0x25e4b1808185e6) (w 0xdb4032849f0885 0x11b417482e7011a 0x206c153807101be 0x140451784fd15de))) (q (q (w 0x258c4bb844d08b6 0x123c094846c8177 0x20741ba84fd1236 0x2ec3778aed095e) (w 0x76413288f71056 0x85417882f50db2 0x208c1cc8963064a 0x3dc31189771032)) (q (w 0x6fc4c182a881db 0x53209cc46d0272 0x3545118075022a 0x209c40281391036) (w 0x12dc260858d103a 0x174c32386d9095e 0x205c41087eb05e2 0x25543a8867f0cda)))) (q (q (q (w 0x1dbc414862b0e8e 0x10cc2a0860c80eb 0x1d20c8c9670b6e 0x1f2c012896305e6) (w 0x209c1e689f680eb 0x1ac36141918322 0xee404f803906ae 0x15041e6807d0142)) (q (w 0x19ec4bd88e70c52 0x64439987270e56 0x206c40b88210f96 0x14e41b980428323) (w 0x1634358853f03d6 0x196c2db882702ee 0x2072021c1c111ee 0x192417784b70252))) (q (q (w 0x80434b895504de 0x18a441380cb0e8e 0x10cc2a088df0aa2 0x1b6409c80050086) (w 0x8ec12382f305e2 0x11a4230881b0322 0x1eb43b7807508b6 0x20a407681810312)) (q (w 0x20843f58399004a 0x25c07b8963102e 0xfb417886328087 0x2894215882b036e) (w 0x35431587451286 0x136440d881d08b6 0x25dc3e5804309b6 0x3ec43540438c46))))) (q (q (q (q (w 0x2bb4257881d09b2 0x113423b84130dde 0x78c47b80b71056 0xbc417a86d903b2) (w 0xb4c5528325042a 0x188c4bb88191046 0x10c0a88a9480eb 0xe644b180750f1e)) (q (w 0x23dc35340438f96 0x1d60d481d903ca 0xb344bb82f31466 0x207408b87fe812f) (w 0x34420580ed9496 0xab440d827705d2 0x113423a84f1054e 0x18e4308864303be))) (q (q (w 0x206441184251056 0x1eb417882cd12ee 0x120c4ab40fb85ea 0x1b6407d88f701ba) (w 0x25c179832505e2 0x23940a64097859a 0x150403e81110a52 0xb5c06884331506)) (q (w 0xaa40da81c10a0a 0x23dc29784f30bea 0x20b43e5896304f2 0x2b3403c89d081bb) (w 0x19b4344814d026a 0x207425b86490ec6 0x44405e899f0252 0x34440b88210fd6)))) (q (q (q (w 0x141c1ce864680f3 0x116c37541918b1a 0x80409c881b036f 0xaa4068807905de) (w 0x16bc2c3407983a6 0xc620fcc39111de 0x103408b84b7151a 0xa1432c81f9103a)) (q (w 0xba417382a3133e 0x6fc4bb807904ee 0x64441381c1027e 0x20a441581b50a82) (w 0x1f2c1cc81c10866 0x1dbc0a7882d12c6 0x12dc3a9814c80f3 0x3440fc881d022e))) (q (q (w 0xa9c156820105d2 0x1a741e741398272 0x206c22d80d506a2 0x20a403e836b0272) (w 0x20b440b88210fd6 0x170a09cc1d3029e 0x9863af89b9079a 0x4e4413858d0c8e)) (q (w 0x258c219813f0a82 0x20b43e583991052 0xd2429f85388273 0x25ec4dc83b90b86) (w 0xb7e32387570ebe 0x5dc2c683cd00fa 0x207218cc5b7104e 0x136c26c881b06fe)))))) (q (q (q (q (q (w 0x4e418c865b06af 0xaf406e882b00f2 0x1eb436c876f0f1e 0xe4c0a78189030e) (w 0xbcc19282f505e2 0x10c15889771052 0xe643e58097105a 0x3ba03cc02512c6)) (q (w 0x196c29d84db0066 0xab43b782770632 0x9940f288f7054e 0x85417886d903b2) (w 0x258c3e580251052 0xdce48283b88273 0x14ea09cc0f70271 0x1dbc23b8319065e))) (q (q (w 0x7941fd810f11ee 0x33c0ec826503c6 0x85417882f50db2 0x4e43c78aa5136a) (w 0x1f2c012882912c6 0x9f447a40cf92ee 0xbd405b844d0273 0x2de2a08977154a)) (q (w 0x26e4324826b0b91 0x23d43a3874d12aa 0xbd43d683570176 0x10cc2a0823b0646) (w 0x10c1588079019e 0xe643e58097105a 0x2ee012882912c6 0x17142e483d308a5)))) (q (q (q (w 0x23d452a864684d7 0x1ca4395895511ce 0xaf42a084bf04d6 0x23d42308a5484d7) (w 0x1cac4aa88e70c8a 0x9ae135860d0e52 0x78c05b80bb0f1d 0x8ec0d481a703b2)) (q (w 0x20ac04888290866 0x10c1588079019e 0x258c3e58097105a 0x9aa05bc399004a) (w 0x61c3d6878f0582 0x1fac05b826d0302 0x150411d88171042 0xac403c80cf0866))) (q (q (w 0x1f2c04b882d0086 0x9441489630732 0x76447b40b78122 0x125437a40bb8712) (w 0x97c519426b8bc2 0x2dc3b7827d84ca 0xac403c80cf0176 0x258c04b882d0086)) (q (w 0xc92021c7cb0732 0x62413e80798102 0x20b42fe882a8103 0x9b40ec807511ee) (w 0x37203ac079063e 0x20a44b188f70da2 0x3ec2fe882c80f3 0xbc436c80791056))))) (q (q (q (q (w 0x53c3b785fb05e6 0x10c4bb808100ea 0x944b183990f96 0x10c04080750642) (w 0x944b1839912ee 0xc9c18f80a28087 0xb2416683db0a36 0x146c193860e80eb)) (q (w 0x22d42fe88ba80f3 0x17f41854081916e 0x3c00986c7126e 0x64a04bc0810012) (w 0xbcc04b40b7870e 0x1d416482cd0586 0x141c4eb40cf8086 0x1d6c46288cd0c52))) (q (q (w 0x37646988d911ae 0xb3445b824d0c1d 0x25541358a6081f7 0x1d143a38719138a) (w 0x22c42a085070c52 0x22d445d8891115a 0x7f42c0424d9166 0x9ae09f851f049a)) (q (w 0x3c12c808b11f9 0x3ec135860f0012 0xb2416182b1004a 0x1af446f86cc81f7) (w 0x4c49b86c70d6e 0x22da135c009001e 0x3ec2dc826b049a 0xb3416182b1004a)))) (q (q (q (w 0x33c02180750592 0x4c0ce40fb85e6 0x67628d8009001e 0x159207dc26301f5) (w 0x10c01280fb038e 0xb24179819d059a 0xecc2e140fb8586 0x26e4126c52714c2)) (q (w 0x1d143a688e10e32 0x163428385410c52 0x22dc45a88bb115a 0x16e413588b11166) (w 0x33c17980fb0b76 0xb0c16682c900ea 0x1d602180250562 0x932067c1b50321))) (q (q (w 0x1cec4dc88ff13ca 0x33c153826f0bc6 0x29bc04b88b50a0e 0x22b445885410b1a) (w 0x148445988b71176 0xc9c2dc85bb0362 0x3ee13880f0819f 0x6cc0078013032d)) (q (w 0xa9c01882f1049b 0x33e06780fb0552 0xc435082930499 0x26c407d82a9054e) (w 0x1092067c2f3019e 0x18ec1b8824d8832 0x179a131c4750556 0x232c4f78507124e)))))))) (q (q (q (q (q (w 0x234446a88d91186 0x9f61e6878284d7 0x1d5c16c89c50bca 0xc1a160c6490b1a) (w 0x26e40a685c30226 0x1cfc39d83550cda 0x179c15e83cd0b36 0x1e9c3c380dd0a0e)) (q (w 0x21f445c88d70f8a 0x9ac16087e9101e 0xc1e49385e481bb 0xc6646689c91191) (w 0xc6416080dd1189 0x234c4e488ce81bb 0x17f446740dd81ba 0x9844f742c191a6))) (q (q (w 0x21dc40488c90a2e 0x163c32e42618bfa 0x5342e187b30226 0x1cec33689b91256) (w 0x141c1e685e70e7e 0x1f1446288cd0bfe 0x1fa4407887d11ae 0x146455e82c104c2)) (q (w 0x1bd206ec26b01ba 0x211445e85fd060e 0x272218cc5410eb6 0xc6446988cf0582) (w 0xd1c1b1826b01ba 0x1c1c25484af098a 0xfb421a843f07ba 0x12dc25c40dd81a2)))) (q (q (q (w 0x225c3df88c70582 0x9ae3f188d311a2 0x1f7c4498a670f75 0x45c0a643198a0e) (w 0xd5e3f087bd112a 0xb6218cc3190bc5 0xc644228783079a 0x24cc4e283570b1a)) (q (w 0x19243b187570cda 0x1e8c1b582608633 0x235442288c10f06 0x226c08b86a884c3) (w 0x274c2fe88cb0f86 0x226a130c31904c2 0x8218cc7c3096e 0x1aac0c88a890d3e))) (q (q (w 0x150428383cd0b1a 0x219c447889506d6 0x13043bb87991126 0x862fe84b7097e) (w 0xf342c68a750bc5 0x1da43de85410a0e 0x862fe80210f76 0x843e084b71131)) (q (w 0x23e2010c2610632 0x233444e8117079a 0x843f487c50f0e 0x98c06e84ad04d6) (w 0x3bc008804900ba 0xd74039802b0116 0xb9c137827701a2 0x6040c4818705d2))))) (q (q (q (q (w 0x23dc15382ad029e 0x74c12981b9064a 0x16e406781a90356 0x10c01286590b76) (w 0x1d8a010c075052a 0x1a44f781350d12 0x33e2aa88428087 0x15042f189c70b89)) (q (w 0xc4c3d740dd8a0e 0xc4c41c42618f52 0xe841ca42638fae 0x211c2fe884884d7) (w 0xc4c4e987e48633 0x20da18cc6410632 0x10844bc410b8216 0xf34189877086af))) (q (q (w 0x9400f80150e92 0x3540a6435d8ce6 0x1dc43c8883700fa 0xa4c31d43938626) (w 0x1f7c4d18298872b 0xc4c42042998faa 0x116c388439b8fbe 0x1f5415c80d9073b)) (q (w 0x7c3c587cd0fce 0x23a1d9c673004a 0xc4c3c888370216 0x23e00a8673030e) (w 0x17c4533840304c5 0x196c2dc8327019e 0x250c499808f09b6 0x258c2a085c30e4e)))) (q (q (w 0x21243398025003e 0x2b84131408f8626 0x6240888127137a 0x4fc04588f1140a) (w 0x8cc0ff82090376 0xc8c2278261046a 0x53c17982f105ea 0x19cc012801f002a)) (w 0xdf42dc81fd0b02 0x33c0ddc9630b3a 0x9400f858b0b1a 0x3cf8ce6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(10,1491104),(11,657604719695413264),(13,133606435250206),(15,16107618416),(16,9298235497168567197742),(17,125730867955240634914242567),(18,1974465),(19,97095365812904748616307336393935014787217562870113478958685339672),(20,8560117965864955469854),(27,1121502422369714342),(29,693282995252667918627511648273),(33,2535581007247497377216003957800977),(35,109412682498185),(37,342298863333408781),(39,594280740356715547851869470750),(47,71938244396500787288752267),(49,309521584107469916310260129817),(58,9298172429181061095470),(60,68613661539609205741576364),(61,1504250109666402311),(63,34155954829757057471791121),(64,1135043461781430389),(65,247603725590029681966163705866),(66,9664061455),(70,11678122127),(71,337600654368625057404935263937432519958557),(75,76171477310752275358351477),(81,8781677105915471716520),(83,5111622834951455229097265597653022),(85,1121523865061089449),(89,562165413822803146531083397763896355340322),(91,264941838201366560630099820550),(92,116560246309013),(93,8966153548904489427118),(103,15704965226),(109,12618090908207934595091),(110,2454458798891753094050231674617904),(111,1013422079767593006),(113,8892402606354472493226),(118,20280677075272578413384448996602813945916785139734),(120,1026919683100868776),(121,9150670557827942441133),(122,1013430877135913114),(125,1026921332368310440),(133,9150548930945954291766),(142,14020647011086079336540),(156,299616552525263442422014541841),(157,8154433759264942268552),(159,16242229475),(175,123154966519841),(187,16242262243),(191,36271648796553706417479720),(194,7261830578286269596016752739024902),(200,309520072913373995512789524518),(201,19948973322278186973741062),(202,131956429430928),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124806650757288),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,69520355895311878990446726),(217,107214464712872),(219,36573843430028457046908950),(221,15839617206),(225,1121523865061171383),(228,8781690634856295686279),(230,6420192083717357494302),(231,1504264404458881038),(232,26297162202972728093491217),(234,9298240000218438680622),(243,1117015863091470423),(247,1342097980676988938),(249,5050926655077125077272603241701406),(252,41875550227429857472329841547200905355),(255,1062978716488294539),(257,1053937981860438154),(260,1040428282691272873),(264,869295345208991904),(265,869295345141883040),(286,616567892894588977933727752392),(288,123616834470152191827386402),(294,1135041812513841332),(304,12215091228),(305,14631223386),(307,8781627543777904312454),(308,123706736386193),(309,128656887865482),(310,72542670448848202592682128),(313,9150449800622499168281),(314,37783211976013254595633190),(318,1089950282312196177),(319,95667310641286),(321,15975402816179129434132),(322,9298240007917839073450),(324,6494042137350181625991),(332,108207790133609757563224094),(333,131955691233424),(341,41875732786451682386022610692290052240),(346,4612194984015260000282),(352,9298249016208954138736),(361,1515673),(362,1085464278964977830),(363,116009685147786),(364,37783212016548400826384464),(367,4685796217516326582321294019788814),(368,9187577558973266985127),(369,76171182144862937689718954),(387,1715935237420761138),(389,8929034874177625145458),(392,69521647212432485109850214),(396,1117025760709681269),(403,16040878255),(404,12765709898993713258522),(405,12765709898993713274909),(406,125903880405126),(407,119311374540934),(408,1026940026280878283),(411,8560298174177856389209),(412,13577348635934797389872),(417,1071985919300223194),(418,9335174029561080512725),(427,41875732793879927379801613684080050376),(429,1040432130981970062),(430,12214992977),(431,7932924193449306013726),(432,126457260597382),(434,76171219038350535755694252),(437,4464575976733182926862),(440,70428415494743934782554306),(441,202865264607246),(442,1013431976714641568),(445,564559297937638673671957897362),(447,309521584070549423607439925273),(450,1135041812513890484),(452,8966153548904489402536),(453,203967796510828),(457,708166386717886369043767877658),(458,136903694680245),(460,16912859260),(461,15436529766),(462,36574175471421785026797590),(467,37783396461465087638741017),(470,995390086119030925),(471,1873554626503786534),(473,9150548930945954406430),(479,36574286205938771480215602),(481,1094503367748239538),(483,3394610777815276273678),(487,12214837357),(488,13577348635934058946608),(492,1071953480082833547),(493,9298276039463032791223),(495,1071953480082710663),(496,968375087236792473),(498,12802184519386679918606),(500,134705611301043),(501,1013428126947156118),(503,72239774645400428595101722),(505,1080992019110232241),(507,3514715),(508,156546505898356639173873874174679359504390),(509,100616656593031),(511,69521425955105635021537414),(512,871568124268244830591187165214),(515,5111781311527983547725648088006686),(516,981902380739747986),(517,1089988771796639890),(518,1089990970819895442),(519,1026919682765324456),(525,477900169424069408243508256798),(526,68916963058810219499421850),(529,1035943925054292115),(530,1135041812513849524),(536,98967590600734),(541,106114147655710),(551,100067639132328),(553,2535581007851665260734022372622370),(556,34760233285634986286137366),(565,1139547611097038878),(567,9187505488733838868674),(568,869295345343209638),(569,8412728726839155589314),(572,37783211994029852128403482),(575,76171514204269013099806900),(576,9187505488733100589209),(587,8191327261708562120734),(592,71939498793112749145948328),(593,101167352135815),(602,3039579),(614,71938244396500788295458962),(615,5111781311830583937523975525310631),(616,106114550038574),(617,202868284883052),(618,11252964273515818975266),(630,2535581007247682056356713288040480),(631,12618009843415447429145),(633,623996742166819328860989325481),(644,7084297404314104045593),(646,16443654365),(647,1135043461982863540),(648,1071984816164249742),(649,15705358563),(651,2535600817311215543840439949131810),(663,9298276039463032750258),(675,34154847844938411757674510),(677,71937727887666722817318942),(678,13282196222757367775272),(687,1715933586945441824),(688,1080992019110232232),(689,623996741945458426917663637672),(690,74962256325246109491724454),(697,1504258906229702670),(700,15503966383),(701,999919527894007947),(703,999917328870269063),(705,76170591776981236353024093),(717,35063091988392191936053318),(718,129758144315567),(720,101167352078502),(721,123158188392481),(722,284755528844466903997535723546),(725,1080994218401956012),(726,968374537145409671),(727,1135039063399170220),(734,188571210792974),(736,227054520418318),(741,999899184579264566),(742,8818512056613516525702),(744,3121495),(747,4612208498113818263600),(756,309521584070648513799190675530),(757,8634076146574324023500),(759,788223404620783751),(763,9298276039463033012434),(773,72846562218808183874715694),(774,1657386792259026961),(776,616567892451844588970341572791),(777,475412499994156857765616943118),(778,7121276478999942758446),(779,132507124932784),(782,828762947891355783),(783,1094495120404332698),(784,552179897212756986745675104394),(786,68007981005049546466902045),(799,1121520015226888345),(801,1121530462130938039),(806,36574175471427834488602680),(814,2028448957264014187361744988487686),(815,100616455241875),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,37783396492986990253768733),(820,1661864000386105376),(821,1715986363503575072),(822,3547423),(823,1878069771674411100),(824,14499591230488700059682),(825,1573046),(826,3350797),(827,788210208870621214),(828,15385147569556775780426),(829,3547409),(830,3514649),(831,3547417),(834,3416349),(835,3514653),(836,3547421),(839,34156139337730741036646417),(841,129204361674894),(842,14647165183078376472610),(843,15385107005820423782420),(844,1589839395522699356),(845,118209782268051),(848,75264635363083714307678375),(849,202865264640014),(850,3350827),(852,4612194984015327617050),(853,14942313105852063088706),(854,80273610948638),(855,5111781309110205695449041855774750),(856,4612231017761222754360),(857,864790096045736000),(858,3547457),(859,1035908187906162790),(861,37783101309053011197304846),(862,1080944184179867760),(863,1103514963975757970),(864,15052993570294320398402),(866,702641815480746012),(868,7084360468456138932288),(869,1094498966211616915),(870,1053922586415644778),(871,12987016787981905403921),(875,72844938756707061037490322),(876,810743601982406702),(879,1121520017039089872),(881,824256049930616982),(885,3837386686477556301846),(886,4612208489316382670877),(890,114852565094406983399596124),(897,133605831123122),(898,130848326893598),(900,36573843362474464784089110),(901,1558304301049856026),(903,309521584107551012444399435864),(904,36574175471422336863240214),(907,1085498367919333552),(908,3383659),(909,3416427),(911,999920078252826651),(914,190770234048526),(918,13208413754460270772294),(919,8966171562752638926986),(923,1616856045618741298),(924,34155954870290006558375958),(928,1139516270921973824),(932,869283246352506910),(933,133602609111123),(935,37783101309060160170836038),(938,601710796931258440068520034334),(940,963853893275631759),(941,9298276032309361516649),(946,12765709907790410276893),(950,3039567),(954,15237555602568321359910),(966,684627416971264024),(970,106115020226720),(971,29319808829433623911571482),(978,864770300876300352),(981,1715922041670615066),(985,1504258905759424519),(986,1135030266030686301),(996,58639691477378641496719494),(1001,9187523484988258820246),(1014,8560113505146147233822),(1016,3948040130967424344078),(1018,864771402066083904),(1019,4612208489316382646289),(1020,963869287847886934),(1021,981864992377716826),(1022,1008886590141939808),(1027,1878051077896093722),(1029,1058466873409683595),(1030,9002839832431151603742),(1032,1135006073687965820),(1034,29319845722928921511723030),(1050,1085466478122491934),(1077,73148203431966121018425546),(1081,39549157744366023161490262293113553030),(1089,1508768004824498224),(1091,9298249001915302977622),(1133,1878069772211347548),(1136,3383655),(1137,9150666047626010296409),(1139,3449209),(1140,1657393389933232205),(1141,309521583996834513706558095408),(1142,70730351792736861997449354),(1144,100065357152390),(1145,299615645461932312132019552281),(1146,13872496542763753201752),(1147,133603012305062),(1148,264946674421090795667916505102),(1149,4612172460519363706909),(1150,71939498851661743459262606),(1151,3481959),(1152,136904768422005),(1155,828762948495417479),(1156,1116991675178483832),(1158,12987016787981636935697),(1159,8781690634858845749382),(1161,1121502421899804825),(1162,3023207),(1164,8154325639884241059904),(1166,8781695141208057634991),(1167,10537107520),(1169,3121505),(1171,3121523),(1172,3514721),(1173,3481935),(1174,1085473625417785504),(1175,3514703),(1176,76171514204269013838307544),(1177,3383643),(1179,1134987379708313724),(1181,122060556427459),(1182,3449175),(1184,133056947904739),(1185,3383639),(1186,3088727),(1187,5111783787408652626005325860470993),(1188,36574286084332233813327894),(1190,1121530462130856117),(1191,31133418919791602235080726),(1193,67706967170390784600113296),(1194,3416445),(1195,9187573042176412975271),(1196,963876435008340014),(1197,9298028306845622304814),(1200,1490991),(1201,1491118),(1203,15973753047),(1204,133606032556210),(1205,1071985915743035558),(1206,122060220686486),(1207,4169450606599229603872),(1209,1121523315305275561),(1211,123709353738286),(1212,5111783787408652626005325860470984),(1213,3383631),(1214,1035945574924869696),(1215,3579064711052024610830),(1216,3416411),(1218,34760011924706101771681818),(1219,12618090917005437370455),(1220,31435871735624143372337174),(1221,37783101309060161311834200),(1222,1121523865665331384),(1223,188571613446158),(1224,64680778336666088837922830),(1225,1044962120432017583),(1227,8929088872837496332352),(1228,1573038),(1229,130857387450534),(1230,13208413754460270542886),(1232,529896368500471543287483908110),(1233,1089999759597133854),(1234,8265123215508995563547),(1236,1035923583082487942),(1238,614091106047893552814687125672),(1239,8781519474430888452238),(1240,16711983288),(1241,101167351906451),(1242,101167351931027),(1244,3481969),(1246,15033876576),(1247,130857655943341),(1250,3383667),(1256,16616688715103144019930474951534026758),(1257,1135043453391888414),(1258,3416435),(1260,3121521),(1261,1711436585998639196),(1262,14020088509751603503133),(1263,1071985919098314891),(1264,1071985919098216587),(1266,3481963),(1267,130853629173902),(1268,999917328065019987),(1270,71939646493174924548374592),(1271,1711436585461702748),(1274,8966117537701804040339),(1275,13577366650333239574576),(1276,3449191),(1277,68917073748282960992862402),(1279,8560262133286209257536),(1280,70125667395848190443806784),(1282,133602072543379),(1284,9187505493132019597506),(1285,9150449853405299318936),(1286,1697914241036337190),(1287,76171514204269013838266580),(1288,36574286156395326617550880),(1289,13872496542762007986201),(1290,9002983991055238496320),(1291,75264635363109006095352008),(1292,1121515066820534441),(1293,1589839396059635804),(1294,69519986937908557633470598),(1295,3039575),(1296,34155991763778151360233489),(1297,3122240455364105195389349438561857214248787978),(1298,12618090910408166268950),(1300,101167352037427),(1301,8892357587952331268290),(1302,133602945056918),(1303,1013431976446238880),(1304,74961702850856956909060248),(1305,869290397138223150),(1306,133602945089690),(1308,106115221528736),(1309,106114550399022),(1310,15532703509397612847192),(1311,12987016787981636993041),(1312,15369437304),(1313,2072750),(1315,9298276039463032791218),(1316,1071958427885191337),(1318,133605831098551),(1319,5111783787408652626005323712725159),(1320,8892402596457995182222),(1324,8892402596458196713614),(1326,190773656911964),(1328,13356005721448725102666),(1329,1058470171877171338),(1330,29319698144468883111936022),(1331,12765628834750780399645),(1333,106115087269942),(1334,8634076146023963771018),(1335,134156727894199),(1336,8781708646507972477098),(1337,1585329197751697440),(1340,1425565),(1342,13208904641871515795486),(1343,1135012671227568284),(1344,824252201505603735),(1345,1094503914349478027),(1346,873796744135131270),(1347,8486502191235264069775),(1350,8486502191235264069766),(1351,134156727763127),(1352,1094498968963571890),(1355,8781695141208057634985),(1356,226507784880236),(1358,3514711),(1360,1040432681274695830),(1362,123706736386201),(1365,8929093426470473384082),(1366,1049460773398061206),(1367,999917878962176135),(1368,9187577545775906037912),(1371,15772401839),(1373,833262149740863630),(1375,1071983720074961031),(1376,58639654561363699512197254),(1378,599230082477750450636423577739),(1379,8486331036855090659496),(1380,999919527356743773),(1381,1711436585663078507),(1382,85837127803393394184757267),(1383,15772475614),(1384,13651113095330943262770),(1385,9003105614084372316335),(1389,3579064705551916212238),(1390,29319845686892974311727121),(1394,1585320401054203921),(1395,1058473471284658342),(1396,8929205985121787617370),(1400,106114416181278),(1403,5111781311525474403186864887676953),(1406,1121502421899878560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd761ae81891379 0x7c00a83b7039e 0xd720e7c673004a 0x9400f80150792) (w 0x23c1d9435d8ce6 0x196c17084b709b6 0xbbc07a83e904c6 0x6240c3808b00b2)) (q (w 0x54190835d079e 0x98411a8233005a 0x16bc1d5857505ea 0x82409f839b0376) (w 0xbcc17182f1089e 0x19cc01289630b72 0x157c325408f8c82 0x23c4de84bd0377))) (q (q (w 0x540a782f504c2 0x19cc01283cf003e 0x23e00a86730646 0x268c2838313108d) (w 0x268c1cd43d3819e 0x74103819287af 0x73c1da856d0b8e 0x4644bd87191372)) (q (w 0x1aa43ab875f0236 0x7c4b084b713de 0xd741e78673004a 0x7604780cf0706) (w 0x274208cc2f50ce5 0x4d409980c90196 0x13402881ce8237 0x47c0018682809b)))) (q (q (q (w 0x18f422681008007 0x2c406481370132 0x1f9c08d804d0006 0x8241cd85410f66) (w 0xc8417982f1089e 0x6240c3876b0f16 0x8ec0eb853f137a 0x24a42e385c314e6)) (q (w 0x19fc344897b1372 0x1d8c3ab875f0ec2 0x540a7896313de 0xf3c3398025003e) (w 0x1f1c1ae808f019e 0x464130801d0fb6 0xd443a7404d8fa2 0x17b4201880d0faa))) (q (q (w 0x31c1048aab0736 0xbc4191844f06fa 0xbcc07a84a70642 0x7c00a896305de) (w 0x23c0678673004a 0x12bc00e826306ba 0x98402684bd137a 0xc62063c7d10232)) (q (w 0x12bc04782990dbe 0x98402684bd137a 0x191c39388e10232 0xd742e1872912aa) (w 0xf3c3398025003e 0x75e20185f08327 0x75c3ea83510165 0x191c2fd81930bbe))))) (q (q (q (q (w 0x170c393872912aa 0xf3c3398025003e 0x98c3e3835d019e 0x98402684bf003a) (w 0x148c28987d10232 0x25408040b3811e 0x26e433185c70192 0x1ba437280770cfe)) (q (w 0x3640bf842d1322 0x1f9c36086df0faa 0x2cc2a085430a8a 0xf3c012801f029e) (w 0x1f343ed87c706ba 0x1dac25f84c1095e 0x26f40c3878b0312 0x464130804d097a))) (q (q (w 0x1de00a86730fa2 0x1dc04ac5790fbd 0x26f44b184fb089a 0x6402684af097a) (w 0x31c093812911e2 0x464130801d04c6 0xc8431e40778fa2 0x2ce3ee834706ee)) (q (w 0xfb432385d1085d 0xe8450b84a50bf6 0xecc1a880b3067a 0x1f5406c85790736) (w 0x1f343ee83cf12c6 0x12bc49d81870f16 0xa6c27c801d04c6 0x12f44de818900ee)))) (q (q (q (w 0x1f4408c8261009a 0x2ce3398025002a 0x1ac2080c403155d 0xc643f385410572) (w 0xf3c3398025003e 0xe6c4a3817f8f9a 0x258c320865b0b76 0x4043ee8673004a)) (q (w 0x1dc27c829b0166 0x31c093812911e2 0x62400e8263004a 0x12f44de81870f16) (w 0x1f4408c8261009a 0x26f426c80150ce6 0x74131804d097a 0x1363e8811904c2))) (q (q (w 0x24f41c9871f085d 0xee436d86d50cda 0x20dc06a877100fa 0x172a03bc3130f22) (w 0x258c41b807706a2 0x98c26c835d029e 0x540c48187003a 0x46413084af0ce6)) (q (w 0x1de02683131066 0x2ce08a81130cc5 0x14941c381ef0ad5 0x171c2e181cf0486) (w 0x1a4438d89b91256 0x9400f89610d1a 0x2122063c35d0ce6 0x11d41c388470bd2)))))) (q (q (q (q (q (w 0x11243318403089a 0x53406880d30896 0x1b0435280b3018e 0x53c1a4834d06aa) (w 0x33c1e78025003e 0x1e4441e87ef011e 0x6243b8807d030e 0xe6c25f84c1002a)) (q (w 0x98c26c80770af2 0x19cc08c8261003a 0x258c02683131066 0x212423a82aa818f) (w 0x17ec29f854103ae 0x255439386470b86 0x31c1dc86d312f6 0xf3c012801f0c82))) (q (q (w 0x1dc403e883f06ba 0x144c1cd80150312 0x98c26c80770af2 0x19cc08c8261003a) (w 0x258c02683131066 0x2634424401d811e 0xe6c1a88541106e 0x14fc1908a6b0412)) (q (w 0xee42e385c30476 0x1d5c3af897b1372 0x1dc403e801d13de 0x7c00a89630312) (w 0x33c1e78673004a 0x134189835d011e 0x13634c8a72803b 0x98400e89bd097a)))) (q (q (q (w 0x53c04780cf0232 0x19cc012801f002a 0x540a7804c803b 0x33c3398025003e) (w 0x1364b1801d03fa 0x13425e82f504c1 0xf3400f404d8ce6 0x26f40c48771004a)) (q (w 0x1de00a8673009a 0x149442085bb0a69 0x14fc282842f0692 0x24c0a6408f906e) (w 0x136425640c7826a 0xfb4063811704c6 0x258c41b80d5011e 0x60413087cd029e))) (q (q (w 0x61c3c881890ee2 0x98a047c0150ce6 0xe6c1e9861f0706 0x258c04784db0af2) (w 0x171c2e1837d019e 0x1c644dc856b0ada 0x1d7c33686891286 0x7c4f787630eae)) (q (w 0x33c0f683cf004a 0x26f44b1801d03fa 0x23e03b8673009a 0xff418c8475141d) (w 0x129c41f86410806 0x170c29f87570c8e 0xdf42b687190e4e 0x98c25784d90952))))) (q (q (q (q (w 0x604130808f096e 0x7b400a804d137a 0x258c00e81fd019e 0x9400f8077079e) (w 0x18dc08540c78ce6 0x20dc06a842b089a 0x191c29f85fb018e 0x24f439387570b86)) (q (w 0xfb42b6871d0e32 0x136425484a706fa 0x23c25784b704c6 0x7b41e78025003e) (w 0x258c00e81fd019e 0x1e440c082610f9a 0x19cc02689bd030e 0x741758077002a))) (q (q (w 0x1e2c06b811a809b 0x26f40c0818704c2 0x540a7867309d2 0xc4c3ed87c70fa2) (w 0x15e454883d680ef 0x1e2c17680d90faa 0x98c0c384d90952 0x19cc25e84b7137a)) (q (w 0x258c00e81fd002a 0x12bc282804d0626 0x137409284a8811f 0x36425887d504c6) (w 0x5ec0c0878b137a 0x1dc257808f04c2 0x15b42e3837d048e 0x1c644dc89290ad6)))) (q (q (q (w 0x1d5c3af87610d12 0x9400f80150ec6 0x33c0f683cf0ce6 0xc4c4b1801d03fa) (w 0x11d45584077809a 0xe6c28981d702fe 0x1e2c06c87d50af2 0x26f4131818709b2)) (q (w 0x46413084bd096e 0x544f786470bf6 0xf3c3398025003e 0x258c00e81fd019e) (w 0x1da047c04d0626 0x7c00a808f0e92 0x1341898673004a 0x1d8c344813280ef))) (q (q (w 0x12f447d89ef01f2 0x60c4de82610f16 0x1dc3b5818902fa 0x9400f8015029e) (w 0x7f406783cf0ce6 0x1341898963003a 0x35c1c1800280ef 0xc4c05887c70fa2)) (q (w 0x1c642b68051009a 0xf3c0f6808f0eae 0x258c00e81fd019e 0x10044de407780ee) (w 0x9400f8015030e 0x2c602683130ce6 0x24a405880770f15 0x134189808f0ec2))))))) (q (q (q (q (q (q (w 0x26c04c85c680ef 0x1a1c33e80ff026e 0x1c641c1856c811f 0x9400f89ef0eae) (w 0x33c1e781ed0ce6 0x2664b1801d03fa 0x46c123835d13ed 0x540a780990006)) (q (w 0x1a1c3ed87c70fa2 0x7c4f7875f1372 0x7f40678673004a 0xc4c3b58963003a) (w 0x14941dc4003809a 0x171c2e180930a9a 0x1c541a3836306ba 0x12a433884c3098a))) (q (q (w 0xacc15c82b709b2 0x98c005811100d2 0x23c40998137011e 0xc05780c9159a) (w 0x1f1c3ee81fb029e 0x24bc34380770fb6 0xdf42b5875f1372 0x27bc3ab87190ada)) (q (w 0x7b43398025003e 0x740fe80cf079e 0x134189876b12c6 0x5409680f70316) (w 0x14403381348007 0x8c14b8a2280a3 0x170c355836706d2 0x91c04e8093033e)))) (q (q (q (w 0xe43af89b912aa 0x1d244fb402380d6 0x334065802300cf 0x1f4409a81330086) (w 0x19f403b87db0f8e 0x144001875f1372 0x27bc3ab87190ada 0x7b43398025003e)) (q (w 0x740fe80cf079e 0x540a7868712c6 0x8e02683130ed6 0x1a543408383023d) (w 0x23c15982b70087 0x9400f812f00d2 0x1f6c3e380cf0ce6 0x53c34380510626))) (q (q (w 0x10a034c001002a 0x9400f82470486 0x19c3ed87c70ce6 0x8c03481370196) (w 0x1dac02880030002 0x1341898015029e 0x1d7c4dc868700ee 0x27bc3ab87190ada)) (q (w 0x7b43398025003e 0x740fe80cf079e 0x29cc4de400192c6 0x7c00a814f0312) (w 0x13a2001c673004a 0x9840c089bd07aa 0x53c001876b0002 0x19cc012801f002a))))) (q (q (q (q (w 0x3d2000c04d0626 0x7f40fd82eb04d6 0x136427d8963003a 0x252011c44d0007) (w 0x1aac0cf824311d6 0x40c08280cb007a 0x540a782b90076 0x33c3398025003e)) (q (w 0x1f444b1801d03fa 0x13418987db0f8e 0xbac20e403b80ee 0x120c3ea842b07da) (w 0xec3f3800308ea 0x62426c876b0046 0x12dc25f89bd04c6 0x425784bd0982))) (q (q (w 0x7400a867d153a 0x13418987dd0ce6 0x608c826100ee 0x7426c82eb0951) (w 0x12dc4de800384c6 0x27bc1be84af097a 0x439087610ada 0x9400f811904c2)) (q (w 0x33c0f683cf0ce6 0x64b1801d03fa 0x60413084b70005 0x1c642b6837d002a) (w 0xf3c25781ed0df6 0x437e895513de 0x258c00e81fd019e 0xe3398025003e)))) (q (q (q (w 0xfb426e84ef0fa9 0x98409284ab0952 0x26f425884bd04c6 0x27bc1be84af0006) (w 0x250c38c89550ada 0x7c00086fb0dfa 0x7b41e78673004a 0x258c00e81fd019e)) (q (w 0x19ba000c04d0626 0x26f413086fd097a 0x1e2c0c3817b0162 0x33c02683130002) (w 0x9400f801d03fa 0x63398963002a 0x1043ea80e70219 0xbc43f3843108aa))) (q (q (w 0xe226891305e6 0x76132825f15e1 0x53c0b787cf0006 0xe16984e909ca) (w 0x10c200ec01d0649 0x9c40dc854b049e 0xa00fc2a9055a 0x1a64367876b0792)) (q (w 0x4fc2c040038002 0x8e4cc821b038e 0x3ec17181c1027d 0xbcc011403b84f2) (w 0x9e43ee86410076 0x9a011c2010002 0xb64222858b0b2e 0x117423185410faa)))))) (q (q (q (q (q (w 0x293c3f389d308aa 0x16e42db89990fbe 0x1f7432080230cb2 0x9c4137844d05a6) (w 0x415182790fca 0x9e3c585bf0fc2 0x266401dc2f301f5 0x9c35681c507f6)) (q (w 0x1e2c16989b50fba 0x2a7421740278002 0x17943ef873d06a2 0x1f5c26f83f5159e) (w 0x109435f84211016 0x1f543f2863b0bf6 0x1f5422a87e7007b 0x34407280e70d5a))) (q (q (w 0x9e41388027055a 0x26d4226864104de 0x1f841e482d30002 0x9e3ec878b0006) (w 0xa4c2dc8389149d 0x18ec32d8acf03be 0xbbc09484df0052 0x1ab422a82010fce)) (q (w 0xa9c1f080e50faa 0x11344da80270552 0xb4c3ee80010c82 0x1e2c00187e10b7e) (w 0x743e740278fb2 0x1fdc0a7816f0ed6 0x743b540418dda 0x1f92021c14f02da)))) (q (q (q (w 0x1361f683f50bea 0x10e0b780430f9d 0x10442fa83f90fc9 0x1f6c3e387d107da) (w 0xd4c02488150bf6 0x39421686ad0696 0x165c4da82a901a2 0x1bec4a1804111f6)) (q (w 0xf843ea804309ce 0x146000878b05a6 0x293a033c3910af5 0x1a607282ad0396) (w 0x190452785b70045 0x413882790fba 0x196453884808047 0xe444058067007a))) (q (q (w 0x289440a87d707da 0xab406880e70faa 0x1ab400882010046 0x286c4a187e700d2) (w 0x1f9402184e70df6 0x9bc13c827104ee 0xc3f0802700a2 0x1f7400086410b7e)) (q (w 0xe3c582d30fb2 0x14fc23d859d0531 0x175431d81c700ba 0x20d44e982d5046a) (w 0xb4c13c82710fca 0x944cc81fb0b6a 0x8e32080010bf6 0xbbc02681290fad))))) (q (q (q (q (w 0xaa43ea80d1102a 0x17ec470802307c2 0x23ec37686fb0b16 0x5bc169800109ce) (w 0x944cc81fb0f9e 0x18ec2fd82748047 0xa43ef87e70a7e 0x1f540da81c708aa)) (q (w 0x266416983e1054e 0x9e000844d004a 0x424022833f0171 0xa8c0dc818f021a) (w 0x9c441a82d50a96 0x7ec011844d004e 0xb4c0008005001a 0x26642da87d9025a))) (q (q (w 0x241c3564023804a 0x26640118029936a 0x400187e3004a 0x472001c78b05a6) (w 0x115437e87e712aa 0xab407387d514e6 0xf6000844d05a6 0xaa4022c2fd01f5)) (q (w 0x1f8c01e81b91502 0x7ec09182d30fba 0x6e4022403d8002 0x9c138883505aa) (w 0x40fd87dd007a 0xf64ec89f6804f 0x16d4528404d93de 0x16e409f828480a3)))) (q (q (q (w 0x1f8c02687e11506 0xc6c043835b00a2 0x138c20d87cf0b46 0x19040fd8027029e) (w 0x48c3c587d90002 0x106a013c0030f52 0x4013899902f6 0xc3d4878b0fb2)) (q (w 0x19e1ad813e804f 0x2a0c2dc828500ba 0x13b42c587e10b3a 0x168c1ea82490d1e) (w 0x1f6400086410ed6 0x1f8c4cc81fb0f9e 0x11602282ee80d3 0x48c00687dd014e))) (q (q (w 0x6e4022406b83f6 0x1f74034883505aa 0x48c4cc81fb05f2 0x5e403540698002) (w 0x9c17a899900d2 0x1e2c16980010c82 0x2013c0030f52 0x9c3c582d30052)) (q (w 0xe00187a914f2 0x9e2c289410b0d 0x1a612f826501f5 0x114c4a1834f0859) (w 0x23ec1f886050df6 0x115c40a804109ce 0x101c2ab87d50fbe 0xab40f580d101d6)))))))) (q (q (q (q (q (q (q (w 0x3ec0e981bf007e 0x1f74320806905e6 0x943f187c70fa2 0x5a400082790fca) (w 0xfe00187d90f52 0x276c32489010fcd 0x25542e4853f00d7 0xf5438086fd1372)) (q (w 0xfc3b586cf047e 0x1f2c3ec8a790f52 0x1f944cc80250fc6 0x2bda01fc00104f2) (w 0xac416682c90876 0x43208279007e 0xfe4cc80030fb2 0x2416481bf054d))) (q (q (w 0x1f7400082f105e6 0x2664356803f0d5a 0x1bf44aa806a807f 0x1dac47b86cf0fca) (w 0x10c400e81d903ca 0xbc4179831f0646 0x1f640008a790f52 0x1ae4cc80250fc6)) (q (w 0xb2400180f712a5 0x266417982f10862 0x141453e40778002 0x9e42f9801b043e) (w 0x26e43f2854907a2 0x286c2fd851711c2 0x139c37686fb0e02 0x1f1c3e8800108ce)))) (q (q (q (w 0x10c40e981690f96 0x16343f082f305e2 0x6e4cc80250fc6 0x3bc2c3838f08dd) (w 0x155c47b82ad027e 0x1431d863903be 0x1b409b408f8022 0x1b0434480cb0cea)) (q (w 0x119422f876308a6 0x23c2fd80410c92 0x16643f0801b0fce 0x1f742c5858d0b2e) (w 0x1f8c3ed87c70fa2 0xb240e98049004a 0x417982f10862 0x6ec07b899902d2))) (q (q (w 0x943f180770122 0x5a4035803f1332 0xbd400187d90f52 0x2f4177403f9332) (w 0xb24036c2a900d7 0x9dc17882f30862 0xfe4cc8001007e 0x17ec3f385f5149d)) (q (w 0x115c47d86ed0036 0x3a406081c10faa 0x5a416482a9054e 0xbc417987a90862) (w 0x943ee864105ea 0x1f6400082771332 0xf6c3f2401b8006 0x25542b586f50a0a))))) (q (q (q (q (w 0x190437d86fd0e32 0x23e2c687e70002 0x5a4049c2f50f51 0x19ac05440959332) (w 0x15c17a807713de 0x80c0ec81dd00b6 0xa9c17882f30862 0x266401287e30002)) (q (w 0x1f64001803f012a 0x15e01f82e70fc2 0x9e447b80310551 0x6fc07d82a880b7) (w 0x1ab42d080778062 0x402b820103ee 0x6e01f801b0fba 0x7dc273808f0fc1))) (q (q (w 0xb243f3843108ce 0x25400d82c3059a 0x943f1803f03da 0xc3ec80011332) (w 0x6e0e286ac8007 0xd6c015805d0d59 0xdf43aa813f1542 0x7f410d859d0b02)) (q (w 0x15ec3eb403f8b72 0x10dc1be83830d5a 0xa642b480eb086a 0x15e2b388e10e32) (w 0x17141e282410d81 0xa9a047c8e90b86 0x1f7421880fb058e 0x26610a8232812b)))) (q (q (q (w 0x26e0f881c70b76 0xbc404ec2f30861 0x2a631c81df014f 0x2be01288351331) (w 0x1daa058c2f31331 0x24bc1dc83cd0cee 0x1f5414c83510e26 0x14fc13b829f155a)) (q (w 0x1ab205cc0730fbe 0xbbc01580bd00b2 0x29bc05c80c7855e 0x19642dc83270c76) (w 0xde410a82330462 0x2c40f8809b0ac2 0x27da04dc1a70fc6 0x9240b887e90cd2))) (q (q (w 0x21c3b582ff079a 0xa644f485e68163 0x172439388e1138a 0x2243b583cd0492) (w 0xa7c05886ad005e 0x1e2c063826f04ee 0xac416987e51346 0x18e43f08a6f0f9e)) (q (w 0x19642dc832705e6 0x7c43ef82330462 0x2e604d87e3042a 0x3262b587191531) (w 0x3363f0858d1346 0x7a40d08277054d 0x33e29b899b157e 0x264c22d83491291)))))) (q (q (q (q (q (w 0x10c416881e90fce 0x17e414685fb0a26 0x3a406087d50bea 0x28b406883df0d5a) (w 0x7c40fe867304f2 0x1e2c158899903f6 0x116c38440d385a6 0x3a43f380d10faa)) (q (w 0x1ab41a480950cbe 0x2afc29e80cf0a7e 0xb4c3c582b10a6e 0x35e1468430819f) (w 0x1f8a06cc99903e2 0x18b42c585410baa 0x250c4f287450ad6 0x10b207ac7e70dca))) (q (q (w 0x1f5422d80f50fda 0x7b432f80e901a2 0xb4c3c582b10fc2 0x5dc06787df1346) (w 0x19cc0f881fb046e 0x1f9c069899903fa 0x29b207bc0d903d2 0x1f5c1f687d909b2)) (q (w 0x1fb44c3842915b6 0x26640fd81fd0ce6 0x1ab417385ac81f3 0x3fe339899903f6) (w 0xac431582fb13a5 0x6e406b41018fce 0x26640f880ff01ee 0x7a406c40d78ce6)))) (q (q (q (w 0x144c14785f281ff 0x34c0dc81c70862 0x7c40fe867304f2 0xb1c06b40d39332) (w 0x19cc0f881b90862 0xb4404a41039332 0x19cc08180d7020b 0x3e206bc99903e2)) (q (w 0x1dac157817105da 0x1ab42a580f507be 0x3dc22d81a903d2 0x268c08287e701b2) (w 0x8dc03980cf0fbe 0x7c40f686730f9e 0x1e2c15887e103f6 0x7f42ef817705a6))) (q (q (w 0x33e06b87d51332 0x1d1447087ed0a59 0x1f9c22d80ff0202 0x10c43ef82c71346) (w 0x33c0da81b9038e 0x26640fe81f10ce6 0x1f542ef82d30f16 0x29244cc40cf81ae)) (q (w 0x259c3ec40d78592 0x1e2c22d84670faa 0x276161809c81b3 0x291c3f289d30199) (w 0x7c411680fb020a 0x16e432087dd03da 0x1f7c2da87e3064e 0x33604e89990b76))))) (q (q (q (q (w 0x1f64150896d08e5 0x1fb427582310faa 0xed411d831b00e6 0xf041c089f7076e) (w 0x199422686c1072e 0x14fc2a185450c6e 0x24bc4948727011e 0x18142b587210e32)) (q (w 0x29bc3f289a30c06 0x1f1c3e887dd0bf6 0x16344cc87cf0fb6 0xac432086af0fc2) (w 0x32628380c8811f 0x4a435681c50511 0x9241c1876b0fae 0x1ad438c831d0ada))) (q (q (w 0x1ea43b1875702ce 0xbf410a80c50c8e 0x3243f28a35149a 0xb4c3c582b1011e) (w 0x1f7c19386590f9e 0x16e43f0858d0b76 0x8144cc85b50fc6 0x31e0638230811f)) (q (w 0x1ab409483290fad 0x1d5c49980c7038a 0xfb406286470f52 0x293417e82150222) (w 0x16341938279146a 0x16d43f185b90fc2 0x32c088813081eb 0x9bc041804b05de)))) (q (q (q (w 0x91412480530702 0x271418e85690bc6 0x59c35a86890e32 0x191c3d487630eae) (w 0xac43ed87c705fa 0x163418682d30f16 0x3d43f289a3040a 0x1f842da87e30f9e)) (q (w 0x26642dd87df0b72 0xe5c504404b811e 0x2c47d86c10fb2 0x1514356844d0cca) (w 0x2e405886370a86 0x9dc14e82310136 0x1f6c3e387d10fba 0x16343ef89990562))) (q (q (w 0x1e2c0b382050fc6 0x1ab2029c7cf05a6 0xad43eb8129024e 0xbbc0638111038a) (w 0xbf410a87a900a6 0x29bc3f286030c0a 0x1abc218804b0bf6 0x1f843ef80cd051a)) (q (w 0x16e419385bb0fc6 0x2744cc82b10b6a 0x49c3eb404b8c82 0x44402c82b50d5a) (w 0x7c417e87a905de 0x1d5409f40539332 0x86c4df858106fa 0x7c410a8233038e))))))) (q (q (q (q (q (q (w 0xf8c22384de811f 0x22c1b08127018a 0xbbc32d80590d5a 0x175438b860b0c6a) (w 0x23c3f080530fc6 0xb40e3829d0542 0x85410d89e70466 0xa3421882e503e2)) (q (w 0x1f3c186899905a6 0x2892025c04b013a 0x33c3f2405388b6 0xbfc218408f81a6) (w 0x12c3f4828d013b 0x76c04782328097 0x12c164899903c2 0x2c61ce87d4811f))) (q (q (w 0x2a1c027848f09f5 0x12a43eb840d0706 0xcf41a083a9074a 0x1f842c585ab0caa) (w 0x1f8c3f387df0a82 0x116c1a8864c809f 0x24a453987d88173 0x179c206873d098e)) (q (w 0x1f5454383ed082e 0x13c32b84af0172 0x268c0b383bf0bf6 0xa7c17487a90fca) (w 0xc04137827904ee 0xac435780c70462 0x76c0d382d30f16 0x16e432c87cf03c2)))) (q (q (q (w 0x16ec3ef8541064e 0x16d43f182d10fce 0x12c1648999011e 0x2c42d6835e809f) (w 0x7ec17382af01a2 0x16ec3f187df009e 0x26643f3808f0b6a 0x12c0ed82c905a2)) (q (w 0x12e169878b0562 0x12c33983210029 0x417b87e8802b 0x44356404b8ce6) (w 0xb430e404f8016 0x23e50f85e4805b 0x196c29d8437065d 0x16ec2ab89730056))) (q (q (w 0x290c0dc82ad06b6 0x12c17d82ff0862 0x7cc0ca40b1802a 0x21c25483b10fae) (w 0xac356805d00aa 0xd1c11982310cb2 0x15740f286510ca6 0x1f7431e863b068a)) (q (w 0x13c17488f708d6 0x6e415382ad017e 0xbec17f84311486 0x15605880150096) (w 0xa6451f84750fb1 0x1c9c39888e11252 0x1dac124816b0c1a 0x16e401586ad010e))))) (q (q (q (q (w 0x14fc0f282330462 0xc043d482f70f9e 0x2fc47b846b0fc6 0x290c0dc82a7055a) (w 0x12c17d82ff0862 0x15422680b1002a 0x1f6423a87d4818f 0x24a41dc8a3f0fda)) (q (w 0x178c39d873d1256 0x1dac4d183cd02d6 0x1cc02e80870b3a 0x33622687e50096) (w 0x33e23a848701dd 0x1cf44948a3f0fb2 0x268c3b585e302d6 0x334118869304aa))) (q (q (w 0x1ea417b87cf0d5a 0x1f9423587e30602 0x9bc15680bf11ee 0x10c452181b9054e) (w 0x2c43ef82fb05fe 0x19442fd8055089a 0x12c00a80c70c72 0x116425387d6819b)) (q (w 0x1f5435f86591346 0xb407582390d26 0x2fc06888f70fca 0x12c153826f055a) (w 0x18e432980cd002a 0x1f7c02a844d018e 0x6e415382e90162 0xbec17f8a430862)))) (q (q (q (w 0x11fa02ac04b002a 0x5447b82a704e2 0x24a058c0550096 0x26643ec8003097a) (w 0x1f4c13c83848127 0x121c063c0ef0552 0x5431c809308ea 0x33602a87e90096)) (q (w 0x11d424380c70c71 0x9e41388424818f 0xbbc02c89e681a7 0xe1421880f501ef) (w 0x107c06985fb0fd2 0x18e4149804b00aa 0x2c406681b90d5a 0x8e2058c0150096))) (q (q (w 0x1dc15340cd838a 0x107c1c280d3035a 0x1f74058805b0c72 0x2c602a804b002a) (w 0x72c17080251331 0x1fc3b540f9838a 0x1f54226848d04d2 0x266401287e30f96)) (q (w 0x1f6425e800280ff 0xbd43d4807f08fa 0x155c0f287df15fa 0x2664012809b0862) (w 0x39407580d106f2 0x3e41538271055a 0x1fe02580150c5e 0xd6c11880af07e5)))))) (q (q (q (q (q (w 0x3e4153827100fe 0x1fa40258015005a 0x2c41bc862f00aa 0x2be41a82d480ff) (w 0xf342e180570e4d 0x1f844d1876b0b1a 0x8cc11885b9010e 0x14fc3ef856103ca)) (q (w 0x12c00a88f706f2 0x155c21840578fc6 0x1fa4057809b00ae 0x1ab4058862f00aa) (w 0xa9c13882ad00fe 0x24a02bc04b002a 0x541568057019e 0x1fc02a87e90096))) (q (q (w 0x54054899880af 0x26e05880570c5e 0x11f451585a90bb1 0x57c57240a99412) (w 0x1c4c49480a90fb2 0x20d401f89a30a52 0x9e413880fb0ed6 0x543ee82a9003e)) (q (w 0x16d4226804f0096 0xbba00fc0250f9e 0x2a602784310dae 0x1ea425e802304cd) (w 0x1fa43ec80a905f2 0x7c15185b500aa 0x5435081c70fbe 0x6d40ef809b0c5e)))) (q (q (q (w 0x2c429f807f0d5a 0x7c06780570096 0x26c35081c70fbe 0x1fc02b81b503be) (w 0x54058853f0c5e 0xa8c057401f8096 0x13c21886d705de 0x7c1ca40238096)) (q (w 0x1cdc2944057802a 0x9e43f289a300ff 0xfc0da82a904de 0x15c21880af0046) (w 0x1f7c31d85fb0a7e 0x5400f863d0a9e 0xb406640238096 0x8c410a809480af))) (q (q (w 0x12c00a802d038a 0x10c407a8424812b 0x15842fd8293067e 0x542dd863d0c76) (w 0x26e02a87e90096 0x71c054c21507b1 0x3dc069833f0ac2 0x26c04a86ad00aa)) (q (w 0x18f4025801f0046 0x7c31d8015003e 0x5431d4023802a 0x7c01184310526) (w 0x7c50c82328047 0x8c02581b9002a 0x1cec47f8298812b 0x268c20c85e306e2))))) (q (q (q (q (w 0x1f7c29f85fb084a 0x16ec2dc863d0c76 0x1f9413780950cb2 0x6a40dc88f7054e) (w 0x15402580150046 0x13ea011c01f009e 0x1f5c25b800303e6 0x26640e18643094e)) (q (w 0x88406440958096 0xb8c3f0858d0322 0x10643d480950cb2 0x4fc17482f50a1a) (w 0x23dc15387e5084a 0x69c4b981df0fbe 0x1543f480150352 0x17ec01287e30f96))) (q (q (w 0x26640e1853f0c86 0x7e00f804b0046 0x7c01180a71331 0x293c0e08430803f) (w 0x1f7401282f305e2 0x1b2011c04b002a 0x5400f805584ee 0x1eac4ed401f8096)) (q (w 0xbec04e4095896e 0x54036409b8fd2 0x252036c04b04ee 0x6c4cc409587ea) (w 0x6e02582f50246 0x26e42c3858b0b89 0x64409f875f0fc2 0x1fa42ef89d313b6)))) (q (q (q (w 0x7c3f387df0a82 0x14a448a860c813b 0x2743f2852f0a0a 0x9a42a0876b047e) (w 0x7640e083250fbe 0x1f8c21884b70126 0x9417982f10fd2 0x1f9c4cc87cb1486)) (q (w 0x6c3d481b5003e 0x1ab409487d700c2 0x12c15382a90062 0x276177806d002a) (w 0x167424c858b14b9 0x17cc2fa851307da 0xafc0b3831c8163 0x1d8c1f086b50f16))) (q (q (w 0x1f9404a89db0faa 0xbc414987cf0162 0x3dc26684310476 0x7c3f384b707de) (w 0x6c3d48111009e 0x1ab409487d700c2 0xbbc03682a90062 0xa9c04e81c70372)) (q (w 0x6e404d80150096 0x12c00a82a7013a 0x26e2dc85888037 0x92411880870ed5) (w 0x16e44f0409d8476 0x1a8a064c6930163 0x21c3b5860d079a 0x164404140f580e6))))))))) (q (q (q (q (q (q (q (w 0xc742b785690576 0x1ccc39386b50e32 0x9543b5816b0c1a 0x1f6c3e380f50462) (w 0x74c10e801f0fce 0x12c0dc809d0092 0x1c426584a88107 0x8c4032865904aa)) (q (w 0x39c3c540718472 0x238418e8299057e 0x183439987270d6a 0x1c4043876b02d6) (w 0x20c1be83830fae 0x27406487e11346 0x6e417b87cf0f52 0x1f7c2a0813f0096))) (q (q (w 0x2e2038c01f0fce 0x1a4c3ea82bf1346 0xa401680eb0f16 0x1f9c3ef80710d5a) (w 0xbdc3e7806d003e 0x12c0dc8015055a 0xee42c5888280e3 0x5dc1a483cd0b3a)) (q (w 0x24744c9876b00ba 0x8ec0f282550d5a 0x16ec10480730056 0x54156807106b6) (w 0x1f8c02581b900da 0xbfc07d81b9015e 0x9c413c87dd0602 0x1c600d82e90096)))) (q (q (q (w 0xab4192814f080d 0xc241bd82330042 0x13c00f80150fba 0x12c138827900da) (w 0x9c3f04021843a 0xf342eb858b0b1a 0x27402e80870ed6 0x13c01686ac809f)) (q (w 0x8417a804f8f9e 0x274c3f48015034e 0x7c13c87e500e2 0x6c13880af0fc6) (w 0x13a010c06d0096 0x1f7401080fb05e6 0x274c3f4806d002a 0x7c13c87e500e2))) (q (q (w 0x6c13880af0fc6 0x163406e40218096 0x1f7c11d87e1009f 0x841ad82310d26) (w 0x9bc3f380af0fc6 0x1c44e987e904e2 0x12c00d82790fca 0x3cc3f14021803e)) (q (w 0x1cec47f85290a82 0xfc10d89a30bc6 0x6e40e380fb0fbe 0x1c44e98021036a) (w 0x7c3f380150fba 0x9e43f2826f00da 0x1ca2010c04b0036 0x8fc30684b711b6))))) (q (q (q (q (w 0x9a40fc876b0fae 0x15040c883250fc2 0x1ab43ef813f0126 0x6d40df81d90382) (w 0x1b43f3804b002a 0x1f944e987e90f96 0x266401287e3003e 0xd241a88496807f)) (q (w 0xef43a4850080db 0x1b44ce82230772 0x179431383ed089a 0x25ec47089c511ce) (w 0x1f8c2a087570eba 0x1db42f2406d804a 0x2141be83ed076e 0x9a43a48027094e))) (q (q (w 0x12dc312858b0fae 0x1b44ed8647095e 0x1f2c3f2801f0fce 0x9e4cc80250fc6) (w 0x9c3ec8043080d 0x4fc1718659055a 0x9402580150fbe 0x1f944e987e91332)) (q (w 0x1c12013c7a9003e 0x1d5c4ed84bd096e 0xa1428285e3138a 0x943f380270b6e) (w 0x1f944e987e91332 0xc92013c7a9003e 0x189c06c8093154a 0x1f9c29b853f03ca)))) (q (q (q (w 0x10e00a8999003e 0x8ec3b583cd0099 0x54192801d0c4a 0x175a00ec0250fc6) (w 0x9a43a4876b047e 0x1f8c2c687cb003a 0xa00ec999004a 0x10c32c801d0b06)) (q (w 0x17944d183ed0fbe 0x1d744e288e70bc6 0x5dc2c686470eae 0x3ec01f80270fc2) (w 0x1fa44e987e30f52 0x290c01282f505e6 0xba43f280211332 0x1f7400d826f04f2))) (q (q (w 0x642001c01f0096 0x7043ef801b8a82 0xbcc17887e30862 0x17f40da804b004a) (w 0x6e2fe801a803b 0x1f94011801d0fcd 0x1043ec401f8fd2 0x17ec22680c70043)) (q (w 0x7c27985f312ae 0x1ab410087e10a26 0x290c3f482a90062 0x77c0e082f50f52) (w 0x8b44cc82f10862 0x12c1538003041e 0x20340db401f802a 0x2934011850f0fce)))))) (q (q (q (q (q (w 0x80c3c587d50afa 0x344da80e90182 0x10c40e087df003e 0x290c01282f10fc6) (w 0x8b4068820f1332 0x5415382a9036a 0xc17380030096 0x540e282a6803f)) (q (w 0xc17389990096 0xfe2b18364804f 0x1baa020c01f0cb5 0x18e431d853f089a) (w 0x13643eb4043802a 0x101c15f845b0cce 0x59c02080430fce 0xa4c17c87e90f52))) (q (q (w 0x6e4068843105f6 0xa9c154878b036a 0x1f3c02580150052 0xb9c3f281fb03e2) (w 0xaa2014c0031332 0x71c153404181d2 0x1f5401487df0087 0xb9c01386ad0082)) (q (w 0x26640fd804b002a 0xb5c1e140278006 0x9e447b82a9038e 0x26640fd81fd004e) (w 0x9e001804b002a 0x3642a08a0d11e9 0x9c01287e3003e 0x113427880208053)))) (q (q (q (w 0x23dc013832512ae 0x196c010c04b002a 0x7043ef80290fce 0x1ea43f4843103b2) (w 0xbdc17885050bf6 0x17e42fa820f05ea 0x6d416b86ad01c2 0x5447b805b0552)) (q (w 0x9c00f80030096 0x9c17b80228053 0x1dd43a2404d8052 0x1f5419281cd11ea) (w 0x6fc3ef86ad0082 0x10c40dc81d90382 0x83c17b82f113a6 0x540da804d0fce))) (q (q (w 0x943f180030096 0xa9c01487e5004e 0xc173804b002a 0xab40e080fa8053) (w 0x74153404d8552 0x10c43f484f30fca 0x12c00a82f105ee 0x8043f081f5004e)) (q (w 0xb9c31180030052 0x17ec170401d8006 0x8c0ec81c10042 0xa9c05387a90fd2) (w 0x196c17382f505ee 0xa40fa801d0fce 0xc00f8027004a 0x1922001c0150096))))) (q (q (q (q (w 0x70a00ac4990e96 0xe1431e401d88fe 0xb742ab801f8c72 0x13f40f1813a8043) (w 0xc92011c187064a 0x178a013c2db030e 0xa4c53740298716 0x3c009878c80db)) (q (w 0x1c63ce80090f3a 0x1b32041c6590391 0x22c4009800f0012 0x4c0048198810b) (w 0xb240ce852e8127 0x185c250409d859a 0x2be25a85e6814f 0x3c00980090ff9))) (q (q (w 0x5640ae87788173 0x5e0078016818f 0x1ada05cc89f0171 0x22b400780130012) (w 0x3ce009830a81b3 0xa07ac30f0005 0xcec2fb40f9862a 0x80a07fc3350666)) (q (w 0x282a080c3270afa 0x7ec07b4103835a 0x41625884e881ef 0x23ea084c1690dd9) (w 0x16344b7410b82d2 0x456243863a821b 0x4662fc87030811 0x564aa89810029)))) (q (q (q (w 0x41208ec5b50cb5 0xf24479410587aa 0x2b9c0bb8538823f 0x83410b8584825b) (w 0xf641ef8a84825f 0x4c60e38aa1054e 0x4ce170828b149d 0x179a09ac3d90c41)) (q (w 0x7a454b41378a0e 0xa1c14682a68277 0x5ae1a6852682bf 0x4ba0b6c0d10559) (w 0x17f43e2412f80ba 0x7c407d41718f82 0x2c0e2813482f3 0x5f607a886282f7))) (q (q (w 0x4c004800f1581 0xc220bfc0fb0366 0x276a0c7c2ef041e 0x229c2fe83f5060e) (w 0x16120c8c26f04f2 0x1e020c9c1f70b4e 0x212a0cac3cb0792 0x12e000804b0626)) (q (w 0x14ea0d0c293001d 0x93c11a41b78aae 0x6e411b41bb83e2 0x1b8c11b41bf84aa) (w 0x3c04941c98372 0x3c09540938366 0xb140bf412b8026 0x3ca0e5c2a9059e))))))) (q (q (q (q (q (q (w 0x65c15340f3916a 0x73e004800f039b 0x75e3df8117112d 0x776049812b05dd) (w 0x3a0e5c0fb0395 0x3c40ee41e385f6 0x24009801683bb 0x73e07881ce802f)) (q (w 0x1b120e6c19b0399 0x7ae00780090026 0x3c00480130d79 0x7be09087f483db) (w 0xbba0f9c1570f61 0x48c3fa41f58252 0x6cc00981ce83ef 0x3e401281d4839f))) (q (q (w 0x752100c2f703f3 0x8044cc420381f2 0x19641a181dc840f 0x5743c94209833a) (w 0x5d43c5420d82c6 0x243fd417582c6 0x7b210bc013001e 0x224410b41ed9166)) (q (w 0x5e3bd8016842f 0x236210fc54110b5 0x1f0a110c7a708ce 0x72111c8d9097a) (w 0x6a40ec81e511ee 0xf24471423f8592 0x90627084e709d2 0x5ce0b081730f15)))) (q (q (q (w 0x5cc3b5815d0ecd 0x5ce164892c82bb 0x222c44488870c91 0x92652080f0848b) (w 0x2814526857d0e5d 0x3bc0068423017a 0x16c32d82a90382 0x2a3212fc27911ee)) (q (w 0x986156844b006a 0x98e0d484cf08e1 0x124204ec2c30139 0x99e222844b06de) (w 0x9a60098197006d 0x9ae0198439065d 0x233c46382c115a1 0xa162fe8aca84eb))) (q (q (w 0x14ba143c1830f09 0x23dc32d82f10a66 0x79429b428984f2 0x1ee40f5428b8382) (w 0x17f422a87f683d7 0x23043dd877d110a 0x22b4188428f918a 0x68629081a0852f)) (q (w 0x5ea0e4c6590391 0x6a4010417b8cb2 0x8e16d80228043 0x4d2098c5bb0261) (w 0x185c4d641358cb2 0x1d607c80748533 0x72031c16900c5 0x26c4527401d859a))))) (q (q (q (q (w 0xaae0d484f282d3 0x46a099c9b10265 0x174562411b82ca 0x7ac2c689dc82cb) (w 0x2140f68811012e 0x234413a88be8567 0x105c1a088ec84eb 0x84215bca6d0816)) (q (w 0x97c563421184ca 0x16dc13c82f3013a 0xf437a425f8cb6 0xae64dc8338807b) (w 0xaee18183051211 0xafe17982f11211 0x27ec27f833110d5 0x240078268858b))) (q (q (w 0xbc411f81b30492 0x85416689b10c46 0x9a61e68572847f 0x27205dc2890175) (w 0x2092167c27905e6 0x3bc06e80330a72 0xab4552827704de 0x209c2fe858d054e)) (q (w 0x20ac41481d5105a 0x94c4ad81d903ca 0x5dc16481a90476 0x15cc14788c281bb) (w 0x1bf44bd8955048a 0x9160ca84e90df6 0x22ac44081911119 0x5943da82451152)))) (q (q (q (w 0xb407781830116 0xb9c174823100e6 0xa9c156827705ea 0x3740a781d50372) (w 0xa20c1c2c901f2 0x141c0da81919452 0x209400d85fd0b1a 0x20a44168827105e)) (q (w 0xb407742459056 0xab417380bf0462 0x9c12281b9054e 0xb2407c80dd0306) (w 0x250c029881c81bb 0x191c002875714da 0x1634077840b0f1e 0x206c4bb8aa50bfa))) (q (q (w 0x7544168827105e 0x3442dd882b1052 0xab432d82e9017e 0x3e406e81c1054e) (w 0x45c04a40538592 0x116c2a0813881bb 0x2a94567878f104a 0x20b440d876f0bfa)) (q (w 0x994415882903aa 0x3e411d825312b6 0x25aa09cc0530352 0x7540c1c1b90b72) (w 0x1eb406e881c851f 0x170206ec82b105e 0x1d141a8807d079a 0x17f42a0845b0c4e)))))) (q (q (q (q (q (w 0x1dbc412878f0f96 0x20a4416882f1036 0x9c0c481831056 0x4e402980f9051e) (w 0x22b2029c053159e 0x22ec45a88b3009e 0x22c413780fb0102 0x18c0f5404f81f6)) (q (w 0x4e604b881100e2 0xa3e0e385bb0ac9 0x25c40884550dd9 0xbcc05c81eb0ff2) (w 0xb6e0a782f505e2 0x23ec367828703cd 0x1f0c32587611252 0x2364454814f0446))) (q (q (w 0x2344465858d0576 0x79e16d888911b2 0xb8a143c5fd0dd9 0xaee2dc82f303fa) (w 0x7542bc813f03ce 0x3620f3c05301f2 0x191c3ae88e711ea 0x7b4038858d08b6)) (q (w 0x2143fc80971022 0xafc06cc2f105e6 0xbcc15d86d885b7 0xb8609f82db05e2) (w 0x71c2dd899b0261 0x79c0c382e11476 0x3e402983210646 0xfc14c4053804a)))) (q (q (q (w 0x191c25b8170807f 0x5c63238ae90c96 0xb6a0f3c1390171 0x4fc14cc2530576) (w 0x2e409c890885b7 0xc9417982b10592 0x28f209cc2db0f2a 0x25c14b875d08aa)) (q (w 0x7b405c82b31212 0x94c17882bb12b2 0x4e4165832505e6 0x15e417a81d5027e) (w 0x4e607c81d500a6 0x23d425788db0e8d 0x37c2fe845b06ea 0x20bc40d88250f1e))) (q (q (w 0x3e44158829105a 0xa6402981391462 0x8443b74299827e 0xf451c83cd081e) (w 0xdd425782f100ea 0x208c416882f01be 0x15e4413882b1052 0x3e45188299159e)) (q (w 0xf611d813900a6 0x12143e582c501b9 0x20b44bb8a3b0046 0x4e407c88191046) (w 0x134c19c402380a6 0xa5c15d80850b1a 0x94c0f6823b027e 0x15e406ec21505e2))))) (q (q (q (q (w 0x8c12982bf012e 0x854178895912b6 0x8e17a80f9007a 0x24242bc82bb01b1) (w 0xb2c164861500f2 0x8c3ca832505e6 0x29a011c05301f2 0x28cc12d85b50f2a)) (q (w 0x14c01182f302e6 0xa24563402381f2 0x2a9412f80750556 0x2ec192403d84f2) (w 0xf60ea803d059e 0xc9c029c2f10a5d 0x3e432d8279007a 0x228a011c0250046))) (q (q (w 0x229c45288ab050a 0x18a407e8626807b 0x1cac33d88e70142 0x1e61e6860d0e66) (w 0x17f425f84610e1d 0x1aac26082d8814f 0x53205dc19f08a6 0x1ecc15480b301a2)) (q (w 0x19b4141897b04de 0x165c3a887450d82 0xaf406586b10c52 0x90c12380a70176) (w 0xf3403e836b00f2 0x6040c487ad0ede 0x205c3f58821029e 0x1e2059c5fd0a82)))) (q (q (q (w 0x8440a8876f00fa 0x8ec17a8a3b0f5a 0x7543e580b3064a 0x20ac2fe88290a82) (w 0x1e3c4128075105e 0x2ce07c81d5105a 0x36613c851300a5 0x12dc2a08015075d)) (q (w 0x20a4416882f104a 0x4a407c87ad103a 0x2a0c09185050222 0x6940cb81b50a5e) (w 0x27402d88f70082 0x9e407f80d905e6 0xe9a04ec0230166 0x1e3435e80b38b1a))) (q (w 0x21c36286cd126e 0xb9c0dc82310bde 0x7aa06cc277009e 0x20440f680710166) (w 0x36415381b9010a 0x167 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,30),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(10,126039482614154373628649498),(11,810742502202146832),(13,37783396492999086157127718),(14,76171514204269011489185972),(15,9298280542513306992820),(16,9298280542513239957673),(17,9298276027917355458743),(18,1974465),(19,1013416030842986649),(20,4612208499213330038834),(22,101167351849095),(27,1121502422369714342),(29,1026926830194942120),(30,940910601112829854805226627168),(31,5111781311226268831380319266767016),(32,968375087236792467),(33,1040432681274720431),(34,8412539549813128274074),(35,109412682498185),(37,2064566),(38,8523422683936205406358),(39,2810231495336859317013296098706556488214585392),(40,1085463728873414798),(41,9298276039463032856754),(42,101167352070291),(43,8781478942034242125959),(45,133603012305031),(47,71938244396500787288752267),(49,37783396497493886268317721),(51,8929246549407895470222),(52,8412584592956965920913),(53,97867944616083),(54,133605830877365),(56,810742502202212376),(58,1135030814109016247),(59,8412544060559849742471),(60,2454458798286957872592375752302606),(61,1504250109666402311),(63,35063091988392191935791142),(64,1135043461781430389),(65,8523413698176957669511),(66,1053941280395296874),(70,11678122127),(71,1544798451580682290),(73,1026919682631098536),(74,37783396492986990186438682),(75,76171477310752275358351477),(76,1071952930192834726),(77,1058470170803429546),(78,5111781310923742174507946596483224),(81,8781677105915471716520),(83,309521584070648511598958977049),(84,1071952930192801931),(85,1121523865061089449),(87,1562812299193499698),(88,1058470168991228043),(89,6957796175476649155420726056678790599694208395356453718896612361499967520),(91,264941838201366560630099820550),(92,1008905284121591904),(93,93546701936182113609865991716772689782732462766702621),(99,1008885483583037465),(100,1058470168991416459),(102,8781474434036232470663),(103,9187491977930661314694),(105,1135041810500346035),(107,1071958428422062249),(109,12618090908207934595091),(110,41875590804629672913563336564355833972),(113,8892402606354472493226),(118,20280677075272578413384448996602813945916785139734),(120,1026919683100868776),(121,1089970077414260850),(122,65),(123,1071954579594518667),(124,47),(125,1026921332368310440),(127,138555110088899),(128,1076485117055426698),(129,1116998273120706712),(130,106390084321065885076029457),(132,4612208489316382646297),(133,4612172460519363682329),(134,37783101309060161311801376),(138,1121530462734844057),(140,8966135553199758000274),(141,386577386038278509654456906192164514570246),(142,16175055023),(143,36574175471427282584993817),(149,68916815309192502525001883),(150,1089998668676251814),(151,8781708622316568699019),(152,8523269561548874842287),(153,623997044361407791257462661287),(154,67404772608979124358602918),(155,13651108587333000773682),(157,8781690634856899731625),(159,16242229475),(174,83572548182049),(175,12282405030),(178,599230082477750424247607615627),(180,623997044361407791257462669479),(181,1612345848116297801),(182,101167352037399),(184,940910601112730732725827215468),(186,83569393803297),(187,16242262243),(188,8412539554761400475816),(189,8228076619823022727303),(190,16644571256),(191,8412539555310954938518),(193,1058446529558601897),(194,7261830578286269596016752739024902),(199,9298023803246062305434),(200,455617248938149356652005785698),(201,1071985917689413805),(202,131951059804241),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124806650757288),(208,134701718503563),(209,873793445264703622),(217,107214464712872),(219,9187550532425552830630),(221,1071952930192629902),(223,8781474434036165386382),(225,1121523865061171383),(228,8228072111824878878862),(229,8412539550912639869078),(230,7158165463545855164550),(231,8412544060560386654376),(232,26297162202972728093491217),(234,9298240000218438680622),(235,8855419025868774957083),(238,8412697181297912905884),(241,1139536061594402955),(243,343045836833073079192454034578659120980024),(245,810742502202245148),(246,1080962878159519856),(247,7084256874667378262080),(249,7084252339176946802719),(250,120408470012043),(251,7084256874667915132992),(252,138553499066542),(255,1062978716488294539),(256,15033966766),(257,1135039062526664878),(259,1835182),(260,71032620132100024831377564),(262,864774697848676383),(265,869295345141883040),(267,981883686357368922),(271,8486367031562886520896),(272,9298275989428407902297),(273,9298275991627162722397),(286,616567892894588977933727752392),(287,1135044008248533169),(288,106394622792095407274688544),(290,41875712504042078808148147696525754414),(292,6789212565475876470904),(294,1135041812513841332),(304,69521425950599285541626006),(305,623996742166819333808791634089),(307,614085967522769794793001386134),(308,12322934004626560786446),(309,14564253847),(310,72542670448848202592682128),(313,9150449800622499168281),(314,7505115550093248009750285254524978),(318,1089950282312196177),(319,95667310641286),(323,37783396492990288788455453),(325,8781690634856765464745),(327,74962256293718160435437736),(333,131955691233424),(346,4612194984015260000282),(347,599233709365912283561411625098),(348,15680277460337686274096),(351,136352395231352),(352,9298249016208954138736),(361,1515673),(362,1085464278964977830),(363,116009685147786),(367,4685796217516326582321294019788814),(369,76171182144862937689718954),(403,16040878255),(405,12765709898993713274909),(406,125903880405126),(411,8560298174177856389209),(412,13577348635934797389872),(427,41875732793879927379801613684080050376),(429,1040432130981970062),(432,126457260597382),(437,4464575976733182926862),(441,202865264607246),(445,564559297937638673671957897362),(447,309521584070549423607439925273),(450,1135041812513890484),(460,16912859260),(470,995390086119030925),(483,3394610777815276273678),(492,1071953480082833547),(496,968375087236792473),(498,12802184519386679918606),(501,1013428126947156118),(507,3514715),(511,69521425955105635021537414),(517,1089988771796639890),(518,1089990970819895442),(567,9187505488733838868674),(572,37783211994029852128403482),(592,71939498793112749145948328),(593,101167352135815),(602,3039579),(616,106114550038574),(618,11252964273515818975266),(644,7084297404314104045593),(646,16443654365),(648,1071984816164249742),(649,15705358563),(663,9298276039463032750258),(675,34154847844938411757674510),(688,1080992019110232232),(690,74962256325246109491724454),(700,15503966383),(701,999919527894007947),(703,999917328870269063),(705,76170591776981236353024093),(717,35063091988392191936053318),(718,129758144315567),(720,101167352078502),(721,123158188392481),(722,284755528844466903997535723546),(726,968374537145409671),(734,188571210792974),(742,8818512056613516525702),(756,309521584070648513799190675530),(757,8634076146574324023500),(759,788223404620783751),(776,616567892451844588970341572791),(777,475412499994156857765616943118),(778,7121276478999942758446),(799,1121520015226888345),(801,1121530462130938039),(814,2028448957264014187361744988487686),(815,100616455241875),(816,14942159955973048975366),(818,15089887040847405711394),(822,3547423),(825,1573046),(828,15385147569556775780426),(829,3547409),(834,3416349),(841,129204361674894),(843,15385107005820423782420),(845,118209782268051),(848,75264635363083714307678375),(854,80273610948638),(857,864790096045736000),(861,37783101309053011197304846),(862,1080944184179867760),(864,15052993570294320398402),(866,702641815480746012),(868,7084360468456138932288),(869,1094498966211616915),(870,1053922586415644778),(901,1558304301049856026),(904,36574175471422336863240214),(909,3416427),(914,190770234048526),(918,13208413754460270772294),(924,34155954870290006558375958),(928,1139516270921973824),(940,963853893275631759),(941,9298276032309361516649),(946,12765709907790410276893),(966,684627416971264024),(971,29319808829433623911571482),(978,864770300876300352),(985,1504258905759424519),(996,58639691477378641496719494),(1016,3948040130967424344078),(1018,864771402066083904),(1022,1008886590141939808),(1027,1878051077896093722),(1032,1135006073687965820),(1081,39549157744366023161490262293113553030),(1136,3383655),(1137,9150666047626010296409),(1145,299615645461932312132019552281),(1147,133603012305062),(1148,264946674421090795667916505102),(1150,71939498851661743459262606),(1151,3481959),(1155,828762948495417479),(1156,1116991675178483832),(1158,12987016787981636935697),(1159,8781690634858845749382),(1164,8154325639884241059904),(1167,10537107520),(1169,3121505),(1171,3121523),(1172,3514721),(1173,3481935),(1176,76171514204269013838307544),(1177,3383643),(1182,3449175),(1186,3088727),(1190,1121530462130856117),(1191,31133418919791602235080726),(1197,9298028306845622304814),(1204,133606032556210),(1207,4169450606599229603872),(1209,1121523315305275561),(1211,123709353738286),(1212,5111783787408652626005325860470984),(1213,3383631),(1214,1035945574924869696),(1215,3579064711052024610830),(1216,3416411),(1218,34760011924706101771681818),(1220,31435871735624143372337174),(1221,37783101309060161311834200),(1223,188571613446158),(1225,1044962120432017583),(1227,8929088872837496332352),(1228,1573038),(1229,130857387450534),(1230,13208413754460270542886),(1232,529896368500471543287483908110),(1234,8265123215508995563547),(1236,1035923583082487942),(1239,8781519474430888452238),(1240,16711983288),(1241,101167351906451),(1242,101167351931027),(1244,3481969),(1250,3383667),(1258,3416435),(1261,1711436585998639196),(1263,1071985919098314891),(1264,1071985919098216587),(1266,3481963),(1267,130853629173902),(1270,71939646493174924548374592),(1271,1711436585461702748),(1274,8966117537701804040339),(1276,3449191),(1279,8560262133286209257536),(1280,70125667395848190443806784),(1288,36574286156395326617550880),(1289,13872496542762007986201),(1290,9002983991055238496320),(1291,75264635363109006095352008),(1292,1121515066820534441),(1294,69519986937908557633470598),(1296,34155991763778151360233489),(1302,133602945056918),(1303,1013431976446238880),(1306,133602945089690),(1309,106114550399022),(1312,15369437304),(1316,1071958427885191337),(1318,133605831098551),(1324,8892402596458196713614),(1328,13356005721448725102666),(1329,1058470171877171338),(1330,29319698144468883111936022),(1331,12765628834750780399645),(1334,8634076146023963771018),(1335,134156727894199),(1343,1135012671227568284),(1344,824252201505603735),(1346,873796744135131270),(1350,8486502191235264069766),(1351,134156727763127),(1352,1094498968963571890),(1360,1040432681274695830),(1366,1049460773398061206),(1371,15772401839),(1373,833262149740863630),(1378,599230082477750450636423577739),(1380,999919527356743773),(1383,15772475614),(1385,9003105614084372316335),(1389,3579064705551916212238),(1390,29319845686892974311727121),(1406,1121502421899878560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1779136 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf42c682b90ebd 0x229445088ab1146 0x119c085403d8166 0x1b343c680b38b1a) (w 0x17bc11880870d8a 0x2cc0f540d98372 0x362059c08500e2 0x6e4153827705ce)) (q (w 0x180426a40b38166 0x74c1058a110496 0x1d6c408896f0792 0x235c40788b90442) (w 0xbc410e83170166 0x422048c09105ea 0xb043d087bf11c6 0x24617a809111a6))) (q (q (w 0x141c2c681b90321 0x22ac45180b90bfa 0x24445388a51142 0xf617a82f1007a) (w 0x88c4f789230481 0x22a446c88d11196 0xc8c17a818b007a 0xf60a7809d05e6)) (q (w 0x16344f78ac902e1 0xce41e6877c8123 0x2443af89b90b8e 0x150403c40b38b1a) (w 0x22f43cf877f0bfa 0x22c02e80b31192 0x6e41188073005a 0x13e174804f05ce)))) (q (q (q (w 0x73400d88ad001d 0x6e40d9808501e6 0x16b402082a7036a 0x17f4283802880f3) (w 0x15042e1827d0053 0xfb42bd40b38b1a 0x17f43b285e51126 0x26e405988c10f76)) (q (w 0x1d5c3af8933138a 0x1a5c3a340918122 0x2ec15e80cb0c52 0x29c1e68243048e) (w 0x1dfc2fe854106d6 0x22bc45e879f0f7a 0x244464880310e2 0x3ac039808b00ba))) (q (q (w 0x29e00182ad0462 0x3cc07d801b1159 0x29c0da81b9010a 0x9bc17482e7009e) (w 0x45c47c404f80f2 0x198434f818480f3 0x23fc0a687b30226 0x1cfc39d866d1256)) (q (w 0x22742bd83ed0bce 0xf3403e805d00f2 0x3ac54282310092 0xab413782e701a2) (w 0x141c0e981b9054e 0x1d6c3e287871022 0x21f443f88cd118a 0xa5402788d7101e))))) (q (q (q (q (w 0x75a027c003043a 0x1d5c0a686491592 0x1cfc4e2805d0cda 0x9d411886bd00fa) (w 0xba417380d101d6 0xa9c156826f04ee 0xb043c081ed0372 0x13e001804f11a6)) (q (w 0x12bc2f3892713dd 0x226c2bd84a907da 0xf3403e805d00f2 0x3440758a850462) (w 0xab413782e905ce 0x1f0c28381b9054e 0x230c15f88cb0f0a 0x235443d88d911a2))) (q (q (w 0x60419182f1009e 0x8c0a7803d0312 0xf604e82f30006 0x256c15f809701b9) (w 0xf419282f104a6 0xf604e821d05e6 0xac417982f503cd 0xafc03a82c90586)) (q (w 0x14a01ec03d0592 0x2adc289803d04f2 0x3e4122403d813a 0xf416583e104f2) (w 0x141c03f404f8046 0x25c07d88ad0a82 0x242404280f303da 0x9bc02782f30372)))) (q (q (q (w 0x39c15681b504e2 0xf416583e104f2 0xfac101404f8046 0xab40ec89a9006a) (w 0x80a01ac2cb01ce 0x2adc01a8325030e 0x8c01e82cb009e 0xf61f38500806b)) (q (w 0xb7a027c37d00c9 0xf342fe858d0382 0x1f2c3b7807d1476 0x209c0ea882b0312) (w 0xd4567817701f2 0x1d40ea40538732 0x3e4414407f81f2 0xa2c098405380a6))) (q (q (w 0xa3c2dd899b0592 0x2b3c0bb8053038e 0xbcc0ce4053806a 0x9e413182f10a5e) (w 0xd4029809d959e 0x10e4517803c80a7 0x794026853906b2 0x85413681ab0382)) (q (w 0x75451d8265064a 0x2b3c0bb80f9064a 0x1fc0298023006a 0xd42bc8035013a) (w 0xb2412981308047 0x14e5678176807b 0x1fe01180f91059 0xf40e380530ac9)))))) (q (q (q (q (q (w 0x1fc2dd802310f6 0x9401a809d006a 0xb24250402385ee 0xf6158811e806b) (w 0x24a020c2770081 0x6e41ec405383e2 0x17d420f826680ff 0x10144fa827b01d2)) (q (w 0x29e0118998813b 0x2ce10681750f9d 0x14ba05dc0d50e71 0x9e41938ad30526) (w 0x287451640cb81fe 0x2cc4b740d984f2 0x217423385410b1a 0x1e4c42d885f10ca))) (q (q (w 0x29c55b8003061e 0x32c4cc40dd8046 0x150408640cb8cb6 0x3d442d886510ba) (w 0x3d442f40df956e 0x8c4cc80df01fb 0x17a4037804e81bf 0x1ec40fd8123010e)) (q (w 0x219443087f510ba 0x168c187815710b6 0x13844da8ab70006 0x266407e80df05a6) (w 0x166a027c0dd0046 0x17f4283834907da 0x39c22484450a82 0x216c432886110ba)))) (q (q (q (w 0x2adc001830f10a2 0x113422a899901fa 0x32c06e8023009e 0x1ce4428404f8046) (w 0x23840b586c080df 0x1bec14085ff0cca 0x23cc508858f0b22 0x141c1e4896f09d6)) (q (w 0x3ec06481d310ba 0x213417782ff0546 0x15043f9885710b2 0xe0c42e40cb83f6) (w 0x1ec4429809b0f2e 0x444091812900c2 0x1ba065c1fb0196 0x34406587f501d2))) (q (q (w 0x6e4284811e8197 0x37e17f81e281bb 0xaa206ec85901ba 0x3743fa8277007a) (w 0x8c05987930196 0xbbc17d86c8807b 0x214c2d287b08197 0x32c08881270242)) (q (w 0x8c01e885a8197 0x344073806e807b 0x6e406f406f90b6 0x3fe156885901bb) (w 0xa9442881b90195 0x3fc3fa82770082 0x8c01e82d300de 0x26d406e819a807b))))) (q (q (q (q (w 0x39c16982a9055a 0x115423388510f26 0xa065c84f10b2 0x32c01e80dd82ae) (w 0x8c43083010f62 0x2aec47b403d827e 0x4a402c812b0372 0x7ec17782fb05fe)) (q (w 0x2ec42840cb84f2 0xc06587f5013a 0x216c42c84e10f26 0xaa204ec0f50602) (w 0x3d404e82d300de 0xb4c1f0406f84f2 0x115423388510f26 0x27406e806e813b))) (q (q (w 0xc0401e87b104f2 0x13c01180a701ea 0x7da01ec02301fa 0x1f3c0ab87b10242) (w 0x1be0f987ce809f 0x7f404ec27705dd 0x5bc0b187a88177 0x58c356406f80de)) (q (w 0x217438588528197 0x13c09080ca81bb 0x8c0be404f80de 0x10541ff403d807a) (w 0x142065c40d067e 0x4740534051810e 0x32c546403d807a 0x1fe12b807e814f)))) (q (q (q (w 0x95c065c1b90465 0x30c36540ff8b6a 0x1bc091804e8187 0x8e40f08052809f) (w 0xe342524053846e 0xd5c50b41098bd6 0xbc01584488217 0x1e6c06387d8805f)) (q (w 0x9743b940c782ba 0x1e4c0a887ce821b 0x56c3c441138f62 0x4ae2c68478823f) (w 0x4e616e8a1915f9 0x298208fc155023d 0x5543ec41518706 0x1be03788550f6e))) (q (q (w 0x47c3c581670f51 0xf2c56e41138226 0x1bcc4f28150823f 0x16ec0de81b682ab) (w 0x58e17e800e82bb 0x167208fc161023d 0x2a3a0b0c3ab0746 0x3c20b3c4170842)) (q (w 0x3a40cc416b84a6 0xaa20b7c2af0b5a 0x5fc07d8171851a 0x6e452482ac82e7) (w 0x3a0b9c65902e6 0xf620bac1a1129a 0x5d40dc80ab03ca 0xbe40b141758cb2))))))) (q (q (q (q (q (q (w 0x66c015823882fb 0x3320bfc2770546 0x196405440cd8056 0x6062de842c8153) (w 0x78409d818302ed 0x2a84157810301f6 0x5e209dc1c70b76 0x16b4156823105a2)) (q (w 0x8c20bcc0eb038a 0x6160fd81291502 0x29620c3caad0ac1 0x49402241918b6a) (w 0x1400680ee824b 0x17e006805e833f 0xab20d2c3c912fd 0x7f40dc82a702fe))) (q (q (w 0x1c9406e41b38b72 0x3720a3c1470296 0x24ac4c083bb0292 0x51c21786e50dc2) (w 0x159c1c187cf01bb 0x184a0a3c49306a2 0x9a442f41b792fa 0x6f62dd85b510b6)) (q (w 0x1b240e6c2150461 0x218c0ebc2d10d66 0x14c2da885f0e22 0x19cc4cc8859051a) (w 0x1e4c06a885b0562 0x75a0f1c7cf05a6 0x78c22d8863058e 0xb4c3c986731332)))) (q (q (q (w 0x173404589e683af 0x78c06282ee83c7 0xb1c36486b304ee 0x213c0e281970082) (w 0x78e33989990372 0x10416386c90139 0x6e442781c5032e 0x2b204ec6731332)) (q (w 0x6341b0821906da 0x111c222804709b6 0x93c04e8121018a 0x71c16386b303c6) (w 0x65c02082d30372 0x19cc4278999038a 0x27614682e4808f 0xb4c0dc844d008e))) (q (q (w 0x26640e281970082 0xbba056c673109e 0x9dc0dc828d0d92 0x26640e281970082) (w 0x21720c6c673109e 0x1bec0c9893314ce 0x12cc3cb84e706fa 0x11c237847510aa)) (q (w 0x2b43e788590206 0x1ec409388530222 0x10416981210226 0x65c0c680c50b9a) (w 0x266433981c5109e 0x11c14686b2808f 0x71442781970082 0x11e33989990372))))) (q (q (q (q (w 0x7f42ce821b02e5 0x21641be838310ba 0x11c17382ae815b 0x266442c817303f6) (w 0x138426f82fd0ce6 0x3a402341218926 0x71442781fb0332 0xa1a0c6c9990ce6)) (q (w 0x21843d8886508ce 0xbec027879310c6 0x39c31d8a8f05f2 0xa4c1778437087a) (w 0x3ec0c68173051a 0x21640e281b90d66 0x2882027c6731332 0x79442f8993043e))) (q (q (w 0x1dcc359846700fe 0x5d4043815f10c6 0x8ec3fa87930166 0xac21b844101ce) (w 0x21640b982390466 0x13c34d86591332 0x4843d8407f8ce6 0x1cc04487730fe2)) (q (w 0x3ac13882ad00a6 0x7ec0cc816f10ba 0x13c34d807f03fa 0x19cc4cc884f10b2) (w 0x196404c404f8cb2 0x1fe4cc804f03e2 0x1dcc090c0870375 0xbf43d884b3023e)))) (q (q (q (w 0x26643e780ad008e 0x1fc02786590ce6 0xa8c07b81a2823f 0x1fc0e2811f01d2) (w 0x19cc4cc884f009e 0x27142f3404f8cb2 0x137a03fc6fb0a0e 0x13e42a8853009e)) (q (w 0x2164153815f00a5 0x3a64cc86590ce6 0xcdc4be807d15b5 0x1444059853d0ee6) (w 0x241c0198177037e 0x2a1413c827101e2 0x213c42c80e9053e 0x137442a86730f9e))) (q (q (w 0x7ec0f88693009e 0x3a64cc86590472 0x3a415781c901f5 0x266442c823903e2) (w 0x6da074c6590ce6 0x6640bb80830112 0x213c0fe81fb044e 0x2640b9408380e6)) (q (w 0x1e4c05984570106 0x28b4156865f05a6 0x1964339899910b2 0x13c26e885110aa) (w 0xbfc0c7408381d2 0x68c092817f017a 0x6b40d381f10152 0x19cc4cc884f10b2)))))) (q (q (q (q (q (w 0x9dc035411f8cb2 0xd244c9897c80d7 0x11540ba886282df 0x7940b78a65089a) (w 0x1dcc2d180f10796 0xb4c04382a702be 0x8cc03580ef0fea 0x1964339899910b2)) (q (w 0x34426e885110aa 0x20c074802b023e 0xef44f64173809e 0x5bc53281a502eb) (w 0xa3422b801303d2 0x4d407087930166 0x5cc0fd82270332 0x20c068802b023e))) (q (q (w 0x213c42c80e900e6 0x215432c86731332 0x4e02784dd10a2 0x196439c8175129d) (w 0x1dcc09087f48107 0xb4c4da81cb01c3 0x3540a5879315b6 0x19643e7885901a2)) (q (w 0x6e40e2885110aa 0x266400981c712fa 0x3a602784dd0ce6 0x217c1e5810d0105) (w 0x262439c894f0a7e 0x6d4428885501d2 0x4c0e3897d10b6 0x13c26e86731332)))) (q (q (q (w 0x17412684aa8107 0x279c17f82790a1a 0x7ec09481a105de 0x26d431d87f50526) (w 0x11543c9886305a6 0x215432c844d08ae 0x71402784dd10a2 0x19cc4cc80130372)) (q (w 0x436364812481d3 0x3a4041806f05f2 0x216402780130372 0x44a009c6731332) (w 0x1b2414682f9136a 0x266442781fb0332 0x54430404f8ce6 0x12dc3708985002b))) (q (q (w 0x25f43d88865085a 0xa3402182f905f6 0x2144339899904e2 0x4c26c885309b6) (w 0x1be3e781430282 0x54c16989b501c1 0x26643e787b10226 0x112041c6590ce6)) (q (w 0x1acc041817d03de 0x19cc42c804f00de 0x1dcc0ac879280df 0x8e4156808905a6) (w 0x71432c87cf019a 0x1b22041c9990ce6 0x1bc0e2808302be 0x602037c6731332))))) (q (q (q (q (w 0x21740f4838302de 0x21444278183026a 0x4c26c885309b6 0x6e43e78143028a) (w 0x20e339899900de 0x1dcc21683cd131d 0x95c12a816f10be 0x2664037808303ca)) (q (w 0x4c26d88510ce6 0x1be3e78143028a 0x5bc1fa808f085d 0x9bc0f288611402) (w 0xa9c09a88f710ca 0x1e4c3d882d30602 0x2144427815902a6 0x4c26c885309b6))) (q (q (w 0x6e4037844d0286 0x20e3e789990ce6 0xb44047c2730f25 0x1dcc12a813505a6) (w 0x266442781b90106 0x4c26d88510ce6 0xbf4359408380de 0x116c43182c7019b)) (q (w 0x19cc16987930226 0x1bc00984db10a2 0x1543fa40e18106 0x5ec0278235010e) (w 0x1964339899901c2 0x59c26b40e18106 0x254281886102c2 0xad443180a510ba)))) (q (q (q (w 0x1ec408a810f10ca 0xa4c14882fb01de 0xaa4027806b05f2 0x214c26d88510946) (w 0x5040a7801309b2 0x3ec037844d0f9e 0x93c35988590ce6 0x38412e885f0106)) (q (w 0xb1c047404f9332 0x93c359804f05a6 0x2144339899901c2 0x20c037801309b6) (w 0x241c0be87f4809f 0x1e4c3d882d3136a 0x13c3b9815902a6 0x26643e788590106))) (q (q (w 0x201c369404f8ce6 0x2b443083bb07ea 0x71c151827912fa 0x19cc4cc80a901ee) (w 0x214c26d88510cb2 0x52037c01309b2 0x219434684b7012a 0x45417d814d10c6)) (q (w 0x1acc0e581a101a2 0x1ec408b806f01f6 0x26d448387f502fa 0x19cc4cc87cf10b2) (w 0x136442984db10a2 0xf1a027c04f0026 0x45c25b885d0706 0x1ac3d8886503fa)))))))) (q (q (q (q (q (q (q (w 0x25f407782f905f6 0x9c402182a90946 0x136c33989990f9e 0x20e00984d910a6) (w 0x58c03781170f61 0x136442987cf10b2 0x1fd2037c6b30026 0x1b2402a806f00ae)) (q (w 0x19cc4cc804f0106 0x54386404f8cb2 0x218c25b899d012a 0x1ec408a886510be) (w 0xa4c17d81fb00a2 0x213c0cb80ef05f2 0xaa426c885310a2 0x216c15381b50946))) (q (q (w 0x2664339804312fa 0x265a00ac01309b6 0x2174289814700da 0x216c00a806b03fa) (w 0x3ec35980430552 0x1f40a487730376 0x1f3c42c804f00e6 0x214432c86731332)) (q (w 0x4c26c885309b6 0x2a414e80f6802b 0x71404c404f8cb2 0x13c36486590fea) (w 0x19cc00a828d0d66 0x12dc1e3404f9332 0x1cc3d8886512fa 0xbfc0568111038e)))) (q (q (q (w 0xbbc15789e705fa 0x1b24027827700d6 0x266400a828d0d66 0x214c26d86590ce6) (w 0x60200ac01309b2 0x35442e845b0706 0x7f40b7886300e6 0x7a416880530f26)) (q (w 0x1f3c42c82d301ae 0x214c26d88510cb2 0x6e40d4801309b2 0x13e3398999002a) (w 0x1dcc1fa83cd03a1 0x344430816f10be 0x23dc0f2825704aa 0x6e40278135055a))) (q (q (w 0x13644288853002a 0x1f3c427801309b6 0x217a009c6731332 0x60c07f82550f4a) (w 0xee41c1885d03fa 0x5633989990776 0x1b5449e816d085d 0x23dc43083f5002a)) (q (w 0x5633989990372 0x25f40b781e50261 0xe0c06e404f909e 0x54039869310ba) (w 0xfd424987cf009e 0x6e447b886110a2 0xada00ac6731332 0x29b2029c27705da))))) (q (q (q (q (w 0xa9a02bc1270182 0x23dc00981fb00a6 0x214c33989990372 0x116c4ff406d802a) (w 0xf340f289a1089a 0x1dcc118879300fa 0x1f3c2f7802b01ca 0x3fc42f88510372)) (q (w 0x3444cc8673009e 0x113439689fe80df 0xf3436a89a113f2 0x1dcc283807d037a) (w 0xd6c0f2825510b6 0x4a40b282390462 0x344035806f0fea 0x23dc43080130f9e))) (q (q (w 0x5442988510372 0x13c07f885f10ba 0xab44cc867300da 0x13e33989990372) (w 0x162c2ce83910365 0xee44bd87270b8e 0x217c0b78773079a 0x1cc11d81e504aa)) (q (w 0x7f4349818301fe 0x213c00a8853009e 0x5633989990372 0xf341a483730b8d) (w 0x16743b989930b16 0x21c11d81e5027e 0x60c4f0807300ba 0x217c0dc85b90d26)))) (q (q (q (w 0x19cc4cc81fb01fe 0x2d4208865c809f 0x178c2e3839f0072 0x53404f80a10bce) (w 0x19b433d89d50e4e 0x56436d86d312f6 0x1b6009865a8073 0x12a4032813d0759)) (q (w 0xdf41c188530252 0x5642a38039076e 0x9543b9807d079a 0x1fcc42b823b0452) (w 0x69c00987cf109a 0x7ec07f885f0092 0x16ec42d85070ce6 0x276c48c40399332))) (q (q (w 0x2714431803d0eae 0xfb421a85e70c76 0x12a42bd84af0a1a 0x216c283801310a6) (w 0x8c402c805d0b76 0x217403681fb0072 0x1fd40738793009e 0xa9c13780d10082)) (q (w 0xab407588f710c2 0x19cc00a89990372 0x1b4c33c891e8093 0xe0c03c83b70f62) (w 0x1dcc1e681590092 0xe41188073010e 0x1b42dd885b0a0e 0x3fc42f804f10ba)))))) (q (q (q (q (q (w 0x39c3fa879303f6 0xab413780d101d6 0x218400a8041054e 0x26643e781b911ee) (w 0xad442f40158ce6 0x1ec453f811705aa 0x37c02282a310ca 0x19cc3e7885905de)) (q (w 0x1dca01cc99903f6 0x19b4028814d00fa 0x1d9415a86f710be 0x1264cc81fb0f9e) (w 0x2194027c2fb0e81 0x48c3d881130092 0x12606880390222 0x24428684351429))) (q (q (w 0x17404384a90af6 0x4c416a823110be 0x37c151886514fe 0x214c094812505de) (w 0x213c42c80e70092 0x5400986730f9e 0x612037c99903f6 0xbbc06f816514fe)) (q (w 0x7ec0068129024a 0x1641ad885a8107 0x214c1fa8039028e 0x216403788510106) (w 0x7ec00a80130ce6 0xf9201cc8611332 0x1be08b876502a6 0x332041c6bb10bd)))) (q (q (q (w 0x1f4037408f85f2 0x54442f80510ee6 0x1463b286f313ca 0x219402881f510a5) (w 0x9bc04787b1009e 0x7ec00a87cf0072 0x214a01cc0d11332 0x1dcc12888650106)) (q (w 0x21c07d80df0af6 0x8ec21f807300ba 0x14f4487835b054e 0x216c2dd81c70262) (w 0x159c0bb80390a0e 0x4c339884f10b2 0x26640fd8005002a 0x4bc11c403990c2))) (q (q (w 0x7ec15180fb0466 0x19c4ef40518b72 0x16e402882ef00b2 0x19cc42c803910ba) (w 0xe64cc81fb002a 0x2142028c1550ec9 0x19e1f683f504c2 0x19c2f384b50939)) (q (w 0x26c42e85070706 0x444094806110a6 0x2a8409f885b0026 0x218401c82a904de) (w 0x186339899903f6 0x1f3c03380af0ec9 0x2a8442d85070026 0x196a033c6731332))))) (q (q (q (q (w 0x4c03282ad045e 0x7ec15480fb0432 0x266400a88590ce6 0x29840c8885e80cb) (w 0x2794032837d00ba 0x217428388650e76 0x29fc07d821b03fe 0x37c0fd80450552)) (q (w 0x2a8442d801510b2 0x19643086731332 0x5940c886a10461 0x17ec2fe826110c6) (w 0x1942f385e307da 0x2174283806710a6 0x1ec453f821b03fe 0x18406f804510ca))) (q (q (w 0x2a8442d800d0026 0xe415480fb04de 0x19cc4cc81fb10c2 0x46201cc01510b2) (w 0x159c024851301ce 0xbbc0948853001a 0x26640fd867304f2 0x18455b885c80c3)) (q (w 0x9e447b82a9038e 0x4c33989990072 0x2ec2894039802a 0x71c16b80bd149a) (w 0x16e02d88f70fea 0x2174030c3f5028d 0x4fc0208a6310a2 0x7140e387f510b6)))) (q (q (q (w 0x124c01c86731332 0x3ac3fa406590c2 0x16ec29e40418082 0x21740bb806110b6) (w 0x266401580330d26 0x10442887c910c2 0x2664427805b00ca 0x19ca033c0390ce6)) (q (w 0x2142037c0670552 0x194156406180c2 0x19cc033806f04f2 0x19e156867280cb) (w 0x19c0e289b30fe9 0x19e33989990072 0x15e09380bb00ad 0x216407d80530399))) (q (q (w 0x1fd40e2802b0d26 0x2664339801300ae 0x15c3fa81c5054e 0x214c033805b0082) (w 0x19cc4cc803900ca 0x65a00ac0150026 0xab415481c504ee 0x2664116806c8073)) (q (w 0xb4c311809c8083 0x25f42174053802a 0x35419586f1127a 0x54169879310a2) (w 0xc9c32d405b8f9e 0x16c1fa88610bf2 0xbbc09380c510a6 0xb1c35982fd0f62))))))) (q (q (q (q (q (q (w 0x13c432805310c6 0x11c0cb88510082 0xabc0e281c70372 0x4c3398999109e) (w 0x1cc0a64041802a 0x1bdc364835b0cda 0x218c19582d100b6 0x26641bf811707ea)) (q (w 0x19cc13c886104e2 0x1f3c3c980d5084e 0x5416981130f62 0x15ac06d80b6808f) (w 0x163438d893d0ad2 0x217c36986d50a0e 0x2adc08e81bd10ba 0xb4400482050cb6))) (q (q (w 0x3e43e7884d10b2 0x5400986731332 0x251450940198032 0x218c22d85fd085a) (w 0x218413882b10032 0x1e4c06a867304f2 0x663e7801505a6 0x1c44029c11d10bd)) (q (w 0xac4009899908b6 0xb4c3e7879301aa 0xbfc004405b802a 0x219402d886305a2) (w 0x2244be87730032 0x15e442d81d700e6 0x9c4009899910b2 0x9dc427819b053a)))) (q (q (q (w 0x5421386730082 0x51c531885c8033 0x14a02dc49307ea 0x4c4cc862d0a82) (w 0x432029c0150562 0xb9c55d406590b2 0x54169827105ca 0x19e33980411332)) (q (w 0xb440bc82150011 0x9dc427819b00ce 0x19cc00a804104e2 0x6442888591332) (w 0x217c03f890c80cf 0x2adc08e885510ba 0x1e4c009899908ea 0x1be226801505a6))) (q (q (w 0x60c4e2813710b9 0xb9402981e10e8a 0x1dcc1f6806f10c6 0xbc044857f089a) (w 0x216c00c885100ce 0x9dc0cd88610af2 0x104137827904e2 0x4c3398999109e)) (q (w 0xc2200cc01505a6 0x12a414684c70992 0x214c0538060805f 0x216c01e8855005e) (w 0x4c33988590276 0x17402c800d000a 0xb4c08180191332 0x2c2017c861002a))))) (q (q (q (q (w 0xbc09d885d027e 0x266400c82d310b2 0x24c2017c673002a 0x12a40c383ed00de) (w 0x1444298165095a 0x217c42e885b0a0e 0xf6416a81ff0b76 0xa7453f821b0f62)) (q (w 0x1f3c177804504de 0x1dcc02e800d0026 0xb1c3598861010e 0xbc16880df10ca) (w 0x544cc81fb146a 0x6402c88590ce6 0xf64cc89e7005f 0x216401e828d001d))) (q (q (w 0x7ec00a802f1576 0x8c201ec9990032 0x37c177829d14fe 0x19cc42c812900ca) (w 0x7ec146802f1576 0x10600a89990032 0x29c432804710a1 0x28d406f82ef008a)) (q (w 0x34002801310b2 0xbc55d867306b6 0x266400c81fb002a 0x2192022c04110a6) (w 0x48c3d8804f056a 0x10442980450222 0x2aec01e85b510be 0x640fd8015005e)))) (q (q (q (w 0x3dc359403d9332 0x16e4349828d053a 0xbc55d803d10ba 0x19cc4cc801903f6) (w 0x1643fa4019802a 0x6414f806b05de 0x75a017c0150ce6 0xa8416984270eb2)) (q (w 0x16ec00a86730032 0x2aea01ec99900da 0x214c0fd8049005e 0x21440758a910fea) (w 0xb4c52680c1007a 0x543398019053e 0x1b42dc885d064e 0x12442940419332))) (q (q (w 0xbbc01781291576 0x1a6c07587f503f6 0x6414f82a105a6 0x16e442e80150ce6) (w 0x214a017c99900da 0x67c02d803d00ae 0x104430802f10a2 0x1b42dd832710b6)) (q (w 0x4c00a82d30032 0x21ca009c9990ce6 0x2152004c00f0012 0x4a007c0b302b6) (w 0x6e409a401381ea 0x660c48324802b 0xbe32c88fd046d 0x4a00cc2650031)))))) (q (q (q (q (q (w 0x256c00a403d85e6 0xbcc17a82f103ba 0x12c03a88bb10fe 0x134407c84d905ee) (w 0x254415401581f2 0x8fc0ec882d11ee 0xbd43d68a3b0c82 0x24ac03d811a8083)) (q (w 0x53434686910d0a 0x104013878f01aa 0x1dbc1e6807d02a6 0x74c00c8117096e) (w 0x1fac17a8a3b0f5a 0x206c4148821102e 0x3e426d84d9103a 0x190403a80250006))) (q (q (w 0x22a013c0150002 0x5ec4d781b907b2 0x1d432c82530032 0x9c00a80010c82) (w 0x4ac53780808033 0x21429089b1022e 0x7740ce81eb096e 0xbc40f682170412)) (q (w 0x1d4179801905ea 0x9400a86410002 0x7b2000c4d90006 0x6e445980fb02e2) (w 0x16e42c04015807a 0x9e00a82ac8033 0x8cc524821503d9 0xb340114041851a)))) (q (q (q (w 0x9c02086590026 0x7b200ac01503f6 0xa34164802785e6 0x21d401c80418026) (w 0xbcc01a4015802a 0xa9a01ac659026a 0xbc401340398082 0x9e01c81b90026)) (q (w 0x196401cc0230025 0x8cc1bd80fc808b 0x9c13882a3008a 0x5403588b310ea) (w 0xbc44d78008804f 0x7c445988750026 0x4d401c4009804e 0x21d4004822b044e))) (q (q (w 0x1682004c0270082 0x1040138009045a 0x1a8414981ec8013 0x2a1415381b9004f) (w 0x24179801510ea 0xb9c11840398082 0xa9c138804586f6 0xe400380310056)) (q (w 0x10400a88b310ea 0x1d9444b40318026 0x93409a87bf0212 0xbdc1bd82f511a6) (w 0x178c39e83f70026 0x4fc06488c70a0e 0x344598875117e 0x9bc46787e30062))))) (q (q (q (q (w 0x14342fd82a704e2 0x57201cc04111ee 0x62a023c97304d6 0x2bf4083819f047a) (w 0x8c4043801305ea 0x18ec31c837903ca 0x5445980470072 0x104004803103f6)) (q (w 0x5401e80fa802b 0x5602082a71166 0x6e400982f3004d 0x560208009002a) (w 0x9e166823f0649 0x42a018c6590145 0x2b1425484ad086a 0x15740a78079113a))) (q (q (w 0x247c00e82130f8a 0x1e1c1e6830f10ca 0x2a143f4808700ba 0x2fc06880730056) (w 0xba413c88d310fe 0x8c42dc88cd0cb2 0x9e400f81e50466 0x3c40dc82ad01fe)) (q (w 0x454077401d9362 0x262c3fe403988ea 0x10d404385830d9a 0x41c01c80ef0316) (w 0xe14009821305ea 0x7940c1853f089a 0xab40158559002a 0x13a200ac01f03be)))) (q (q (q (w 0x24a40a689a5032a 0x19243b187610cda 0xa6c27d80030b06 0xbd40398035010e) (w 0xd602e84ab0676 0xf610181890119 0x2a1401e80350039 0x93417382e90676)) (q (w 0x53c17b810b12f2 0x25cc09c81e50aba 0x9c413c81a7004a 0x26c401582a301a2) (w 0x190c2fd81c3053e 0xd417980f0806b 0xd614f89b104e2 0xee14f89b10075))) (q (q (w 0x80a010c2f70041 0x9c417b83850072 0xac01a8025053e 0x5201cc27904ee) (w 0xba400e80ef086e 0x84c08382f705ce 0xec0d380210072 0x9c413b8279006a)) (q (w 0x4c00ac02b053e 0x8613b827e803b 0x5aa015c02f0025 0xb9c118801305e6) (w 0xcb415182710042 0xaa010c01d04ee 0x8401682a304e2 0x4a015c29f1362))))))))) (q (q (q (q (q (w 0x1a4192402f8002 0x1e6c00787d8806b 0x53c06380350166 0x1ce40128828801f) (w 0x1e3c40d84571332 0x3c07c8825103e 0xac017829f1362 0x34401080e501d6)) (q (w 0xd617b81d4801f 0x4b42a780f91332 0x9e4015802f001e 0x3e01080330546) (w 0x114015c0f90069 0x9dc00980251362 0xb400582a304e2 0x3b2017c021053e))) (q (q (w 0x18ec30887ad089a 0xe6406982e905ea 0x20ac40d840b05ee 0x9e407c800312ee) (w 0x11400780eb01a2 0x2c016802f1362 0x9c414f82a30042 0x4a001c01304ee)) (q (w 0x114009400b804a 0x44151827104ee 0x74001829f1362 0x34c4bb81d4801f) (w 0x7423a863a803b 0x2664005829f03aa 0x3bc007899905ee 0x16001800504ee)))) (q (q (q (w 0x5431f80450069 0x44151827104ee 0xa7c4d8800b0006 0xe07c8013000a) (w 0x161688559003d 0x14156804d0265 0x9c413c80f105a2 0x38c10340058006)) (q (w 0xa2005c2e70cb2 0xb8c45680850b1a 0x3cc0ce8249051e 0x9bc32c80f11022) (w 0x3c12980ca801f 0x9c413c86590012 0xbcc173800b0406 0x7f400c400985ee))) (q (q (w 0x27142f185071162 0x22b430a862b0e8a 0x147c29b80f908ce 0x242404b80710a3a) (w 0x3c4079819d0172 0xac414e82cb0592 0x9e413786590012 0x2617b82f304e2)) (q (w 0x188c1668a410009 0x2617982f70012 0x2e17881b9039d 0x188c52082f303f2) (w 0xbdc1668009006e 0xbcc0058200801f 0x22ca005c009054e 0x89401f80850036))))) (q (q (q (q (w 0x196405e80550176 0x29bc07988bb036a 0x6ac0d885210a36 0x5a008c8ad116e) (w 0x22440ab88b3020a 0x4a43ee825b04b2 0x65c0fd82ef00be 0x276c3b089290022)) (q (w 0x196417a87b9097a 0x21b425182a9054e 0x6c428d8a6f01e6 0xbdc45d81ab05e6) (w 0x3e441180430a42 0x24005889f116e 0xbd43dc4009801e 0xbdc04b88bb00c6))) (q (q (w 0x22dc44f879d14de 0x3c28d8521035e 0xb2416182cb0562 0xc7c018400b8012) (w 0x3e430a400f8592 0x24005800f05e6 0xb3452081ce8013 0xa34049400b8c46)) (q (w 0xbdc013400f83b6 0xe00182ac8023 0x25a200ac20f00d5 0x28d4107800f033a) (w 0x3e14681db04f2 0x30400a81011499 0xaba006c00d00d6 0x3e13c82a9001e)))) (q (q (q (w 0x30c193853301b1 0x1c00682af001e 0xc153400784f2 0x2600480228007) (w 0x2600480010045 0x44004400b8016 0xa4c179800a801b 0xb3400181c10c72)) (q (w 0xbc4005400f8012 0x196a008c2f30017 0xc00785310002 0x196a000c009059a) (w 0xaa427880cf000e 0x140b481df0156 0xbcc178801100ee 0x290400680030002))) (q (w 0xbdc00482cd0c46 0x6e400540018056 0xb34001800105e6 0x4a000c0250012) (w 0x4c000804b05ee 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h93 h94 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u93 Z1069 93),Z2096,Z2969⟩,⟨⟨(R u39 Z315 39),Z4115,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1303 18),Z2265,Z3445⟩,⟨Z587,(R u94 (R u93 Z1536 93) 94),(R Z2486 u128 128),Z3761⟩,⟨Z819,(R u39 Z1855 39),(R Z2748 u125 125),Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u31 Z1140 31),(R u98 Z2160 98),Z3017⟩,⟨⟨Z378,Z4135,Z378,Z378⟩,Z1375,Z2313,Z3517⟩,⟨(R u93 Z650 93),(R u94 Z1644 94),(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),Z2783,Z3936⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,Z1197,Z2214,Z3177⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1414,Z2349,Z3641⟩,⟨(R u31 Z727 31),(R u98 Z1739 98),Z2652,Z3848⟩,⟨Z952,(R u39 Z2014 39),Z2872,Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4076,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1223,Z2239,Z3325⟩,⟨Z541,Z1440,Z2435,Z3718⟩,⟨Z786,(R Z1795 u103 103),Z2696,Z3878⟩,⟨(R u82 Z1007 82),Z2056,(R (R Z2933 u59 59) u61 61),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1082 18),Z2112,Z2978⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,(R u82 Z1322 82),Z2269,Z3458⟩,⟨Z614,(R u94 Z1552 94),Z2513,Z3773⟩,⟨Z823,Z1877,(R Z2752 u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1165,(R (R Z2191 u47 47) u59 59),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R (R Z1390 u95 95) u123 123),(R Z2326 u125 125),Z3564⟩,⟨(R u93 Z664 93),(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2795,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1202,(R Z2221 u123 123),(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,Z1425,Z2359,Z3661⟩,⟨(R u31 Z738 31),Z1746,Z2664,Z3860⟩,⟨Z962,(R u39 Z2019 39),(R (R Z2884 u55 55) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z261,Z4084,Z261,Z261⟩,Z1227,Z2243,Z3335⟩,⟨Z554,(R u94 (R u93 Z1479 93) 94),(R (R Z2459 u47 47) u64 64),Z3724⟩,⟨Z790,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1011 82),(R Z2061 u103 103),Z2946,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4016,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1108 82),(R u34 Z2125 34),Z2995⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,(R u94 (R u82 Z1331 82) 94),Z2275,Z3464⟩,⟨Z618,(R u63 (R u31 Z1571 31) 63),Z2539,Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2757,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),Z2197,Z3112⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,Z2332,Z3616⟩,⟨(R Z692 u30 30),(R u98 (R u65 Z1692 65) 98),Z2627,Z3831⟩,⟨(R u82 Z914 82),Z1955,(R u127 Z2834 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,Z2226,(R u94 Z3221 94)⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1429,Z2369,Z3680⟩,⟨Z778,(R u39 Z1763 39),Z2679,Z3864⟩,⟨Z966,Z2028,Z2901,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4093,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u93 Z1262 93),Z2253,Z3342⟩,⟨(R Z561 u79 79),(R u94 (R u93 Z1527 93) 94),Z2468,Z3737⟩,⟨Z794,(R u98 Z1828 98),Z2727,Z3901⟩,⟨(R u93 Z1051 93),Z2067,(R (R Z2959 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2151 98),Z3003⟩,⟨⟨Z365,Z4130,Z365,Z365⟩,(R u31 Z1353 31),(R (R Z2299 u47 47) u61 61),Z3491⟩,⟨Z625,(R u31 Z1611 31),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z2768,Z3930⟩⟩,⟨⟨⟨Z146,Z4040,Z146,Z146⟩,(R Z1181 u95 95),Z2205,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1404,Z2341,Z3632⟩,⟨(R u94 Z700 94),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3837⟩,⟨Z948,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 Z2847 127),Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4072,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1216,Z2231,(R u127 Z3260 127)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1436,(R u127 Z2411 127),Z3686⟩,⟨Z782,Z1780,Z2691,Z3874⟩,⟨(R u82 Z997 82),Z2052,(R Z2909 u128 128),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z305,Z4098,Z305,Z305⟩,(R u93 Z1274 93),Z2257,Z3397⟩,⟨Z569,(R u94 (R u93 Z1532 93) 94),Z2479,Z3756⟩,⟨Z814,(R u98 Z1839 98),Z2736,Z3909⟩,⟨Z1059,Z2080,(R (R Z2964 u123 123) u125 125),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1072,Z2102,Z2971⟩,⟨⟨(R u39 Z318 39),Z4117,(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1311 u30 30),Z2266,Z3446⟩,⟨Z588,(R u94 Z1538 94),(R Z2487 u128 128),Z3762⟩,⟨Z820,(R u39 Z1866 39),Z2749,Z3915⟩⟩,⟨⟨⟨Z113,Z4027,Z113,Z113⟩,(R u31 Z1146 31),(R u98 Z2161 98),Z3071⟩,⟨⟨Z388,Z4136,Z388,Z388⟩,Z1381,Z2317,Z3524⟩,⟨(R u93 Z652 93),(R u94 Z1646 94),Z2594,Z3816⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),Z2787,Z3937⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4045,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1198,(R Z2217 u123 123),Z3194⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1421,Z2356,Z3644⟩,⟨(R u31 Z730 31),(R u98 Z1740 98),Z2653,Z3854⟩,⟨Z953,(R u39 Z2016 39),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4077,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,Z2240,Z3327⟩,⟨Z542,Z1441,Z2453,Z3719⟩,⟨Z787,Z1799,Z2697,Z3879⟩,⟨(R u82 Z1008 82),Z2057,(R (R Z2934 u59 59) u61 61),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1089 18),Z2114,Z2990⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4123,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u82 Z1323 82),Z2270,Z3460⟩,⟨Z615,(R u63 (R u31 Z1560 31) 63),Z2525,Z3784⟩,⟨(R Z825 u79 79),Z1886,Z2753,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1167,(R (R Z2193 u47 47) u59 59),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,(R Z1391 u123 123),(R Z2327 u125 125),Z3570⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z2802,Z3942⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4049,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1203,(R Z2222 u123 123),(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,Z1426,Z2363,Z3665⟩,⟨(R u31 Z741 31),(R u39 Z1751 39),Z2665,Z3861⟩,⟨Z963,(R u39 Z2020 39),Z2888,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z262,Z4086,Z262,Z262⟩,Z1228,Z2245,Z3337⟩,⟨Z558,(R u94 (R u93 Z1481 93) 94),(R (R Z2460 u47 47) u64 64),Z3726⟩,⟨Z791,Z1824,(R (R Z2722 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨Z1021,(R Z2062 u103 103),Z2947,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),(R u34 Z2128 34),Z2997⟩,⟨⟨Z356,Z4127,Z356,Z356⟩,(R u94 (R u82 Z1332 82) 94),Z2276,Z3467⟩,⟨Z619,(R u63 (R u31 Z1572 31) 63),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u103 103),Z2761,Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1177 u95 95),Z2198,Z3113⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1397,Z2333,Z3617⟩,⟨(R Z694 u30 30),(R u98 (R u65 Z1694 65) 98),Z2633,Z3832⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1959 39),(R u127 Z2837 127),Z3948⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1213,Z2228,(R u94 Z3222 94)⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,Z1430,Z2370,Z3682⟩,⟨Z779,(R u39 Z1764 39),Z2680,Z3866⟩,⟨Z970,Z2030,(R Z2906 u128 128),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z300,Z4094,Z300,Z300⟩,Z1265,Z2254,Z3378⟩,⟨(R Z563 u79 79),(R u94 (R u93 Z1528 93) 94),Z2470,Z3738⟩,⟨Z795,(R u98 Z1829 98),Z2729,Z3903⟩,⟨Z1053,Z2068,(R (R Z2960 u123 123) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2152 98),Z3007⟩,⟨⟨Z366,Z4131,Z366,Z366⟩,Z1355,(R (R Z2300 u47 47) u61 61),Z3495⟩,⟨Z627,(R u31 Z1614 31),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1912 34),Z2776,Z3931⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,Z1182,Z2207,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1407,Z2343,Z3633⟩,⟨(R u94 Z716 94),(R u98 Z1732 98),(R Z2645 u123 123),Z3839⟩,⟨Z949,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z2850 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4073,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1217,Z2233,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z525,Z1437,(R u127 Z2414 127),Z3688⟩,⟨Z783,Z1782,Z2692,Z3875⟩,⟨(R u82 Z998 82),Z2053,(R Z2910 u128 128),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4100,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1277,Z2259,Z3399⟩,⟨Z571,(R u94 (R u93 Z1533 93) 94),(R Z2482 u128 128),Z3758⟩,⟨Z815,(R u98 Z1840 98),Z2738,Z3911⟩,⟨(R u93 Z1063 93),Z2089,Z2965,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z2106,Z2972⟩,⟨⟨(R u39 Z320 39),Z4118,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1316 82),Z2267,Z3452⟩,⟨Z590,(R u94 Z1540 94),Z2488,Z3763⟩,⟨Z821,(R u39 Z1867 39),(R Z2750 u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1156,(R u98 Z2163 98),Z3085⟩,⟨⟨Z398,Z4137,Z398,Z398⟩,(R Z1388 u95 95),(R Z2323 u125 125),Z3525⟩,⟨(R u93 Z654 93),(R (R Z1657 u95 95) u128 128),Z2597,Z3823⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z2788,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1200,(R Z2219 u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1423,Z2357,Z3652⟩,⟨(R u31 Z732 31),(R u98 Z1742 98),Z2654,Z3858⟩,⟨Z960,(R u39 Z2017 39),(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨Z244,Z4078,Z244,Z244⟩,Z1225,Z2241,Z3328⟩,⟨Z546,Z1446,(R (R Z2456 u47 47) u64 64),Z3721⟩,⟨Z788,(R u34 Z1800 34),Z2699,Z3881⟩,⟨(R u82 Z1009 82),(R Z2059 u103 103),(R (R Z2935 u59 59) u61 61),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2115,Z2992⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4124,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u94 (R u82 Z1325 82) 94),Z2271,Z3462⟩,⟨Z616,(R u63 (R u31 Z1562 31) 63),Z2537,Z3786⟩,⟨(R Z826 u79 79),Z1887,Z2755,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1168,(R (R Z2195 u47 47) u59 59),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R (R Z1392 u95 95) u123 123),(R Z2328 u125 125),Z3613⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z2804,Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4065,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1210,Z2223,(R (R Z3203 u30 30) u64 64)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,Z1427,Z2367,Z3668⟩,⟨(R Z746 u47 47),(R u39 Z1752 39),Z2671,Z3862⟩,⟨Z964,(R u39 Z2021 39),Z2891,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4090,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1231,Z2250,Z3339⟩,⟨(R Z559 u79 79),(R u93 Z1490 93),(R Z2461 u64 64),Z3733⟩,⟨Z792,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨Z1023,Z2064,Z2948,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2145 98),Z2998⟩,⟨⟨Z359,Z4128,Z359,Z359⟩,Z1341,Z2281,Z3488⟩,⟨Z620,(R u63 (R u31 Z1573 31) 63),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u103 103),Z2762,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1179 u95 95),Z2200,Z3117⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1401,Z2337,Z3619⟩,⟨(R Z695 u30 30),(R u98 (R u65 Z1695 65) 98),(R Z2641 u123 123),Z3833⟩,⟨Z917,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z2841 127),Z3951⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1214,Z2229,(R u94 Z3223 94)⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1432,Z2377,Z3683⟩,⟨Z780,(R u39 Z1765 39),Z2681,Z3868⟩,⟨(R u18 Z981 18),Z2031,(R Z2907 u128 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z302,Z4096,Z302,Z302⟩,(R u93 Z1268 93),Z2255,Z3380⟩,⟨(R Z564 u79 79),(R u94 (R u93 Z1529 93) 94),Z2472,Z3739⟩,⟨Z796,(R u98 Z1836 98),Z2732,Z3905⟩,⟨(R u93 Z1057 93),Z2076,(R (R Z2961 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u98 Z2154 98),Z3013⟩,⟨⟨Z369,Z4132,Z369,Z369⟩,Z1369,(R (R Z2302 u47 47) u61 61),Z3496⟩,⟨Z631,(R (R Z1632 u30 30) u64 64),(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2781,Z3933⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,Z1191,Z2209,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1410,Z2345,Z3635⟩,⟨(R u94 Z717 94),(R u98 Z1735 98),(R Z2646 u123 123),Z3840⟩,⟨Z950,Z2011,(R Z2855 u103 103),Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,Z2235,Z3317⟩,⟨Z530,Z1438,(R u127 Z2420 127),Z3706⟩,⟨Z784,Z1792,Z2693,Z3876⟩,⟨(R u82 Z999 82),Z2054,(R Z2911 u128 128),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4101,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u93 Z1280 93),Z2261,Z3437⟩,⟨Z585,(R u94 (R u93 Z1534 93) 94),(R Z2484 u128 128),Z3759⟩,⟨Z817,Z1852,Z2739,Z3912⟩,⟨(R u93 Z1064 93),Z2091,Z2966,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2109,Z2977⟩,⟨⟨Z329,Z4121,Z329,Z329⟩,(R u94 (R u82 Z1319 82) 94),Z2268,Z3456⟩,⟨Z598,(R u94 Z1541 94),Z2499,Z3765⟩,⟨Z822,(R u39 Z1868 39),(R Z2751 u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1158,Z2170,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z400,Z4138,Z400,Z400⟩,(R (R Z1389 u95 95) u123 123),(R Z2325 u125 125),Z3546⟩,⟨(R u93 Z663 93),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2789,Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1201,(R Z2220 u123 123),(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1424,Z2358,Z3656⟩,⟨(R u31 Z736 31),(R u98 (R Z1745 u66 66) 98),Z2655,Z3859⟩,⟨Z961,(R u39 Z2018 39),(R (R Z2883 u55 55) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z249,Z4083,Z249,Z249⟩,Z1226,Z2242,Z3333⟩,⟨Z548,(R u94 (R u93 Z1478 93) 94),(R (R Z2458 u47 47) u64 64),Z3722⟩,⟨Z789,(R u34 Z1802 34),Z2700,Z3895⟩,⟨(R u82 Z1010 82),(R Z2060 u103 103),(R (R Z2938 u59 59) u61 61),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2117,Z2994⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4125,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u82 Z1329 82),Z2273,Z3463⟩,⟨Z617,(R u63 (R u31 Z1563 31) 63),Z2538,Z3787⟩,⟨(R Z827 u79 79),Z1888,Z2756,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1174,(R (R Z2196 u47 47) u59 59),Z3111⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3614⟩,⟨Z676,(R u98 (R u65 Z1689 65) 98),Z2624,Z3830⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z2805,Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4066,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,Z2224,Z3220⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1428,Z2368,Z3670⟩,⟨Z777,Z1754,Z2678,Z3863⟩,⟨Z965,Z2027,Z2897,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z275,Z4092,Z275,Z275⟩,Z1235,Z2252,Z3341⟩,⟨(R Z560 u79 79),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2463,Z3735⟩,⟨Z793,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨(R Z1044 u29 29),Z2065,Z2958,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4020,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3001⟩,⟨⟨Z361,Z4129,Z361,Z361⟩,(R u31 Z1346 31),(R (R Z2297 u47 47) u61 61),Z3489⟩,⟨Z622,Z1606,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z2767,Z3929⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R Z1180 u95 95),Z2203,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1402,Z2339,Z3620⟩,⟨(R Z697 u30 30),(R u34 Z1723 34),(R Z2642 u123 123),Z3835⟩,⟨Z938,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u127 Z2843 127),Z3952⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4071,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z520,Z4166,Z520,Z520⟩,Z1433,Z2380,Z3684⟩,⟨Z781,Z1770,Z2682,Z3873⟩,⟨(R u18 Z983 18),Z2051,Z2908,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4097,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u93 Z1273 93),Z2256,Z3392⟩,⟨Z565,(R u94 (R u93 Z1530 93) 94),Z2476,Z3741⟩,⟨Z797,(R u98 Z1837 98),Z2733,Z3908⟩,⟨(R u93 Z1058 93),Z2077,(R Z2963 u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u31 Z1134 31),(R u98 Z2157 98),Z3016⟩,⟨⟨Z377,Z4134,Z377,Z377⟩,Z1370,Z2307,Z3505⟩,⟨(R Z644 u29 29),(R u94 Z1643 94),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),Z2782,Z3935⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,Z1192,Z2211,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1413,Z2348,Z3639⟩,⟨Z719,(R u98 Z1736 98),Z2647,Z3841⟩,⟨Z951,(R u39 Z2013 39),Z2859,Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4075,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1222,Z2236,Z3323⟩,⟨Z531,Z1439,(R (R Z2430 u79 79) u103 103),Z3716⟩,⟨Z785,(R Z1794 u103 103),Z2694,Z3877⟩,⟨(R u82 Z1000 82),Z2055,Z2912,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4102,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1285,Z2262,Z3439⟩,⟨Z586,(R u94 (R u93 Z1535 93) 94),(R Z2485 u128 128),Z3760⟩,⟨Z818,(R u39 Z1854 39),(R Z2747 u125 125),Z3913⟩,⟨Z1065,Z2093,Z2968,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
