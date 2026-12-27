import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2567254 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051376877596) (lf 90119) (lf 90119)) (lf 129205167055019) (lf 120410819158163) (lf 13724936103172250435636)) (node (node (lf 87420906365067) (lf 131956831289446) (lf 87420906365067) (lf 87420906365067)) (lf 133603213598867) (lf 51133398212635) (lf 3195139)) (node (lf 1253401) (lf 68723570860085) (lf 53332555800657) (lf 3293509)) (node (lf 10671562897) (lf 119860459298954) (lf 62129722712141) (lf 3391859))) (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 16443449557) (lf 1990887)) (node (lf 7674638247921714299016) (lf 12685058197) (lf 1810525) (lf 3244315)) (node (lf 50029859659795) (lf 178126521466952) (lf 15705358563) (lf 3359063)) (node (lf 12081004712) (lf 15906611405) (lf 132507057627309) (lf 3187075))) (node (node (node (lf 900812294652559497) (lf 136351925076026) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768688294) (lf 14430036119) (lf 13872528070709319761976)) (node (lf 14161436819) (lf 31339772813337) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 120409073885339) (lf 126458200129735) (lf 1908841) (lf 3375457)) (node (lf 1035923583082487942) (lf 6510223433) (lf 132507057660081) (lf 102264245534736))) (node (node (node (lf 24740957921293) (lf 133055269191766) (lf 24740957921293) (lf 24740957921293)) (lf 1080961228892078224) (lf 66526426767385) (lf 139104597410012)) (node (lf 47830836371463) (lf 32439015923739) (lf 139103322218653) (lf 3424567)) (node (lf 10537361549) (lf 15638077641) (lf 59930565173323) (lf 3359083)) (node (lf 32438747504683) (lf 1008921229187940496) (lf 16443662515) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 1089988771796639890) (lf 139104933028053)) (node (node (lf 96217938927759) (lf 131957099724906) (lf 96217938927759) (lf 96217938927759)) (lf 3825639475) (lf 12765570287955624935450) (lf 3326211)) (node (lf 10330573028832560988168) (lf 11658900734477227950124) (lf 12987084341976450695256) (lf 3244363)) (node (lf 15100780697) (lf 5436448843) (lf 68727060930637) (lf 3539315))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1761367) (lf 1892535)) (node (lf 5570224147) (lf 31339772796951) (lf 53332555816989) (lf 3408159)) (node (lf 50031738707987) (lf 14228750536) (lf 57731273482311) (lf 3490135)) (node (lf 30239724199943) (lf 5436399631) (lf 1135039063399170220) (lf 3416479))) (node (node (node (lf 5033287691) (lf 1835104) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 66526426882133) (lf 136905641238745)) (node (lf 1237015) (lf 66524279136281) (lf 123709890977997) (lf 3359023)) (node (lf 120407194820747) (lf 1646665) (lf 66527500755017) (lf 3514795)) (node (lf 3825541159) (lf 6510223377) (lf 132506990543024) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 63225475784723) (lf 123709622509769) (lf 1139544861982818492)) (node (lf 84023517546404981246148614) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3211577)) (node (lf 1302559) (lf 15638012041) (lf 1630362445917470762) (lf 3506539)) (node (lf 58827831894059) (lf 63227757764691) (lf 16309313715) (lf 136349643374616)))) (node (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 6241820755) (lf 1135043461982863540)) (node (node (lf 783705509597364358) (lf 133057014022256) (lf 783705509597364358) (lf 783705509597364358)) (lf 7852204085) (lf 121510733373595) (lf 3482023)) (node (lf 17044376608779) (lf 103916399599773) (lf 15101305041) (lf 3408207)) (node (lf 123155906789528) (lf 7315529805) (lf 13429788193594314162220) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 138550679928886) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417126) (lf 12617996333166656897094) (lf 70926621122649)) (node (lf 10134659219) (lf 1396146674501828630) (lf 51133398229021) (lf 3522847)) (node (lf 87421711769747) (lf 56630687899719) (lf 1612345848116297766) (lf 3391835)) (node (lf 10847144907794660253702) (lf 1504246260973486094) (lf 70926084153393) (lf 3441023))) (node (node (node (lf 10403029131) (lf 1982578) (lf 10403029131) (lf 10403029131)) (lf 11216124826914795126824) (lf 53332287348761) (lf 14020102025498824900700)) (node (lf 30238650343447) (lf 101717107974297) (lf 121510733455517) (lf 3506479)) (node (lf 6862900449933387776138) (lf 5973352521) (lf 136905372803303) (lf 3424615)) (node (lf 11879653543) (lf 62128917192721) (lf 64329148424243) (lf 136349106503696))) (node (node (node (lf 2080514063) (lf 138553095848026) (lf 2080514063) (lf 2080514063)) (lf 63225878437907) (lf 123709622493337) (lf 8658067577)) (node (lf 100615582834823) (lf 102816351084699) (lf 794719) (lf 3522875)) (node (lf 1288081172555055118) (lf 7181279307) (lf 130307900137643) (lf 3309933)) (node (lf 10994736874783114616842) (lf 50033618214931) (lf 2007157) (lf 102265050841116)))) (node (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 14564368595) (lf 2040051)) (node (node (lf 11879456911) (lf 138555109113976) (lf 11879456911) (lf 11879456911)) (lf 12148170901) (lf 120960977617050) (lf 3375377)) (node (lf 32437539397643) (lf 139100905906333) (lf 63229100089443) (lf 3539279)) (node (lf 160532187676712) (lf 14832738507) (lf 139104127639757) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 123157785346106) (lf 110511187370119) (lf 110511187370119)) (lf 97318524510375) (lf 14564384979) (lf 70926620893241)) (node (lf 12013723795) (lf 12282388631) (lf 68725987057741) (lf 3260709)) (node (lf 102814874558611) (lf 56630687883271) (lf 15638257831) (lf 3539291)) (node (lf 127004935774343) (lf 1712209) (lf 13577380161132188794928) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 123159664394326) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 66526963769429) (lf 14020088509751603462204)) (node (lf 30238650327059) (lf 1531963) (lf 139103322218709) (lf 3309875)) (node (lf 1286173) (lf 14564270279) (lf 136905372803241) (lf 3211625)) (node (lf 11879653513) (lf 132506252353737) (lf 1666395641519685682) (lf 100065759117336))) (node (node (node (lf 25840603750407) (lf 133055940280416) (lf 25840603750407) (lf 25840603750407)) (lf 102816485367955) (lf 136904298930329) (lf 8658034785)) (node (lf 100615985488007) (lf 103366643761306) (lf 778327) (lf 3178821)) (node (lf 87421510402190) (lf 58829979607051) (lf 129758144315562) (lf 3457393)) (node (lf 129204361732267) (lf 12470512451469814947858) (lf 68727329415253) (lf 123155772080156))))) (node (node (node (node (node (lf 155659) (lf 136349911810076) (lf 155659) (lf 155659)) (lf 129204361715851) (lf 133605361377491) (lf 139104933028083)) (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 1089971177462849682) (lf 50033349713947) (lf 3227907)) (node (lf 13745439023113) (lf 33539064438813) (lf 70925010313297) (lf 3342661)) (node (lf 15100797081) (lf 128656552321162) (lf 62129722712109) (lf 3424627))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 16443482325) (lf 1990871)) (node (lf 1204243) (lf 16443220149) (lf 53332555817045) (lf 3375389)) (node (lf 32437673615371) (lf 1679561) (lf 16242229475) (lf 3408215)) (node (lf 1368103) (lf 15906480269) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 972895731106496662) (lf 16712114409)) (node (lf 15944596496403) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 102815008776339) (lf 117661167575174) (lf 66528037642343) (lf 3408225)) (node (lf 1035927981128999046) (lf 7583965257) (lf 132506789224625) (lf 1179664))) (node (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 103972048137830297449857048) (lf 139104597409980)) (node (lf 47832447049751) (lf 1414163272303001642) (lf 139103053717661) (lf 3473719)) (node (lf 12684861595) (lf 14027399305) (lf 59930564976683) (lf 3391851)) (node (lf 58827026571307) (lf 1080978823225868432) (lf 134706483716275) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 1294366) (lf 1204363) (lf 1204363)) (lf 1053937981860438154) (lf 1089990970819895442) (lf 139104933028021)) (node (node (lf 96217938911371) (lf 133056611369066) (lf 96217938911371) (lf 96217938911371)) (lf 4094074931) (lf 12765570287405265141786) (lf 3350935)) (node (lf 7969822186296669536392) (lf 11658900734476825231388) (lf 12987084341976450695248) (lf 3342667)) (node (lf 15100780689) (lf 6241755211) (lf 68727060930605) (lf 3178869))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 48934106587207) (lf 1761463)) (node (lf 3422773267) (lf 31339772698647) (lf 68725718605909) (lf 3440927)) (node (lf 50031738707979) (lf 1630279) (lf 57731273482279) (lf 3539287)) (node (lf 56628540203047) (lf 6375956551) (lf 1974385) (lf 3359103))) (node (node (node (lf 2885902347) (lf 1884262) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 48934106603545) (lf 1121530463204868280)) (node (lf 17044108140563) (lf 66524279119897) (lf 139103322218715) (lf 3408175)) (node (lf 120409073901723) (lf 5436416071) (lf 66527500754985) (lf 3539297)) (node (lf 7046766631) (lf 7583965201) (lf 132506722107568) (lf 126453501706256))) (node (node (node (lf 17043571204107) (lf 128657491050586) (lf 17043571204107) (lf 17043571204107)) (lf 32439284424723) (lf 136904298930391) (lf 1139544861982818492)) (node (lf 87421443301523) (lf 103916399648939) (lf 9298167940976408625308) (lf 3359035)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 1630362445917274154) (lf 3539307)) (node (lf 58827026554891) (lf 63228026200147) (lf 16309182643) (lf 138548666662936)))) (node (node (node (node (lf 2617368583) (lf 126454441230366) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 7852433491) (lf 1117027414004367540)) (node (node (lf 44533509398543) (lf 136355548954736) (lf 44533509398543) (lf 44533509398543)) (lf 7852236853) (lf 120410684874907) (lf 3514795)) (node (lf 32437673631771) (lf 139100906021037) (lf 15101272273) (lf 3440975)) (node (lf 123155906789520) (lf 7315628109) (lf 139104396091627) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 1523770) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417102) (lf 12617996333166656897046) (lf 66528306077785)) (node (lf 12013707411) (lf 1396146674501730326) (lf 68725718605853) (lf 3178789)) (node (lf 87421711769739) (lf 6912925767) (lf 1612345848116068390) (lf 3440987)) (node (lf 100617059377319) (lf 1504253957957566478) (lf 13577380161132188991568) (lf 3473791))) (node (node (node (lf 11476770955) (lf 2031736) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 66526426882121) (lf 14020102025498824900668)) (node (lf 47830836387863) (lf 136901614297269) (lf 139103053766861) (lf 3522863)) (node (lf 8043492070650799079562) (lf 7047094345) (lf 132506789404873) (lf 3457383)) (node (lf 12416524455) (lf 132506252353741) (lf 63228563054643) (lf 138548129792016))) (node (node (node (lf 3154255887) (lf 126458870415456) (lf 3154255887) (lf 3154255887)) (lf 11289668611578937106450) (lf 136903762026649) (lf 8658067569)) (node (lf 118207768879239) (lf 846779546229620890) (lf 6376087639) (lf 3178813)) (node (lf 1288081172555022350) (lf 7181393995) (lf 129207851638955) (lf 3342701)) (node (lf 10994736881380184383498) (lf 63227757748243) (lf 68727597867123) (lf 1277980)))) (node (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 14832804051) (lf 2040039)) (node (lf 14026940559) (lf 16443154611) (lf 120960977551514) (lf 3162391)) (node (lf 50029725442059) (lf 851282596235411612) (lf 194620672491619) (lf 3162451)) (node (lf 1417385) (lf 15906480331) (lf 139104127639725) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 97318524510351) (lf 14564384967) (lf 13872528070710125199448)) (node (lf 14161207443) (lf 12282290327) (lf 53332555702301) (lf 3309861)) (node (lf 120407060603027) (lf 12027736550504451858438) (lf 15504007335) (lf 3244381)) (node (lf 100617059360903) (lf 6510223437) (lf 13577380161131920359472) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 126458199326806) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 66526426865689) (lf 139104664527069)) (node (lf 47830836371475) (lf 33539064487979) (lf 123709890928797) (lf 3326259)) (node (lf 51131384569869) (lf 15638012103) (lf 132506789159081) (lf 3260777)) (node (lf 15637815465) (lf 132505178546321) (lf 1666395090623021106) (lf 102264782405656))) (node (node (node (lf 2080497671) (lf 136354475212896) (lf 2080497671) (lf 2080497671)) (lf 133603213615283) (lf 136903761928345) (lf 8657969249)) (node (lf 118208171532423) (lf 102816283967642) (lf 6376054815) (lf 3195205)) (node (lf 10671595673) (lf 12175328519691929477130) (lf 129207784521898) (lf 3482023)) (node (lf 102815948431499) (lf 12470512453668838203410) (lf 68727329415221) (lf 126454307012636))))) (node (node (node (node (node (lf 141838208024582) (lf 138548935098396) (lf 141838208024582) (lf 141838208024582)) (lf 129205167022219) (lf 120410953375891) (lf 139104664576213)) (node (node (lf 87420906365063) (lf 136354877866086) (lf 87420906365063) (lf 87420906365063)) (lf 1089973376486105234) (lf 12765570287955625001034) (lf 3260675)) (node (lf 48932092846103) (lf 68723570860077) (lf 70925010280529) (lf 3342663)) (node (lf 15100797073) (lf 128657491845258) (lf 68726792478797) (lf 3473779))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 16443416725) (lf 1990839)) (node (lf 1812127763) (lf 16443154581) (lf 53332555817037) (lf 3522845)) (node (lf 50029859659787) (lf 1745097) (lf 16242262243) (lf 3424599)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 1080994218401956012) (lf 3375485))) (node (node (node (lf 1812062219) (lf 1753174) (lf 1812062219) (lf 1812062219)) (lf 96768768688270) (lf 1777753) (lf 16712114393)) (node (lf 46731190542357) (lf 31339772715033) (lf 105181121531399715324264476) (lf 3309867)) (node (lf 120407194820755) (lf 126457260597382) (lf 62129454243913) (lf 3440993)) (node (lf 1035927981531652230) (lf 5436416017) (lf 132506990739664) (lf 117657408552976))) (node (node (node (lf 774704907479523466) (lf 138552827412566) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225610018867) (lf 123709622509781) (lf 139104597278908)) (node (lf 47832446984199) (lf 1414163272303001626) (lf 139103053652125) (lf 3506487)) (node (lf 14832345243) (lf 15638143177) (lf 58830516477995) (lf 3441003)) (node (lf 58827831877675) (lf 1728595) (lf 134706483585203) (lf 126454038577176)))) (node (node (node (node (lf 9799024774) (lf 117658348077086) (lf 9799024774) (lf 9799024774)) (lf 1053944578930204810) (lf 1744981) (lf 136905641074869)) (node (node (lf 96217938911367) (lf 136355146301546) (lf 96217938911367) (lf 96217938911367)) (lf 7852171315) (lf 121510733439179) (lf 3416479)) (node (lf 1269787) (lf 103916399665309) (lf 12987084341976450662480) (lf 3457357)) (node (lf 15100747921) (lf 7315497035) (lf 13429734148749316948012) (lf 3228021))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 48934106587159) (lf 1117025763931635894)) (node (lf 5570256915) (lf 30239992635415) (lf 51133398294557) (lf 3473695)) (node (lf 85231410240267290920763402) (lf 5839069255) (lf 57731273252903) (lf 3178841)) (node (lf 56628003266567) (lf 5033746447) (lf 62129722695729) (lf 3383707))) (node (node (node (lf 5033385995) (lf 1917034) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 53332287348809) (lf 2072701)) (node (lf 30238247673875) (lf 66524279021593) (lf 123709890977949) (lf 3440943)) (node (lf 120409073868947) (lf 5973286983) (lf 13282160193960348811304) (lf 3162467)) (node (lf 7046832169) (lf 62128917192781) (lf 1085497268139327664) (lf 128652524994576))) (node (node (node (lf 1140973579) (lf 131956025983066) (lf 1140973579) (lf 1140973579)) (lf 63225878470707) (lf 136903762043081) (lf 1056863)) (node (lf 87421443301511) (lf 103916399648923) (lf 6510338139) (lf 3391803)) (node (lf 10551960965571011592206) (lf 1663051) (lf 1630361895557480490) (lf 3178861)) (node (lf 58827831861259) (lf 63227623530515) (lf 133605898215603) (lf 86871887822876)))) (node (node (node (node (lf 4764852231) (lf 128653464518686) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 6241853525) (lf 1135041812513849524)) (node (node (lf 10035244958226898321416) (lf 138554572243056) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12416622771) (lf 120960977617098) (lf 3547567)) (node (lf 50029859676187) (lf 139100906021021) (lf 123709823844560) (lf 3457359)) (node (lf 123155772539024) (lf 100344827939109294114947084) (lf 132507057873101) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 117660227125306) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899384334) (lf 12617996333166656798742) (lf 66528305946681)) (node (lf 14161191059) (lf 1396146124410372118) (lf 68725987057749) (lf 3195173)) (node (lf 102815008792731) (lf 5839052807) (lf 1612345298024710182) (lf 3473755)) (node (lf 96218610196615) (lf 1504253957957533710) (lf 13577380161132188991536) (lf 3506559))) (node (node (node (lf 10403045515) (lf 2064508) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 48934106505241) (lf 14020102025498824769596)) (node (lf 47830433718279) (lf 136901614280857) (lf 121510733389981) (lf 3211569)) (node (lf 8043618171440365453450) (lf 7047159881) (lf 132506789404841) (lf 3506535)) (node (lf 15637749927) (lf 123709085556881) (lf 1666395641519816786) (lf 85772107743256))) (node (node (node (lf 2080497675) (lf 128657893703776) (lf 2080497675) (lf 2080497675)) (lf 11289920815357093109778) (lf 136904298930377) (lf 8658067553)) (node (lf 100615985488019) (lf 103366643826858) (lf 778331) (lf 3350935)) (node (lf 10671579287) (lf 6107521035) (lf 129758144512202) (lf 3285391)) (node (lf 102816082665643) (lf 63228026183699) (lf 66528306159701) (lf 117658213859356)))) (node (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 16443416787) (lf 2040023)) (node (lf 11879456909) (lf 12685090997) (lf 990912328639266970) (lf 3293463)) (node (lf 50031738724379) (lf 1135011022027194524) (lf 194621209395299) (lf 3277139)) (node (lf 1482921) (lf 14832771277) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 128655343566906) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524477583) (lf 14430134471) (lf 13872528070710125199416)) (node (lf 12013756563) (lf 828762948696850582) (lf 68725987057693) (lf 3326245)) (node (lf 102814874558603) (lf 118210990497927) (lf 15503777959) (lf 3293533)) (node (lf 127005875364007) (lf 7583965261) (lf 132507057856721) (lf 86871082516496))) (node (node (node (lf 13624369291) (lf 128657222615126) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 66526963769417) (lf 139104664395965)) (node (lf 47832446984211) (lf 33539064487963) (lf 139103322218701) (lf 3359031)) (node (lf 10478020865789331144716) (lf 13490512009) (lf 1117020816129196200) (lf 3309929)) (node (lf 15637881001) (lf 132506252353681) (lf 16443662563) (lf 1245208))) (node (node (node (lf 3154239495) (lf 138553498501216) (lf 3154239495) (lf 3154239495)) (lf 102816619585683) (lf 1794139) (lf 3162371)) (node (lf 118209782210711) (lf 1548349) (lf 778271) (lf 3227973)) (node (lf 10671595665) (lf 129207314784459) (lf 1941613) (lf 3539313)) (node (lf 129205167038635) (lf 120410953392339) (lf 68727597867061) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (lf 837765199746654346) (lf 133605361344659) (lf 139104664576181)) (node (node (lf 96216999387271) (lf 138553901154406) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 12765570287955625000986) (lf 3293443)) (node (lf 10330573028832560988180) (lf 68723570860061) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 10537345169) (lf 1679437) (lf 68726792478765) (lf 3506547))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 9003002018649834406036) (lf 1892567)) (node (lf 3422740499) (lf 1499191) (lf 68725987057755) (lf 3359007)) (node (lf 50031738740763) (lf 1745101) (lf 1892455) (lf 3473751)) (node (lf 56628540153895) (lf 5436432399) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 2885804043) (lf 1785946) (lf 2885804043) (lf 2885804043)) (lf 96768768655502) (lf 53332287348821) (lf 16712016089)) (node (lf 810733705035423890) (lf 66524279136297) (lf 123709890978005) (lf 3326251)) (node (lf 102815008776331) (lf 126458200121478) (lf 62129454243881) (lf 3490145)) (node (lf 1384489) (lf 7584096337) (lf 132506990739632) (lf 119856431841296))) (node (node (node (lf 918828892453707914) (lf 123159932829786) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878454323) (lf 136903762043093) (lf 139104060407996)) (node (lf 84023517438318590189256710) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3522871)) (node (lf 14832607389) (lf 14564270217) (lf 1630362445917470794) (lf 3457387)) (node (lf 32438747488267) (lf 50033618231379) (lf 16309313747) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 119857371365406) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 5973385299) (lf 139104664330421)) (node (node (lf 711647915559436422) (lf 138554169589866) (lf 711647915559436422) (lf 711647915559436422)) (lf 4094107701) (lf 121510733439131) (lf 3449251)) (node (lf 17044376608787) (lf 139100906021045) (lf 15101305049) (lf 3359055)) (node (lf 86871888822416) (lf 6241787981) (lf 13429788191944845393964) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841409253391) (lf 48934106488855) (lf 2039929)) (node (lf 5570453523) (lf 1396146674501828646) (lf 68725718605901) (lf 3490079)) (node (lf 85232590957988797898440714) (lf 6912811079) (lf 1612345848116297798) (lf 3211609)) (node (lf 56628540137479) (lf 1504253957957566534) (lf 70926084186193) (lf 3408255))) (node (node (node (lf 5033517067) (lf 1966192) (lf 5033517067) (lf 5033517067)) (lf 62125695639569) (lf 66526963769431) (lf 68727329366109)) (node (lf 17044108140551) (lf 11511025036863824265240) (lf 139103053766869) (lf 3457327)) (node (lf 120409073868939) (lf 7047028807) (lf 13282196226605859799080) (lf 3408231)) (node (lf 7046897705) (lf 62128917192777) (lf 1990771) (lf 131951059927056))) (node (node (node (lf 1140973575) (lf 136354072559706) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 136904298930389) (lf 25636634718)) (node (lf 118208171548823) (lf 103916399583387) (lf 6510338135) (lf 3440955)) (node (lf 1288081172555055126) (lf 6107537483) (lf 130307900334283) (lf 3244397)) (node (lf 10994520702001000833034) (lf 63228026216531) (lf 1099011914909499570) (lf 100066027552796)))) (node (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 7852499029) (lf 1135043461982617780)) (node (node (lf 10035389090457605734408) (lf 136355683172466) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685058227) (lf 990912328639266970) (lf 3383707)) (node (lf 32437539397651) (lf 139100905971869) (lf 1859683) (lf 3490127)) (node (lf 434217) (lf 14027432139) (lf 132507057873069) (lf 3375481))) (node (node (node (lf 110510650499207) (lf 119859250413626) (lf 110510650499207) (lf 110510650499207)) (lf 1360112928808026126) (lf 12617996332616565440534) (lf 70926621024345)) (node (lf 10403111059) (lf 12282388647) (lf 53332555767837) (lf 3227941)) (node (lf 120407194837147) (lf 6912794631) (lf 15638257891) (lf 3490139)) (node (lf 127005338443943) (lf 1504253957554880526) (lf 13577312604388730732592) (lf 3539327))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 66526426882073) (lf 14020102025498287898684)) (node (lf 47832447000599) (lf 136901614182553) (lf 139103053766813) (lf 3277107)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 136905372803273) (lf 3178857)) (node (lf 12416589993) (lf 132505178579089) (lf 1666395641519816754) (lf 86871619387416))) (node (node (node (lf 3154239499) (lf 131956428636256) (lf 3154239499) (lf 3154239499)) (lf 102816619602099) (lf 123709622395033) (lf 8658034801)) (node (lf 118208171532435) (lf 103366643826842) (lf 6376087583) (lf 3547567)) (node (lf 10671579279) (lf 7181262859) (lf 129758144512170) (lf 3375473)) (node (lf 96218878664843) (lf 12470404365078758055954) (lf 66528306159669) (lf 119857237147676)))) (node (node (node (node (lf 11208302727) (lf 1425454) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 14832836821) (lf 2039991)) (node (lf 11879456905) (lf 16443187381) (lf 120410617757850) (lf 3522841)) (node (lf 32437673615379) (lf 630857) (lf 133606435250403) (lf 3342675)) (node (lf 1482925) (lf 15906513101) (lf 139104396091565) (lf 3539321))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218744414351) (lf 14430134423) (lf 13872528070710125068344)) (node (lf 14161240211) (lf 1515577) (lf 68725718491165) (lf 3211559)) (node (lf 120407060603019) (lf 127007083520135) (lf 1044962122311188646) (lf 3318163)) (node (lf 127005338427527) (lf 5436448785) (lf 132507057856689) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 131955757547606) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 66526963769369) (lf 139104127525053)) (node (lf 30238650327047) (lf 33539064422427) (lf 123709890863261) (lf 3408183)) (node (lf 10478164998020038606860) (lf 14564335817) (lf 1925227) (lf 3342697)) (node (lf 1400875) (lf 1080987069898653896) (lf 16443662547) (lf 117657945423896))) (node (node (node (lf 3154370575) (lf 128658296356966) (lf 3154370575) (lf 3154370575)) (lf 133603213631667) (lf 51133398278171) (lf 3187075)) (node (lf 7896026202252887867526) (lf 33539064504349) (lf 1843297) (lf 3260741)) (node (lf 15100797085) (lf 129207314768011) (lf 68727060930667) (lf 3359091)) (node (lf 102816082649227) (lf 133605361361107) (lf 13724936101522781667380) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e3e1824d103d 0x22761e384f1075d 0x16ea44fc35f0651 0x1eb435348a19136) (w 0x228e3ce86cc8d4f 0x1e6a452c12702dd 0x1eb436448a78f3a 0x1e6c3ce87449153)) (q (w 0x1e6e2a1863a8e8b 0x22ae34b87ab0cdd 0x1eaa456c7ad0f2d 0x19bc3a088af8f5a) (w 0x1baa459c50d1163 0x1a443a948b58f5a 0x1e5a45cc535116f 0x22ee33788af915e))) (q (q (w 0x1dda456c8ad0db9 0x1ac23d5c7ab0f5a 0x1e543b746b18d2a 0x163e190858f0dfa) (w 0x8c245ec2010491 0x77c17c48bf8356 0x230e45487769183 0x1a4c462c7b50cdd)) (q (w 0x1a543db48c78d5e 0x1dec35648c98cde 0xf4428648cb8d9e 0x2336093817087a3) (w 0x8ca450c5431141 0xa0400648cf83d2 0x3f607e817891a3 0x19c42fe83010ca5)))) (q (q (q (w 0x17f61ab83448603 0x2152469c1891091 0x235642388490996 0x1bf246bc5930b89) (w 0x1304190873b0f2a 0x23662c985748983 0x236e42a83151065 0x1d0e3d387a90e85)) (q (w 0x1e9246ec31505ed 0x1d243a348df8d2e 0x23863bd87148e8f 0x1b4438bc7490e2d) (w 0x238e34786e08da3 0x2152472c7a90dd9 0x23a646988e78cea 0x1af4190868b0e05))) (q (q (w 0x1ec63d8866e91d7 0xca2464c8c90dcd 0x1b3a476c4dd09b2 0x52400648ef8d22) (w 0x1b92479c14511e3 0x1e7439248f58d26 0x10d447bc6ab0e4b 0x1c863d6872091f3)) (q (w 0x238c35548fb8f2e 0x16ec34a877c91fb 0x1b3c3bd87b28efb 0x23fe11a86cf8cde) (w 0x8d4480c6950da5 0x1c9438949038e56 0x241e1da8435120b 0x20ba484c4d30651))))) (q (q (q (q (w 0x242e4138823089e 0x1e9a390c7210e81 0x1a4c357490d8f52 0x1abe37c83208d27) (w 0x1a2e0cc868b0d79 0x3235ec14b02f1 0x50c006490f83fe 0x8041204911828e)) (q (w 0x245604581789227 0x8042bc4917828e 0xb9447286de9233 0x1eb4387491b856a) (w 0x1cc248fc741123b 0x248e39189218f52 0x214a492c67110a5 0x238435649278cee))) (q (q (w 0x214a495c3b51253 0x1c9a496c8490cf2 0x24c6299892f916e 0x5ca451c8a30dc1) (w 0x1e74389493391f2 0x24de0de8248926b 0x214249cc3ef10d1 0x24f6423893b87de)) (q (w 0x211249fc5430a65 0x146440a4907920e 0x21d24a1c8191283 0x45443349458a32) (w 0x232c0b949478ff2 0x17f42e548cb846a 0x171c1b0855c8bfb 0x1d243da49498b92)))) (q (q (q (w 0x252e46381728f6b 0x25361af83650b95 0x219a3bcc6910ef1 0x253e3fc887d0966) (w 0xb9a3b0c7ad0ec1 0xf9422147ad83d2 0x1e743c149518656 0x169a4aac6ef12a7)) (q (w 0x255e2e585c7073e 0xe641c141dd83ba 0x97a4acc499093e 0x6ac434495b83ae) (w 0x1d843d2495d904a 0x195446f877e8ec3 0x19b413683070bae 0x257e3cb864091bf))) (q (q (w 0x258607d80f70019 0x258e14a829d05ed 0x2436328890d0f31 0x7a411b88a3055d) (w 0x87410548a384da 0x259e3d0867c92cb 0x25a60cc80050d66 0x206a4b5c1e303d6)) (q (w 0x1ea43c0496d8be6 0x25c6202895892df 0x1d3a4b9c1e9046d 0x218a4bac7810f52) (w 0x216a4bbc8850c4e 0x25de4bb861b0c3a 0x21824b6c96d1039 0x218a430c6190c3a)))))) (q (q (q (q (q (w 0x218643088970c46 0x124bcc4f11091 0x17624bdc67f0cfa 0x86c106497d8be6) (w 0x26063d486ca92ff 0x25fe124897f048d 0x12624c1c41b09d5 0x1d842b649858296)) (q (w 0xbec17e81df0caa 0x23023b0c66d05ee 0x1d9432a856d05fa 0x1e0c34b868f0f4a) (w 0x1d8413185d70efe 0x126424f84a106da 0x6ac15947618cda 0x261e13682e89183))) (q (q (w 0x1bc24c4c1ab046d 0x6ac29a46958d2a 0x1a4634886e28de3 0x262e02d805d0af5) (w 0x19b431e852b055d 0x17241b083e0931b 0x1642bd498f8b8e 0x230c11a499180ae)) (q (w 0x264e2a186409187 0x19824cac5930aed 0x77c12449978be2 0x1bac15782e90346) (w 0x80412246eb8dba 0x17c417e86649333 0xd9c0ec80409337 0x19824cec43b005e)))) (q (q (q (w 0x187c43d499f8b26 0x186429149a1904e 0x18a429149a38c36 0x24224d3c625134b) (w 0x23cc24f4909899e 0x26ae21e833d1353 0x26b6247843f02f1 0x228a4d7c4210c25)) (q (w 0x26043c048a38356 0x17542be89969303 0x26c62f88664932f 0x1d9a4d9c14d0931) (w 0xa8c33049b58ef6 0x89412249b78cce 0x88412249b9843e 0x26e433389bb843a))) (q (q (w 0x26f60e882449373 0x9240e880290385 0x16c12449bf848a 0x1a443a949c192fe) (w 0x198415186128d23 0x9b417247538cce 0x27163d487629387 0x10fc24f49c78dbe)) (q (w 0x107420449c982f2 0x1e0c3ce87649397 0xb8a3c1c5d50ace 0x154c2e249cd8d2a) (w 0x27460d1853e939f 0x199a4e9c14b05f5 0x1e8438d49d58846 0x14ba4ebc6f90e37))))) (q (q (q (q (w 0x1e8438349d98a82 0x276e2e5884e8e0f 0x195a4c9c66d1325 0x24344c649dd8afe) (w 0x17cc164857d0bae 0x214429188530aee 0x18ac311861d1042 0x10143ee84990942)) (q (w 0x212442388450306 0x3427884f509f2 0x19b404681770116 0x2436293877f0dba) (w 0x214c4c6c61d1089 0xabc15a82c901ae 0x126c05f88f093bf 0x171442748f1892a))) (q (q (w 0x278e164885293c3 0x5e24f2c4f91089 0x13d440588470926 0x18ac4f249e789fa) (w 0x15b41d5853493d3 0x1a3434787630ea2 0x7a411b86cb0d9a 0x230c45043ab8a32)) (q (w 0x1e743a846cb9136 0x1e7626483288ec7 0x1252450c3070fe5 0xa401684430a1e) (w 0x202c42488471352 0x279427e84f109ea 0x26a627a88469187 0x7124f5c08b1359)))) (q (q (q (w 0x23c400689eb0c4e 0x101427e880b13d2 0x279446184f5108e 0x17c4332885493d7) (w 0xb942ec82fd060e 0x1b7c34686ed0f02 0x1fcc3ee826d13be 0x52c09b81831066)) (q (w 0x944e489ad021a 0x211c201885113d6 0x68c27e84f51016 0xf944f4882113ca) (w 0x5e23c0c9791186 0x70a461c02d11e6 0x27b60e289eb937a 0x202c42384411185))) (q (q (w 0x11064f284fd09ea 0x148c26585a90aed 0xe0c31184990bfa 0xd6c11f823d0336) (w 0xd140e281c30646 0xb402c800d080a 0x212442381450c4e 0x13f427884f51016)) (q (w 0xb42208059001a 0x7163c089e913ca 0x126211ec4fd1015 0x10140a284430a1e) (w 0x13c427a8849108e 0x3427e880b12c2 0x7143c089e500b2 0x26a40a281788883))))))) (q (q (q (q (q (q (w 0x3422089e512c2 0x189c4f645fd847a 0x11043c085fd00be 0x982220c9e513d2) (w 0x15044f045fd833e 0x1a5c3cb86411326 0x277c19486dd0736 0x111423284690a26)) (q (w 0x20cc22182c904da 0x60c0a584930fba 0x5e442888531096 0x211c311861d0c4e) (w 0x13c427a880b1092 0x1104012802909fa 0x27a44108781038a 0x71633681a313ca))) (q (q (w 0x6ac03983ab1099 0x91c194881f06fa 0x110c4ce836708ca 0x18ac41081c5005e) (w 0x189c425862310a2 0x6143e188f30306 0x5e40a5883312f2 0x1106124881e8757)) (q (w 0x261c1d881df00e6 0x1a3434786ed0e26 0x20840e286df0dc2 0x1a3e31188510c56) (w 0xc0c04b810302b9 0x19fc359819900c2 0xec403680050cfa 0x1bb4143868d0e22)))) (q (q (q (w 0x1a6435189870342 0x77c0fc824b04ae 0x1bac12482470d2e 0x69c0d580cd103e) (w 0xe0c34789df0562 0x14541dc839707c6 0xeac195833d0876 0x3c41982c904da)) (q (w 0x52c3e187f30fba 0x43402e88f30922 0x5e40c2817f0306 0x20844bc836d038a) (w 0x214c31188510c56 0x8f4313884b0c3a 0x1572030c9e71352 0x25e2e285c903b6))) (q (q (w 0xca2030c06113c9 0xc6a081c46508d2 0x11d4194415d8442 0xeae0818442847b) (w 0xf2c33ec57d13c1 0x1c3c3d383b10ca2 0x1e5c3cc86970d1a 0xbec41943b18cda)) (q (w 0x1a5c486826304da 0x15f42b886510f4a 0x18f42a1884f0b8a 0x2442f982c90762) (w 0x23541c187dd0f86 0xd6c0c181850942 0xd1424c832306ae 0xcac21e802711e6))))) (q (q (q (q (w 0x164034836d0cda 0x212427e880b00c2 0x208427a884709e2 0x214c31188510c56) (w 0x2114313884b0c3a 0x12341d543b189f2 0x5dc24c467f8732 0x1b2c427468d8cfe)) (q (w 0xca440f83d90356 0xee41cb809b011a 0xff42028515001a 0xec433f868d0872) (w 0x189c41088531096 0x211c422862b0c3a 0x13d427c880b1092 0x1a402c84fd09e2))) (q (q (w 0xba030c66d00c2 0x13f440588f102ee 0xca428a849b06c6 0xec603081c50206) (w 0xb2440f80731145 0x52c3ee883312fe 0x21340bb81830292 0x13f42ba87c31016)) (q (w 0x212c291839f07aa 0x145424d882110a6 0x18ac30e86270872 0x7162018851038a) (w 0x20ca1eac57b1099 0x7141d8467f83d2 0x18424a806107fa 0x7164d4897913ca)))) (q (q (q (w 0x19442a085430cf9 0x19b43cb87a50c7a 0x8044c4881e8763 0x2134419857b03be) (w 0x17542ec851904da 0xec434b86c90efe 0x60c2f987dd0592 0x214c42580690a22)) (q (w 0x26b442885231042 0x100c315861d0c4e 0x235426483ab07ca 0x13d44058849108e) (w 0x128403084fd09e2 0x1e720e2c9e5038a 0x21144d583ab898e 0x13d427c880b108e))) (q (q (w 0xec60e2806109fa 0x2792336c4570c7d 0x7141d885150876 0x125421e89e48763) (w 0x1864d481c500c2 0xe7419484c71351 0x7141d8835700c2 0x1464426406192f2)) (q (w 0x265c2b341c59096 0x14cc34882b28763 0x23cc1bf849e8877 0x202c423896101f6) (w 0x18421f84fd09ea 0x1fcc46f88328cfb 0x133424885f30ec2 0x18421f84a111aa)))))) (q (q (q (q (q (w 0x18ac410897909fe 0x212c28c861d10a6 0x211c31188510c4e 0x3ec4798499093e) (w 0x13f427a880b108e 0x18421f867d109a 0x19f64da856a80c3 0x8ca030c06113c9)) (q (w 0x1df4369468d91de 0x144b386f88d1f 0xd401886918642 0x41c08480c50186) (w 0x197415186168063 0x30e1ec8328806b 0x662062c27f05f5 0x1084330410791d6))) (q (q (w 0x9fe26586648213 0x185e27d80d302dd 0x18fa34bc7a90d51 0x17cc351c66f115e) (w 0x1b2e45885088d93 0x1214369c9210f5d 0x19d425386dd8cde 0x189c29146e189da)) (q (w 0xdd434846eb8c46 0x1741c1437586de 0x184a37cc499092a 0xf8a2f2c29b0bca) (w 0xc9c19285150316 0x1d861d085a68e1f 0x176a3bec14b05ed 0x18ea3bfc56d05c2)))) (q (q (q (w 0x159a3c0c5410be2 0x15442e547998afe 0x10d4390850c9147 0x1a5e34b87308e43) (w 0x1cc60938489114a 0x22be1f883e70d21 0x230e23b84710651 0x8f246fc5410b95)) (q (w 0xf4c061423d88de 0xdcc08a84888187 0x1714112876091d7 0x1dec39a48f18b96) (w 0xdcc2b684850ece 0xa6c15182f48ecf 0x259e089816e921b 0x1e1a4c4c9bd0491))) (q (q (w 0x264e39b85d50e92 0x142a4cbc5990ae9 0x2324158499d878e 0xac447a87289193) (w 0x1ece3d9866e91eb 0xedc38ac7150ef6 0x26ae463816e9353 0x5ba47ec8fd0561)) (q (w 0x143247cc0e311f2 0x147429749ad8782 0x19bc3da8728937b 0x277e3d7866e8f6b) (w 0x1eba4f0c4a70d95 0x1e9e33787a70f52 0x1c0c19047af8ca2 0x27963d286528e07))))) (q (q (q (q (w 0x1eda394c7490e51 0x279e33782e90d2a 0x2322373c6f70dcd 0xb924f4c0d70592) (w 0x1ea44ef49ed860e 0x22ee45d879a8f53 0x5ba4f7c3330861 0x1eac33749f181c6)) (q (w 0x27ce2a1852e8f57 0xc824fac36d0af5 0x1ea437646fd8dfa 0x19823d4c2e70ddb) (w 0x132424a49f78c06 0x49c24449f986fa 0x1c06380832093f7 0x153a2c7c2170b1d))) (q (q (w 0x27f629785350396 0xf9e1f883e706e9 0x1cda4ebc9d70641 0x53c24f47378e92) (w 0x27fe07182b08e93 0xe02500c4cf0cc1 0x280e2bb857500be 0x1d42376c6ed05c9)) (q (w 0x13643304751926a 0x22c428549358c0a 0x19bc36984869163 0x281647686608da7) (w 0x2272503c333075d 0x15442e2489d8666 0x282e03881709413 0x24ae038892b02e1)))) (q (q (q (w 0x1e6a01ac4230069 0x13dc452479b8cee 0xf4633d83d0914b 0x1c82387c4db0e1d) (w 0x13b44f0472189de 0x24ae27e892a93c3 0x12483c061120d 0x1a2400246878d0e)) (q (w 0x1a0634080048d13 0x12341c6830009 0x1acc0cc40058d0a 0x1ace35a81988d0b) (w 0x66235ac6b70331 0x1aec0cc46b78d72 0x1ae637d83208333 0xe52190c6ff0641))) (q (q (w 0x1edc33743958e1a 0xe563bd83948cdf 0x1a9234fc6f70d3d 0x1e843a646a58dee) (w 0x1a6e3d0869a8d77 0x1a02360c7a10d81 0x1e8c35946818f46 0x1ae63d186b88d67)) (q (w 0x1a0a37bc7950f19 0x1e5435a46838f2a 0x1bee3ca86fc8d6b 0x1237ec7750eb5) (w 0x1dd435b40058eea 0xc863ba83208d6f 0x1cf234ec73f0d39 0x1cfc34346ff8e7e)))))))) (q (q (q (q (q (q (q (w 0x1c0639f87008d0f 0x1b6a363c6f50d8d 0x1bd434446db8dea 0x179620e85e48d13) (w 0x1cc237ac4fb13e1 0x19d44f0470d89ee 0x1cf6497852e8e63 0x122c21b816b076d)) (q (w 0x1ecc490872511c2 0x281a39fc9df0f62 0x2484388474d86e6 0x66c2ae85ca8eb7) (w 0x27b23bac5a7044a 0xdcc245477b823a 0x1e5649089de8f1b 0x172236ec3730db9))) (q (q (w 0xdcc38647a18742 0x15242a581068e1b 0xbec4b282f68f47 0x24be00580bf0f6f) (w 0x1b624b2c7ab0b71 0x24141db46d98d0e 0x27b608a86f493c3 0x5c24f8c59d012d)) (q (w 0x28361db8a079252 0x169a507c9230915 0x28462e285cb044a 0x284e33282270b49) (w 0x1a2250ac13505ed 0x285e0b980e101b6 0xeca3d5c7ab0b65 0x15c10547158e2a)))) (q (q (q (w 0x286e344871e9433 0x552503ca070765 0xf2c50341558012 0x45430b4a0780e2) (w 0x287e4e28566943b 0x12624b2c57f12c9 0x254c3894a2187ca 0xdd2512c5d51447)) (q (w 0x1d6c2424a2787ea 0x287e50f87109453 0x1214515c7370ea9 0x28b61b983330a5e) (w 0x19543bd85d1090d 0x28be2be85748ef7 0x16a2518c41d0cc9 0x35c2194a33843e))) (q (q (w 0x28de012800c946b 0x1d7a51cc7010eb9 0x25bc2ea4a3b8d12 0x28fe3808770947b) (w 0x1c9a2c6c2190b1a 0x14642188567136a 0x29061f783730666 0x126a521c3e30a29)) (q (w 0x231c5054a458296 0x29262bf85b2948f 0x1824509ca130cc1 0x293630486609497) (w 0x293e1f2836d0929 0x1dee259811d0ef5 0x199a528c3330a5d 0x254c3994a538546))))) (q (q (q (q (w 0x264e4c9848494ab 0x15d252bc5410b89 0xcd43484a598732 0x159c10a859094b7) (w 0x297e4eb83f894bb 0x1532530c07b0d21 0x13941944a63839e 0x139633384e389c6)) (q (w 0x4223b9c68b0ee5 0x29963a98109883e 0xd6e1ad83570b89 0xd862e483610b8d) (w 0xcd421a8011076d 0x29a628f857494cf 0x18ec32082910bfd 0x164c2ce86f894d7))) (q (q (w 0xe3c1c583ae94db 0x10d405483fa94df 0xe6c1c14a718862 0x18ec531863e94e7) (w 0x29d61e388b294c7 0x29de37d873b0985 0x29e62ca837d0ae9 0xed41d7804906f5)) (q (w 0x16ec1c9858e94f7 0x159a2c7c5430b66 0x82a53ec3930716 0x14ba53fc2fb0626) (w 0x50417b4a8194ae 0x2a161dc85c49507 0x147c53483991405 0x2a1e14b828294d3)))) (q (q (q (w 0x2a2e17d8a8985f2 0x2a361af836511ad 0x2a3e37382630561 0xbe2548c3650b89) (w 0x2a561028a93827a 0x2a5e24d80bf0811 0xc9c264837d13f2 0x24be060892e93f3)) (q (w 0x16242d94a998812 0xc8c2a98a109537 0x2a7e1b6849a953b 0x126a550c59d0ea5) (w 0x2c05f8aa38706 0x148a552c6f90812 0x164c46b8a030aa6 0x13542688328954f))) (q (q (w 0x15ec1d08a3289a3 0x1b0c0f844d58aea 0x1c1c35741f18d6a 0x167433046b594f6) (w 0xf941b683b08d87 0x10da1d8c4990936 0xca2383c3f301b6 0x119c1944a338aae)) (q (w 0x11cc1944aa988da 0xe7444f447388f6 0x16542e2489f883e 0x2a5e54b84949557) (w 0x199a4cbc37d132d 0x1992556c59b0626 0xa0a557c60b061e 0x2ac617a82f9017a)))))) (q (q (q (q (q (w 0x1d403d86890e15 0xccc38383b514f6 0x2ace30e8a9694f7 0x2ad63d889530ba9) (w 0x235a55bc2a30c29 0xfac5134ab98186 0x27be1f789ee944f 0x27ba555c0c31555)) (q (w 0x89c3324abb8f6a 0x5be068816e957b 0x2afe1d0839b0929 0x2922560c39d0651) (w 0x167c3314a49878e 0xca42ce89f69587 0x1dea562c3ff1212 0x87c103477b860e))) (q (q (w 0x176c1468600958f 0x18241944ac98baa 0x28d62288a349597 0xca2525ca4b0651) (w 0x192a526c909149a 0x134424d4acd8be2 0x2b3e2f2866889a3 0x1422568c5f30ca9)) (q (w 0x69c29847458e8a 0x38c0b941a78a96 0x2b561cd85c495a7 0x164c54681090651) (w 0x2b6607188a495af 0x28423bac39b0ee9 0x1dd404b4ad595aa 0x2b6e14082fa8eeb)))) (q (q (q (w 0x9ca56ec2ed0931 0x1c043c846d78dae 0x2b7e227850c8f23 0x1e1a570c4010931) (w 0x17c42ec4ae38e52 0x2a861938aa095cb 0x10ca573c3270b49 0xfbc2184ae987de)) (q (w 0x2bb62a185ba95d7 0x10da577c8d105ed 0x2a5a491c4851246 0x2bc611e846b0992) (w 0xa3413986db0e05 0xa36322866084e7 0x19161b98a290e99 0x1c8a36dc7170ed1))) (q (q (w 0x9b448d4a29947a 0xca420c86f89237 0x2bce0608408947b 0x167433086490b89) (w 0x2bde0ef856895eb 0xbe257cc11d090d 0x8ac0484afb83fe 0x2bfe10082fa95fb)) (q (w 0x142a580c3730911 0x81417d4b038792 0x2c1e22f86ca960b 0x2c2608f81230d11) (w 0x2c2e09081250d0d 0x136e26f84db0651 0x127a26fc3910b21 0xa5c17d4b0d8296))))) (q (q (q (q (w 0x13643334b0f85f2 0x2c4e0a082f89623 0x91a58ac5390481 0x9641224b17810e) (w 0x2c6e10082f89633 0x80448c85c10489 0x2c7e1298244963b 0x1e72590c2970cc9)) (q (w 0x2fc24a479d883e 0x8341204b238936 0x24ce0698932964b 0x2aae2378aab0479) (w 0x15b2593c259048d 0x17bc3164b2986e6 0x27844f74b2b8a42 0x283c4f749e18666))) (q (q (w 0xe6c1c04a0f87de 0x29aa596c57b0aee 0x9644a647918f22 0x14f629e81c294d7) (w 0x2cbe11082250ccd 0x902598c1d50385 0x2f417a4b33836e 0x8842e440bd85f2)) (q (w 0x45427b8170966b 0x2ce60d18248966f 0x1262540c8b71501 0x25d42ea4b3b9212) (w 0x2cfe14d8282967b 0x2d060cd82531291 0x8d25a1c9010465 0xe5c1f0468f8d1e)))) (q (q (q (w 0x2d1e14b831c968b 0x2e40064b498442 0x126c20d8ac09697 0x161c3294ac1893e) (w 0x2d3e0ff8a8a969b 0x15d25a8c3a10b51 0x1752563c57b158e 0x9b42ec4b538a32)) (q (w 0x2d5e2a0853096ab 0x8c25acc96f0bb1 0x9b41574b5b9202 0x2ade32e8ab696bb) (w 0x127a5afc2270b51 0x2ec0bc4b618812 0x135c24d4b63828a 0x29fc17b4b65826e))) (q (q (w 0x102420d849a94ff 0x2c07f4b678e92 0x106c2044b69800e 0x133c5188b3a96d7) (w 0xee446f4a31864a 0x168e2d1866691bf 0x17125b6c5f310e1 0xe6c2bd4b6f8aae)) (q (w 0xf2c4954b718aee 0x2dd619983b496e7 0x8da5bbc341005d 0x1fc4a546cf8d9e) (w 0x23fe0d588fe96f3 0x1f225bdc731108d 0x38c2194b7d8796 0x2e0625e850896ff))))))) (q (q (q (q (q (q (w 0x13a25c1c5970aed 0xeca0b2c51502ca 0xccc1db44e9878e 0x2d7c17c4b859102) (w 0x19ba5afcb710aee 0x1fc40549cd939a 0x7bc34386c4970f 0x2e2e02a808e9713)) (q (w 0x9141208055146d 0x2e360a382f8946f 0x2e3e17c80bd146d 0x102a5c8c3331025) (w 0x184a205c48f0836 0x123e33386630846 0x6823dec3cb0f79 0x2340064b9383ea))) (q (q (w 0x3ac0a18178972b 0x2e660458b94972f 0x21123a2c7450c7d 0x30424f4b9b889e) (w 0x2e7e0c18848973b 0x2e8642583331089 0xbd25d1c6210c46 0x74c1204ba5853a)) (q (w 0xc4c5584ba783ae 0x2eae06089589753 0x19824eac9d50c25 0x7e44bf4abd957a) (w 0x2440bc4bad8492 0x2ebe2cf8b408123 0x2ec60fc859b0aed 0xbe25d9c08d02f1)))) (q (q (q (w 0x2e924ddc1f51376 0x27543084295852a 0x129c25488048c23 0x2e9619383e093ab) (w 0x2ed6401845f0fa9 0x2ede437845f0fc1 0x171a5dcc0c30b95 0xdcc1d74bbb8b26)) (q (w 0x2efe07d8bb2977b 0xbe25e0c3c90a19 0x9c0bc4bc38296 0x2f1e14182f6978b) (w 0x2f1a5e2c0fb1789 0x12f44384bc792c6 0xbea4eac9d50fee 0x180c3314bc98506))) (q (q (w 0x2f3628c88289797 0xbd22d2c3a10b49 0x8045964bcf861e 0x2f4e5d1885097a3) (w 0x213a595c6211655 0x27544a74bd58796 0x27562bf8814929f 0x169633185a50cc9)) (q (w 0x2f5e120820112ad 0x91a58bc1b5162d 0x6825ecc0230052 0x2f7612b8bdb84a6) (w 0xe74476890909cd 0x2e0a273c42309c6 0x4fc24d4bdf83f2 0xc945d24be186fe))))) (q (q (q (q (w 0x91c02b820c974b 0x75c0e9819b174e 0x16d62a185b483a7 0x2f8e2188905075d) (w 0x2a72589c3151625 0x267a54ec3250186 0x199a529c59314a6 0x171a273c66309ce)) (q (w 0xdcc38a4be58aa2 0x1740a8471589ea 0x182c187866282a3 0x2fa6061851497cf) (w 0x19825f5c5930cc5 0xdcc4074bed8c16 0x2fc61ed832897df 0x14ba5f9c1410931))) (q (q (w 0x2cf429747518ea2 0x19cc2bf87aa967b 0x2fd60f485688f57 0x8d25fbc4a7101d) (w 0x12843334bf98da2 0x239e473884897f7 0x22e628c88b90f65 0x1f625fec3ef1245)) (q (w 0x2be25ffc82f08ae 0x6ec0174c0187de 0x1f8a601c08d01f2 0x21ea602c44f08ae) (w 0x301660287e908a2 0x301e42c845f0fbd 0x14ca604c45710a5 0x25d42ed4c0b8666)))) (q (q (q (w 0xc9c1f149758a5e 0x303e28a8c0d864a 0x218a5eac5c917a9 0x902602cc05180e) (w 0xee428a4c0780ae 0x18ac5cd88529823 0x113c4064b9b8c3e 0x301e60382469827)) (q (w 0xfbc5748ae30bb5 0x76c0ea824695c7 0x305e07b8178982b 0x15e260cc55912ad) (w 0x1fc0b94c1b83be 0x307e3078328983b 0x102a55bc423156d 0xb429e40bf817e))) (q (q (w 0x102e3028a00805b 0x2b4229ec4f713f5 0x19cc4ee49fb8ce2 0x280627d8b7e93bb) (w 0x23aa568c4f315d1 0x13d43a648eb89ea 0x282e27e8a0a8e9b 0x27ba466c4f71199)) (q (w 0x13ec38349ef89ea 0x2b4e27d8ad28e0f 0x29224cec67b1339 0x13d455d4a498cf6) (w 0x2ba60cd8c189577 0x1b2245dc6771175 0x13d43b346c98ce2 0x299e27c8a668ecf)))))) (q (q (q (q (q (w 0x283a503c4fd140d 0x13cc4914a0f89ea 0x24ce27d89329247 0x285a5bfc4f917c5) (w 0x11bc5784a1789f6 0x28b627c8a2c95e3 0x29ea39fc4fd0e7d 0x13bc51a4a7b89fa)) (q (w 0x2bae2798aea946b 0x2672274c4f109d1 0x2c5a7499d89e2 0x1b7627a86dc969f) (w 0x2782553c323154d 0x13e432249e189f2 0x2f8e2798bfc8c8b 0x163a520c4f91481))) (q (q (w 0x1cc1da458f8cee 0x2ff627783330792 0x126260cc2591771 0x14642984c218942) (w 0x55600381549847 0x1eea612c3c90fa5 0xc8c2d34c278792 0xaee15d81788b4f)) (q (w 0x91a614c3c90f85 0x221a615c0690346 0x18a40e04c2d8666 0x23c12341c1833a) (w 0x169c2ae4c2f980e 0x169e0c287c28abb 0x24c44f74c318796 0x16e02d8a369263)))) (q (q (q (w 0xb3e35986e9059d 0x2162374c4a90f8d 0x106c5214c338c56 0x81a521c325064e) (w 0x81e2bb857500be 0x30d607a80f90019 0x212261bc3cb0f85 0xc1c4fd4c319862)) (q (w 0x15dc5b885a89873 0x220c2a188969877 0x128460088d4912f 0x30f64f788509803) (w 0x90261fc5151091 0xe5c3ba4c4183f2 0x19e1d180668eeb 0x41a05bc0b705ed))) (q (q (w 0x167c33343a3859a 0x31161f785d49887 0x311e2cf86111585 0x682624c2010aed) (w 0x17cc4484c4b84ee 0x15043254891912a 0x14541cb8382989b 0x31462f9882e989f)) (q (w 0x2f417c805d02a5 0x2ffe5ff882298a7 0xbda62ac5430c79 0x20aa5cec14d173a) (w 0x315e2be857f1232 0x1a2262cc201171d 0x126a087c111021e 0xdfc3a441118282))))) (q (q (q (q (w 0xbe41888c4a98b7 0x21c1244c5d85f6 0x318622b8ad098bf 0x16942478ae70c25) (w 0x314e2488c5295cf 0x123a631c96f0bad 0x15da632cae7044a 0x16ea633cc3b044a)) (q (w 0xfbc51647bd8f7a 0x15762ae895698d3 0x3082635c36d093d 0x1e9c4fd4c2187ca) (w 0x150c29847a78ce2 0x14243a189fa98db 0x203c3da8ad08e87 0x31be0a68a368f6b))) (q (q (w 0x143e55b850f0c95 0xbda55bc26d0561 0x231c4664c71861e 0x7d405e48c780e2) (w 0x31a628c8c6898e7 0x6ac2eb89810461 0x219a4c0c26d0a32 0x271c1574c7586e6)) (q (w 0x9b428c81ab17ea 0xe342098a38938f 0x175c1a781cd0a9e 0x14c429a856d0bb6) (w 0x14640f489c70462 0x1b8c4da88b711de 0x9b415786df12de 0x3443ef46df8356)))) (q (q (q (w 0x6ac21d47df81c6 0x271e33c88b08877 0x20e43ed8679160d 0x19e4459497992f2) (w 0x9410682449473 0x13d45de4b07800e 0x31de27a878c977b 0x1f6c40480d31069)) (q (w 0x1f640698822906b 0x1b441d947df8fbe 0x2d6c33748238466 0x283627e8a0c96b7) (w 0x31e6199807f076d 0xad263dc0e30565 0x182c496426b84d6 0x1fc4654c7d91ce))) (q (q (w 0x2d561f78b549197 0xecc199837310fd 0x226c4274c7f876a 0x320e0448b189903) (w 0x259633983cb12c9 0x1c02642c1b5048d 0xf3454d4701896a 0x321e1138b8e9537)) (q (w 0x322625c84b50e05 0x26b2645c37f0af5 0x12e438049ad88ba 0x323613c82f68e03) (w 0x1a2e16382c30d15 0x297a647c1390019 0x80c1224a5f815a 0x324e4da85689923))))))))) (q (q (q (q (q (q (q (q (w 0x32562ca837d0af1 0x25ea64bc10d02f1 0x77c1214c9981be 0x326e2aa8bba8487) (w 0x242264ec69711d5 0x945984c9f86c2 0x328e2548af89943 0x2ee2300c4130c01)) (q (w 0x9b43764ca58aae 0x32a61818684994f 0x22c262ac67718a9 0xd3c2a74cab8952) (w 0xaba2a7c5310a6a 0x3262656c2c7034a 0x14742984c9981b2 0x32be22e85068a3b))) (q (q (w 0x146a4e6c1e91399 0x176a28dc6850d76 0x1722300c5d70c02 0x13843334cb18b26) (w 0x32d63ef880c9967 0x15e265bc2590b91 0x28ca65cc21b044a 0x16862e485cb0b42)) (q (w 0x1684519c3d717e1 0xa7c14e86628b43 0x32ee28c85da97e3 0x19aa592cc071649) (w 0xeca335c4a105fa 0xf6c4e74cbd80e6 0x1dce3b98590997f 0x1392660c4a11339)))) (q (q (q (w 0x27142b644e5997e 0x153a661c51913be 0x156c194454f8ebe 0x331e0398232998b) (w 0x20925bdcb7b10a9 0x1b6413a4cc98e62 0x2264253886e84eb 0x332e0388ad28db3)) (q (w 0x2a4a666c1f512ad 0x4f462e4a9383fe 0xbec10e831c999f 0x26744494cd185ee) (w 0x1a0c350812e99a7 0x3356123881e825f 0x1a40d1822d845a 0x2ac13a4cd78496))) (q (q (w 0x38c47e86f484eb 0x336619986f091fb 0x1ec0974cdb8ec6 0x80462f412f80ea) (w 0x11341e0872098bf 0x2e1c4a54cdd865a 0x1f4266fc80b103e 0x2c0c2848ce1889e)) (q (w 0x200c6138ade9607 0x22646128ade99c7 0x2b7e5818ce3097a 0x1f3e1e483c70f9d) (w 0x21da581c3c90f95 0x278c3ee4ce38ce6 0x3326664883093c7 0x10a43ef80d70fad))))) (q (q (q (q (w 0x339e1e487c699cb 0x91a60ec0d31839 0x1762674c2550366 0x310a4d8c4a11362) (w 0x15c45394ceb8626 0xdfc2bc4a7380be 0x33be1e3884e99db 0x8d4678c0730f85)) (q (w 0x1f4c25387c699e7 0x2fde5fb881c99eb 0x1ffe3ff811510d9 0x2cda67bc97b0ed9) (w 0x12dc3814c9d993a 0x49c4d544bb8976 0x6ac5fc8b7499f3 0x270c4aa8b5497f3))) (q (q (w 0x310e18c8c4292ab 0x209267dc3611689 0x1a4267ec85701c6 0xe442c64cff8242) (w 0x12222c6c6510caa 0x277c45889210712 0x240a94651894a 0x312c6384153800e)) (q (w 0xa6c0d046558342 0x147635d851c9a03 0x4b634186a10259 0x32ba350c33313e5) (w 0x289c2434caf8782 0x6ac6054d038912 0x341618681a09817 0x341e22683c11165)))) (q (q (q (w 0x255a605c5411815 0x1fca684c5c7044e 0x128424e48db91b6 0x12761f2849c9a17) (w 0x1fca686c3e90d21 0xde42454d0f8952 0x86c0d04379824a 0x308a689c1db1a23)) (q (w 0x27bc43f4d158356 0xdcc08a8a069a2f 0x19ec33a8894940f 0x346e1bf800c9a33) (w 0x68268ec51917e9 0x117c3dc4d1f862e 0x142428583c90fa2 0xf243748c269a43))) (q (q (w 0x1fac22f88988dd3 0x14242538c249a47 0x129c6914d258a1a 0x11444324d279a42) (w 0x349c6924d298fd6 0x349e22887e49a4b 0x1e42695c13505f1 0x164c1034d2d882e)) (q (w 0xbdc5188af2840f 0x2bce0a084d717e6 0x349467a8bb71781 0x108c30a4bb79a42) (w 0x1856102857a8847 0x150c4afc8ab12bd 0x33d614d82849783 0x205a692c55512ad)))))) (q (q (q (q (q (w 0xf3c6964d2f878e 0x1b2c45d8797079a 0x34b62a188ab1472 0x2a5a698c5190761) (w 0x1356193837d09aa 0x309a699c61f091d 0x1fd2613cc25097a 0x210269ac7d508a2)) (q (w 0x8a4033484192f2 0x8a61158c8080cf 0x2dd24bcc2a719c9 0x13b46514b7589f2) (w 0xde627b837889db 0x31e205bc0b9016d 0x13f446540b989f2 0x232e3398a9a89ef))) (q (q (w 0x16d24d6c4f11359 0x19e465745b58cee 0x311e0cf8c469537 0x3292521c4191485) (w 0x13e460e4c79864a 0x13ee27d88f889f3 0x2de247cc4f318fd 0xc545794b7989fa)) (q (w 0x307662982f895e7 0x26a2600c0611801 0x13f452349a989ea 0x13be2778ade89fb) (w 0x2a6a4d6c6791359 0x13d458044f189e2 0x13ce2798ae2948f 0x13522d0c25b0b41)))) (q (q (q (w 0x13d468144d594f2 0x13d627a88c69537 0x2dd2463c3c90765 0x1645b34adf8792) (w 0x106c1938aa295c7 0x2b8c20dc9590812 0x217c448866c9547 0x21b23f3c7e71126)) (q (w 0x87c0d0485f8b6a 0x19945508c1e95c7 0x15fc43a4b019212 0x17362a085cc98a7) (w 0x9fc4d78c0f0c25 0x34c4b34c0f8996 0x32061c0857898ff 0xaf2651c11d1009))) (q (q (w 0x1e9a0e0c2970382 0x21ec43c887d129e 0x2b44199886890f3 0x15fc2da4ca5886a) (w 0x33961e58b74995f 0x32681c2271875 0x1436b4d3784fa 0x15762ae89488daf)) (q (w 0x1fac61680711265 0x34e6432881d0fa6 0x1f943fd8c7f1025 0x219263fc85b1076) (w 0x223a69dc87d089e 0x2ed43fc4d3d8a32 0xc1c08982e48ff3 0x30e62598c38976b))))) (q (q (q (q (w 0x217e434885f10dd 0x21ba350c5190d41 0x68c4bf4d3f8952 0x301e0d98c069a83) (w 0x2dd2041c0831921 0x18ac4224c91878e 0xc4c32a4d43889e 0x2240ca4d4585f2)) (q (w 0x35140fd86549a8f 0x19565cd8a7483f7 0x1ed640c87b51019 0x213a6a2cd3705ed) (w 0x80c64546558caa 0x80413e82fa9917 0x343e68788469a93 0x1a6c0744d4b8d96))) (q (q (w 0x2cdc4d586af0022 0x215c3fa880d0ca2 0x1262074c8c50d26 0x1e34423465189ae) (w 0x341c381469b909a 0x341e00880db0d12 0x22c07e4d4d80ea 0x20042278aba9a9f)) (q (w 0x354625487fb0fea 0x38406d83310d21 0x702198cad115d6 0xfbc65d41c192c6) (w 0x35266a4800c9977 0x212c42888b91099 0x1ca461e884a9aa7 0x18ac4628845089e)))) (q (q (q (w 0xce41a588ae987b 0x2b4444184350866 0x20fc68388cc8673 0x231439486930662) (w 0x355636584a50946 0xca261ec6251879 0x1e0446b49f193e2 0x229c25083b9133e)) (q (w 0x1e063d886cb1472 0x9ca51cc257180d 0x2bac2ed8ab50696 0x254c462872907de) (w 0x33e43da42738f62 0x265410e8c468f6b 0x14641394c07840e 0x3441f883d0146))) (q (q (w 0x2a841c042739076 0xe0241ec5930aea 0x15d441e883f8732 0x95c0d98240907b) (w 0x35662cb8b409aaf 0x81a61ecc3d108d 0x35126adc995043a 0x34c44264afb95f6)) (q (w 0x1e042508953138a 0x214436587b113be 0x197c64f47819096 0x2114202800c993f) (w 0x14a4426843106fe 0x126c1f28ab50a32 0x1b2c31d84a10932 0x1ca445587970be6))))))) (q (q (q (q (q (q (w 0x214442a8b9b118a 0x2c82294cc3d1096 0x1e0461e4b218536 0x14a66a186550a52) (w 0xd761ac835d0215 0x2dea294c6250a51 0x53c00647819a86 0x12f43f94c3d829a)) (q (w 0x35763658d3190aa 0x4ec6ae413f827e 0x1e046a1813f001a 0x534006413f8a52) (w 0x1fec19887ec8f03 0x128c25488010fea 0x5c425b8d068663 0x203c3fb88571356))) (q (q (w 0x231439486930662 0x18ac36588b3071e 0x4340218147027a 0x352a198c529001a) (w 0xcc629483310272 0x26ac39b80a9090d 0x203446280e90952 0x3a631588570fea)) (q (w 0xa9c0068147027a 0x117c2278529021a 0x4f6198845d08b2 0x4f40a1813901d1) (w 0x113c294810d054e 0xcc422e845908be 0x211a074c529187a 0x4f6365862b1aa2)))) (q (q (q (w 0x14a409e81330019 0xfbc3c68d168267 0x220c6aa8818827b 0x21144238339027a) (w 0x14a40ab8043021a 0xe3c46287370e52 0x3a409986cb1166 0x352a099cd430c56)) (q (w 0x14a40998d430262 0x20646a688cc82af 0x128c13987b5027a 0x231439b87290d26) (w 0x211c36588b3071e 0x350c005810d054e 0x2114294813302ae 0x20f2099c62b01d2))) (q (q (w 0x14a409985931316 0x4ce32a813f0a46 0x1be41f28ba10861 0x231425087291542) (w 0x4fc09986550d96 0x3474428413d908a 0x55e426884b1066 0x4f2139c29d0635)) (q (w 0xc6a09ecd430c56 0x3452986670276 0x262c2ba8b410922 0x4cc09e8593180e) (w 0x1954291813f01d2 0x2052074c6250a52 0x14645944133948e 0x2144423884d027b))))) (q (q (q (q (w 0xcc60748852827f 0xaf219cc3f31a19 0x7fc17d4529853a 0x1ed647685148f1b) (w 0x1fb6005814f16cd 0x2b8201ec03d06d5 0xe6c54b47f7828a 0x80412f4801864e)) (q (w 0x220e3b085c8907b 0x26ca570c2b905f5 0x80440f4b41880a 0x313261ec57716cf) (w 0x25e465a4c4d857e 0x22b64568ab692f3 0x1be2028c05100c9 0x5e265ac32707fe))) (q (q (w 0x179c24f4d0796d2 0x76c10d883c9a1b 0x20f62e485770b8a 0xbea68bc1a316b9) (w 0xafc3254a87950e 0x2886510897c9a3b 0x22aa6a5c5931405 0x278c41048ab80c2)) (q (w 0x19dc33888949a9b 0x328e65188709aa3 0x355633886731125 0x357640786dd1029) (w 0x357e0308127090d 0x1f0a452c8a50d2e 0x1843ca4d6184b2 0x309465e87d28f2b)))) (q (q (q (w 0x6ac3674cbd80c2 0xe743d046cf80c2 0x213a3d0c3991972 0x275440b4d638ce6) (w 0x35466a8889893ab 0x21da458c0611161 0xf1c4364c5398a6 0x359e1b987989acb)) (q (w 0x2082493c927109d 0x35a60308d4d1192 0x213a6b5c59306c1 0x11a44764d6d8cf6) (w 0x1b2e03086ca9adf 0x3542492c92510a9 0x6ac3df4d519aaa 0x1b3c4104d558f96))) (q (q (w 0x2e4e13d8b929ae3 0x2bba692c19b1a49 0x2e4c17b4aef9526 0x116452f4b9385f2) (w 0x35ce12b8c8494bf 0x2a4e5498c8f15dd 0x2efa577cc5310f9 0x358c42a4c53826a)) (q (w 0x3464671887c991f 0x271e03089c699c7 0x21323d8c0610f61 0x1a3a64ec7f3193a) (w 0x1f0c11483cb00e6 0x22ac3a0468f909e 0x1b4e03086d29a33 0x25a5f7cbef1029)))))) (q (q (q (q (q (w 0x5e26b1c59309ce 0x15642e24d479a8e 0x1d1603087449aeb 0x10c20b9c06102e5) (w 0x184286443180c2 0x142603085088a1b 0x5b20b8c06102e1 0x1841e8416d80c2)) (q (w 0x1226030848887a3 0x1212243c061090d 0x184285448580c2 0x141e03085068a17) (w 0x10da21ac0610869 0x184219443780c2 0x122e030848a8867 0xed21d9c0610765))) (q (q (w 0x1841d743b580c2 0xede03083b6875f 0x1b224a5c0611295 0x1844b346c980c2) (w 0x232603088c892cf 0x1a8a4f4c06113d1 0x18433746a380c2 0x277e03089de8cdf)) (q (w 0x1eca462c0611189 0x1844c947b380c2 0x279e03089e69327 0x26aa538c06114e1) (w 0x1843bd49ab80c2 0x29be0308a6e8ef7 0x2e1235ac0610d69 0x1844594b8580c2)))) (q (q (q (w 0x2be60308af89167 0x22e23d5c0610f55 0x18455a48b980c2 0x22ee03088ba956b) (w 0x208a0b7c06102dd 0x1843d7482380c2 0x1e9e03087a68f5f 0x2592376c0610dd9)) (q (w 0x1844e6496580c2 0x32ae0308caa939b 0x2d6a661c0611985 0x18447f4b5b80c2) (w 0x2fe60308bf891ff 0x1ea266fc06119bd 0x18469047a980c2 0x329e0308ca69a43))) (q (q (w 0x2f02696c0611a59 0x18443c4bc180c2 0x32960308ca490f3 0x31fa463c061118d) (w 0x1845c04c7f80c2 0x2ede0308bb69703 0x1d0a4afc06112bd 0x184074474380c2)) (q (w 0x354e0308d5281d3 0x195234dc0610d35 0x18453a465580c2 0x33e60308cf894eb) (w 0x22ba030c0610661 0xedc1df806d00de 0x1b619983730e9a 0x207a037c9bf02f1))))) (q (q (q (q (w 0x1a40398331848a 0x35e639484349aef 0x201e3ef8979100d 0x30b4443873d0861) (w 0x88c0b080508e7b 0x1462e483a5013a 0x1fca0b0c8f50865 0x23841db48f582fe)) (q (w 0x6ac481843492f3 0x1d441db490381ae 0x68c66a47518666 0x35f630c88509af7) (w 0x10da47bc8f7086d 0xd1c01e4d7f8666 0x9c00e836a807b 0x91401281c2868f))) (q (q (w 0x30be0e18c2e9b03 0x360e1e985bd1405 0x9126c2caab0c95 0x2172650c2411942) (w 0x5ca47cc37311f2 0x12942854d8780e2 0x24a41da4d898776 0x363608981709b17)) (q (w 0x1a4262ec14118b9 0x2cd26c7c411015a 0x34642834b358b3e 0x19ba283c679089e) (w 0x364e0b68d918d62 0x2c1258fc08b163d 0x2c02d4b05828e 0x3656100898880b7)))) (q (q (q (w 0x15e26cbc1e913cd 0xae45824c1d983a 0xae64d38bd1122e 0x169a6ccc1830fb9) (w 0x30441d745a7877e 0x98458e85149823 0x24644c48245044a 0x211c1b9884d0402)) (q (w 0x213a112c36d148a 0x211a122c84b19ca 0x30243ee498995a2 0x53405d89589b37) (w 0x367e03887c29b3b 0x122a6d0c6291095 0x10da52ac5db14aa 0x23ec3364da39742))) (q (q (w 0x36962f9885491f7 0x23ee63085f311f5 0x318642484b311e9 0x1c8c49083730909) (w 0x31862538c609b4f 0xf24285891f118d 0x2dd448289ee9b53 0x36b6310884a9b57)) (q (w 0x21126d7c5f30cd9 0x165c5af4db18c46 0xfbc3694db38aee 0x36de47b816c9b6b) (w 0x36e61ed83d71499 0x236a0b7c69702dd 0xeba34bc127022a 0x358440f48db8772)))))))) (q (q (q (q (q (q (q (w 0x36ee14e86649ac3 0x28b26dec5191119 0x186c69c4a2d8a32 0x5fc23c846b088a) (w 0x34e647389250316 0x1cf428c8575111d 0xfbc44385230a82 0xe844238a090b8a)) (q (w 0x11146be85cf0f3a 0xf4c235884508ea 0x239c6478925047a 0x68c49888468f3b) (w 0x14c2048249092e 0x97c0c7800b0116 0x1564111809d00ca 0x1442e483a50a82))) (q (q (w 0x11146be85cf0b8a 0x11ac422846f08f2 0x323c492823d07a6 0x2bc4423405191ce) (w 0x15f42ca888f1482 0x173c4438c2d00a2 0x11ac42284451afa 0x249411e879d1a72)) (q (w 0x249430d88e7191e 0x19667b859080a3 0x159c2b68215008e 0x1c5c39489c514ce) (w 0x1d441f987550e9e 0x17142a0873d0a5e 0x16ac6be888f0a32 0x221c1b68387088a)))) (q (q (q (w 0x1441cd8a09185a 0x2114647823d07a6 0x276473892508d6 0x202c42181851079) (w 0x211c50781151946 0x221c291809d13f2 0x1441b6839b1412 0x35f42e78d39100a)) (q (w 0xf4c2358845088a 0x239c6478925047a 0x62c6cf880a80a3 0x121425987f302fe) (w 0x1c8c49083ef13c2 0x1544425844513de 0x27e442380511556 0x8f46478d7d0b9e))) (q (q (w 0x239c492846b108a 0x2741b68574813b 0x2aac2ca85510a46 0x249411e8d7d0b9e) (w 0x208204ec8e7191e 0x2b4406b82238c3e 0x211423c87dd088a 0x239c4928d7d08d6)) (q (w 0x1444268c611b4e 0x11ac42283ef013a 0xe9647389251afa 0x1fcc0c58d870f85) (w 0x1cac3588a1d0e7b 0xe9440580d315a2 0x11ac42284451afa 0x239c49284790fba))))) (q (q (q (q (w 0x207c65b87c2874b 0x2e84499807f00e2 0x11e43ee83d31412 0x249411e846b108a) (w 0x20044738c8f088a 0xeac6be85cf08d6 0x8f423a83a5108e 0x10223cec8e7124a)) (q (w 0x35c48d480596c6 0x340d181bb1042 0x4340a4814512fe 0x29144198307092e) (w 0x125c3238ad4892f 0x1a4678881f100a 0x11ac422846f0b9e 0x1fcc0c284790fba))) (q (q (w 0xeac3ce880b02fe 0xf4c23a83a5108e 0x35f4028809d047a 0x1464738925191e) (w 0xdb41cd8a570ea1 0x212c28c805115e2 0x11ac4228d7d0b9e 0xe94423809d109a)) (q (w 0x323c492823d07a6 0x146492861b11ce 0x6740eb84231b09 0xe960c1880a813b) (w 0x239c06b80e30fba 0x1a544e182228847 0x47457c83070e72 0x35f41f788550fe6)))) (q (q (q (w 0x8da24bc847124a 0x1cac0c2890119e2 0x108c4f684371016 0x186c42583330356) (w 0x24946be884507de 0x1cac35887f311ce 0x187c4108423086e 0x2f442bd881f03be)) (q (w 0x128441f84971066 0x186c42583330a46 0xfbc02885150b9e 0x24946be8845108e) (w 0x125c419475191ce 0x108c5f1836d0c2a 0x88c4928d7d108e 0xccc29184a10ea2))) (q (q (w 0x173c28a861b1096 0x249402888e71afa 0x262c5b04497908a 0x2b946c247518016) (w 0x63c39182d512de 0xccc1f28805086e 0x155c263861b1096 0xeac30f88210846)) (q (w 0x323c6be85cf0a2a 0x21144738051124a 0x1fcc18386588f3b 0xafc6c285f110aa) (w 0x22d447187a5156e 0x127c08682e90dde 0x1d445638c190f3a 0x12842bd81df15c6)))))) (q (q (q (q (q (w 0x15f4263861b0a46 0x155c63c809d16de 0x20cc13688450846 0x125c1d5861f1042) (w 0x239c6be85cf0a2a 0xba64928c8f00a2 0x70c00f802d06d5 0x61427b880a805b)) (q (w 0x212c40f825f0356 0x92c49288e70c36 0x22f42b882e889ef 0x108c01684f70492) (w 0x187c2cb809d1042 0xeac2ab8b6f18f2 0x145430d8845092e 0x1444738d7d0b9e))) (q (q (w 0x20ca174c925191e 0x97c01688a5117a 0x165c04e87df07de 0x31e440588470c3e) (w 0x62c474855716de 0xba426d817f099a 0x145430d84a1108a 0x1444738d7d0b9e)) (q (w 0x2132174c925191e 0xeac42383ef145a 0x211447885410aae 0x145430d884b0942) (w 0x323c02888e71afa 0x27401e44f7924a 0x23a42ab8c79068e 0x136e30d84db0316)))) (q (q (q (w 0x26401e8183011d 0x155c63c8347013a 0x136c24b83ab1322 0x186c29184f705d2) (w 0x323c6be85cf0a2a 0x26602888e7124a 0x88a04ec51111cd 0x1c4c39284370846)) (q (w 0x212c1998b7505d3 0x1a41dc8845124a 0x136e11a881e892f 0x264492861b092d) (w 0x1c643588170892f 0x5dc1d9880b09ef 0x125424c836d021a 0x125c1f283ef108e))) (q (q (w 0x21144928d7d013a 0x125e03480990772 0x361204ec09d0131 0x2adc5aa82bf0be2) (w 0x1cac39186e712de 0x211c6c183ef086e 0x173c30d85230132 0x20842118c8f1afa)) (q (w 0x211447389250c3e 0xebc52784368b2f 0x1b8c37288e10e52 0x6843068d848cb3) (w 0x91c5ef82570b86 0xafc0d181ab103e 0x165c32c8ab7056a 0x26406183b904da))))) (q (q (q (q (w 0x186c291884b092e 0x108c6478d7d0b9e 0x274492861f1042 0x1bd22cbc84511ce) (w 0xdb408683af1252 0x2dd23a8c4950932 0x1c9c40f88e119e2 0xfbc2e084371332)) (q (w 0xf741dc88471406 0x212c24b809907a6 0x35f42e7861b0a46 0x187c4108423191e) (w 0x20cc42288e7124a 0x2c7440f479d8b2e 0x2dd41d78cf106da 0x323c1ee83b9108a))) (q (q (w 0x1d4440547df91ce 0x1c9421b83e5130a 0x20cc3ce87df0e26 0x187c41084230b2e) (w 0x2114492861b1096 0x27424b80990772 0x212c30d8924813b 0x276422809d0666)) (q (w 0x176c24bc26d1041 0x29141f2861f1066 0xdb41d586f91016 0xed41d7884700e2) (w 0x1d3c38b896f177a 0xccc28c852f0eaa 0x35f42a085511096 0xf4c1dc8845124a)))) (q (q (q (w 0x2641ee87c307b2 0x27442688e7191e 0x202c1b68a448b2f 0x23844198d87075e) (w 0x1cac3938ab70d62 0x208421184370cb2 0x107432582bf0c3e 0x35f41d586f907ca)) (q (w 0xee44228051124a 0x1f0c06183d907a6 0x239c647809907ba 0x2ef2028c597013a) (w 0x14442383ef05d2 0xee442289251afa 0x14604e884d0132 0xccc04cc61b1095))) (q (q (w 0x146422892500a2 0x2760388d8b1b0d 0x146492861d00a1 0x2082174cd6d1091) (w 0x212c42688510dbe 0x6822cbc81f0847 0x2f9c33186df8626 0x17bc428479d80a2)) (q (w 0x223e1f283ef0fbf 0x682452c5590f39 0x16da45ac2d705aa 0x238c3bb82b3189a) (w 0x6ac11886cd1152 0x2ac22dbc81f1136 0x108c41986cd852a 0xafc317861f0c32))))))) (q (q (q (q (q (q (w 0x239e6c082409153 0x187c454881f174e 0x2cd40d048e98b56 0x14433389b71237) (w 0x20cc0e98596924b 0x201c0b941d3857e 0xb5432545979016 0x11d417442d598fa)) (q (w 0x5c44054475924e 0x23d647a880a9263 0x2a1a499c11d024e 0x266602886650c52) (w 0x27bc2be8a810e4d 0x282628c83331482 0x140c37d83c50f91 0xb84523848b0822))) (q (q (w 0x1bdc0d082870c02 0x207c3b7825904a6 0x2ca40f281e90b22 0x1cdc4e2896f177a) (w 0x14bc3aa874f0e2e 0x24b431780510c9a 0x14641b982e90b56 0xfd41388a5485c3)) (q (w 0x7b40f280648a07 0xb9c3358a4680cb 0x1da434a87370cd7 0x140c0328b290ed6) (w 0x175237bc3730c9a 0x1d943b38953082e 0x1943578b2907d6 0x1bdc095812912f6)))) (q (q (q (w 0x1934170832f066e 0x146417485ab00a2 0x2b2420b878285c3 0x159c3b2895308fe) (w 0x4ac0f6866a88ff 0x4a609485028257 0xfac245847f0909 0x4a434487930e06)) (q (w 0x14bc00d832f0256 0x1a543b187370a62 0x159c3b587650ed2 0x1504324855905c2) (w 0xe1c2ce85c90b8a 0x146450488451552 0xba422280510c9a 0x35f41b9892d0c5e))) (q (q (w 0x28f2094c92d108e 0x28ea095c90915ea 0x27f403b801307e6 0x1d8c46782310862) (w 0x1dac3b289010e4a 0x24b431781e902ae 0x146416c82e90b56 0x212c199884d10a2)) (q (w 0x8c6535819482af 0x2a9426b847b05d2 0x207c02883250646 0x24b4236884502ae) (w 0x15f422283490496 0x1864095894d16de 0x24b4028884d0252 0x235a094c84b05d2))))) (q (q (q (q (w 0x24b402881290c8e 0x19243ce412985d2 0x1442c988d71aea 0x22920abc2e9125a) (w 0xba449685c50c92 0x211c5208d7c85c3 0x11b6422892d088a 0x72c3ac81e30d65)) (q (w 0x14bc29a89fd0ad2 0x1af223dc8b7136a 0x3244038bc31432 0x207c23d8727086a) (w 0x18bc22282870462 0x211419982e90b56 0x144579861f0692 0x24b430c88510a32))) (q (q (w 0x17c3f64231909a 0x2ac412b847b8416 0x2a9432f82310342 0x167c2be861f0c32) (w 0xba42ce8aa908e6 0x8c6192892d00a2 0x140e301865b1549 0x11b409582311299)) (q (w 0xb842be859d1552 0x4a44198157109a 0xba449680511096 0x24b2094c92d0c36) (w 0x1704146412b8c32 0x24b41748051113e 0x36ac42341578252 0x27dc6dc884b10a2)))) (q (q (q (w 0xba4496805117ca 0x11b404c42318772 0x1441eb8ad7109a 0x119c42282310afa) (w 0x227c0ab892d1466 0x1be409482e9088a 0x28cc1eb841915ae 0x4a444f82e900a2)) (q (w 0x29143d688328463 0x1e2435886951262 0xbf42f885190baa 0x198442683e5021a) (w 0x29e424a8ac109ce 0x21441f0839f168a 0x24b402882e90c32 0xecc36d856c85c3))) (q (q (w 0x213428c837303d2 0xba402888331ab6 0x18ac410446d8456 0x78c3b982650c07) (w 0x25bc2b685670bae 0xdcc1d98711138a 0x71c5dd884d0a32 0x19840d085f10c92)) (q (w 0x199c236830f0626 0xb844238dab108a 0x21445f2884b0a46 0xf8430c8387073e) (w 0x14432681570462 0xba42d5892d088a 0x4a41af889f0772 0x15f4520809882af)))))) (q (q (q (q (q (w 0x21342338845088a 0xf5c56b86f9108e 0x106430c8851113e 0x24b417481291466) (w 0x4a4519810900a2 0x33c4084c2e900a2 0x186c496415782ae 0x95c5f681a0838f)) (q (w 0xba4496805104a6 0x171c32486c28463 0x4241f0839f0462 0x227c1af8157103e) (w 0x14449682e90252 0x4a631088508213 0x55e2f789a71655 0x2082170c5130211))) (q (q (w 0xac21afc7dd01ae 0x1cac37388211a9a 0x212c199835f086a 0x55c13186210c4a) (w 0x11c420c8421088a 0x2114028832715ae 0xe1e084846f08ca 0x266429f80090685)) (q (w 0x77c2aa85cb03a2 0x29042b581a11096 0x19942be859f061e 0x434499883314ca) (w 0x1c8c4da89210916 0x108419284450e4e 0x1494426837305c2 0x21141c3885107de)))) (q (q (q (w 0x2b5c37c884708ca 0x14420f83270832 0xd7a1cfc10908de 0x212c2388ad10c52) (w 0x1194422839f13de 0x211c1c38851088a 0x107c20c8ad70df2 0xe1e193810900a2)) (q (w 0xe7e10c821505cd 0x12121ebc4cb1549 0x15f44908a650942 0x27bc52083ef0e46) (w 0x21141eb884706e6 0x111402881031096 0x2a8220fc84d0212 0xacc410442189ba))) (q (q (w 0xd7c568872b0dce 0x211c31481a31a9a 0xd6442283d70a7e 0x40c461852506ca) (w 0x108456b841f0652 0x21441c3844500a2 0x42411e83d78212 0x119610a8772883f)) (q (w 0x14420f84dd15e9 0xf5e08483d705c2 0x27c20b0c26d02c1 0x35f41c380510a4e) (w 0xd9417083d70b9e 0x212c2aa891a883f 0x199c4db82e1083e 0x107e17085c500a2))))) (q (q (q (q (w 0x36b4233c3331205 0x40c4228821088a 0x202a236c10907ae 0x2532238c07f030a) (w 0x189423645138496 0x167446187dd103e 0x4241eb8051083e 0x11c62388cf088db)) (q (w 0x207c238851308d9 0x107c2ce83870652 0xc2236c10900a2 0x241c1db83bf06ee) (w 0x27045b489148063 0x68c018806912fe 0x238415987dd0fe6 0x1cac393869f0dce))) (q (q (w 0x35341af87c30862 0x212c31283331042 0xc5c1f2818f0c42 0x2c843328157061e) (w 0x253412b81a10c0e 0x21141b2846d1832 0x167408188c30652 0x1114426841f0b3e)) (q (w 0x173c6be8051070e 0x682018c10907ae 0x294c2aa86670442 0x27c42c988d71962) (w 0xe1c1708031151a 0xf5c2e78d7d00a2 0xe1e31083d68063 0x248c3958a8f111d)))) (q (q (q (w 0x20846a6835f086a 0xefe42288470c4a 0xefc20fc65b0b89 0xe1c290884b0666) (w 0x211c426884506e6 0x35bc23b8a8d06ca 0xc425088ed0996 0xb841eb85cf1afa)) (q (w 0xc6084844500a2 0xc4170c619124d 0xe1e30d892686cb 0x2e845bf43d78062) (w 0x249c2358845088a 0x11b61b980310212 0x85400980ab1711 0x114279856d0efe))) (q (q (w 0x14641998a410a6a 0x22dc4708881170a 0x122c4b78727136a 0xfbc21987231242) (w 0x2904425447186e6 0xf5c23684710b5e 0x21441f7822b088a 0x249c235884506ca)) (q (w 0x325a236c0310212 0x2644f08a0f00d2 0x11b406480d31016 0x2114222836510a2) (w 0x249c23c87dd08d6 0xd961b980310212 0x2084236c62510a1 0x33c423389e108e3)))))))))) (q (q (q (q (q (w 0x11ac42284450452 0x42449384790fba 0x212c1b2881f06e6 0x2832233c03107ae) (w 0x1fcc4058b87022a 0xdcc233818b030a 0x212c1998365103e 0x249c235884507ae)) (q (w 0xa321b2c0310212 0x28a421843d78736 0xca426e83d688cf 0x249c084846f08ea) (w 0x2a5a1ebc03100a2 0x137423583d70c32 0x11d4493846f0652 0xc41b288470212))) (q (q (w 0x1664146436580a2 0x11bc194805109ba 0xd944268475124e 0x1f72018c1090062) (w 0x1cac3588a1d031a 0x62c3f98d7d15a2 0xeca084c2e9124e 0x1c94470843307ce)) (q (w 0x1aac3568335065a 0xf2c0388173013a 0x42642781090f86 0x249c08480e30445) (w 0x186449d84368213 0x1aac39283871742 0x6343ee80d3143a 0xba4493818b0fe6)))) (q (q (q (w 0x186c5d042238852 0x213c493811516e6 0xa3611187c30852 0x48439d84c5090d) (w 0xecc1b783750df6 0x10ac19a892111c2 0x5cc04e86a90d5a 0x1f7406984550896)) (q (w 0x193414687f30312 0x4241748d6d00a2 0x1f0c038884f0796 0x426493898d0446) (w 0xebc111c905086d 0x20845d0884501c6 0xdb430f861b0c3a 0x249c24c849b07ca))) (q (q (w 0x235428a83b9108e 0x1443268d6d0212 0x23da146c03105d2 0x38c3a886f507ca) (w 0x18744108ba1108a 0x211c493861f0c36 0x42446a85150772 0xc4028864d1ada)) (q (w 0x426146810d05d2 0xd7c146c26d0569 0x33cc40f8c031042 0x1b9c3b185330b62) (w 0x304438c87131202 0x21140d1884b1742 0x20cc221802f0c36 0x5240ba8493001a))))) (q (q (w 0x213c0bb81450296 0xd5c1b1836d0306 0xe5c1f1861910a2 0x1454084880b030a) (w 0x249c01882e90996 0x88c1d9417780a2 0x187c0348ba106be 0x187442288050c36)) (q (w 0xdb460681830772 0x42440581850c32 0xf9449380310a2a 0xba426581770932) (w 0x17780a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(22,574473699432974587808892387495),(24,1777793),(26,136355885326525),(30,38552277366826182375792424590647623814),(40,2064513),(45,96768768565387),(48,9150620989088540393569),(50,2515296122368783587787465577086982),(51,130302598029450),(54,826976288808747869547623153681),(55,69519950030907411772162190),(65,1058442681200550027),(72,52594139911488624389079174),(75,9150670557827942711496),(76,2039910),(78,360326455177166865),(91,103366643605651),(92,12322888959833321889823),(94,103366643761299),(95,133055739748507),(97,132506252378321),(98,1094477526070542490),(116,74961887142613322904313953),(126,968374535870169230),(129,123709622509772),(131,3099395317540793450536),(132,16107184159),(135,1841989291971141638),(136,990912328102273181),(148,1892466),(149,16309289089),(150,17530531315172179787726854),(151,27202970903268690162237455),(153,104580717184511244448808986),(158,13355960682153648021546),(159,13356532709133030055978),(168,7490215850328657715346),(169,981871590655615111),(170,981886983818403975),(171,74962403921718345767469234),(174,851282596235452572),(176,284752808613771781502900035606),(178,623989789920938291659305222299),(182,1288046537603203086),(183,1562779309347913753),(184,157232243359758),(185,157232243326990),(187,131956093837441),(204,222104838832168),(211,13208413748962376736809),(224,467997858884264306003884032134),(226,128658296430691),(227,15503982721),(233,4908922549542187450466483064209520),(238,76171219020309195453202601),(248,32038452888361113923944458),(253,9334894775043940892811),(259,76473450479738993033724076),(273,1508753709428424726),(274,4564086919727805542399985589534795),(276,131951059410991),(278,6494001589552519897103),(280,8707872130065598111873),(286,136904298930380),(289,792729752825872427),(290,12323506031598225203214),(309,11437247068317056942099),(313,851282596570955932),(314,34456525915544701768908806),(319,1139544861244612796),(326,11437499272096353927190),(330,102816753819818),(348,8670951602178875580575),(349,824250551701291150),(359,2103172047373022330904),(362,75264192569185943292158081),(368,16309420161),(372,16107962497),(384,14020088512500382261301),(400,220457719136328),(408,96768432914478),(412,34759827421229969580310534),(419,8560262142083443318919),(429,132506990485703),(430,7416487435122425118868),(431,100065759387671),(432,132506990485680),(442,3357685765020355543046),(444,12765628834200420605963),(458,128452353245149422426865676),(463,1414190210337841178),(465,299606879753503323454850826265),(466,15100747806),(469,123709890977992),(471,183623811153990),(472,7505387898412236316570225952514146),(473,183623811153934),(474,183623811121166),(475,183623408467982),(479,337600654368627544169257141649653593882694),(488,1585329197751664657),(490,124258371321962),(499,3357699280217485934598),(517,1139544312226996437),(525,73148646149317537614151818),(527,9335156015712461103312),(528,9335169527061703041229),(529,4908922549542039583741427319242799),(536,1540279456911474758),(537,1540279456911474710),(538,1540279456911376406),(539,1540278906820018198),(541,31435871654542306642878486),(544,93469629595694),(562,37480832969660159670706216),(563,35063091961362347096424518),(566,1499250),(568,933942),(569,136903761952921),(573,599233709255209286278952878251),(575,506360767446465011121712687435460838506523),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,1558295504352788506),(583,9335169527061367193780),(587,100063276130355),(590,990912328102002771),(605,1837521980522823709),(608,29017651170518961222123548),(616,986399382491603098),(618,76171255918323485374070989),(621,1360182748199043086),(623,13429788193594314203180),(625,139103053611165),(626,76473450484245341574242449),(627,1139540462124204220),(628,1504264404458881038),(630,12765583798204147130397),(631,871585959133831136442225270871),(632,1585333595798208585),(634,576510784042164241),(635,184170278240270),(636,1288077325338140697),(637,3247018808627060531226),(638,70370824765457),(641,5132066197918887998685253308416204),(643,544988887400505424),(644,1585337444088905816),(645,1585337444088905808),(646,1585337444088873040),(647,75264561540101164989128888),(653,3911169165217732329512),(654,117581244339748101895807014),(660,6973693518111768363158),(670,12765561280205473407007),(679,1010267275345448851108805279782),(686,623996742093032377854448730280),(710,63140926257732844179407098236942032968),(711,61147003124512628533347499552801423432),(715,10552501480548283383822),(720,1121528812594897041),(721,1139531665762648237),(722,9335151511563211866284),(723,123705729097805),(730,13577348635934797389872),(731,2776774928699862799086188591172398974733991958),(742,1085497266528452713),(754,136355885244595),(766,1080963428250878096),(768,921139219441970303187357696050),(769,1761334),(776,9150688575525389566132),(778,1058470170803527819),(779,1288077324264357913),(802,32342566118351713927315536),(808,1139531116342124698),(810,131953677303905),(812,94002100028766003055345686),(822,113643749955257344492765209),(823,3539072),(830,1914089222441615402),(831,102261762416683),(832,216055242899462),(833,218254266155014),(834,213308745809960),(835,222652312666118),(836,224851335921670),(837,1842038771873669164),(838,1914056233065988110),(839,8855085744102650011686),(840,3099395317538511470598),(841,3514655),(842,3547451),(843,851248505401106459),(845,1558374128561045530),(846,3318039),(848,108203325485551235583762519),(849,576527280542253112),(850,3547421),(851,3383583),(855,213310893555784),(856,3547423),(857,216057524879400),(858,826975986097646090927729082438),(859,220455571390504),(860,216059672625224),(861,3187043),(862,986391133402873998),(864,3186987),(865,1139544862318362829),(867,3350827),(868,563016481593032760),(869,70375254491224),(870,8929070911222122463402),(871,4722830383870988599310),(872,2744623),(873,576511335945879578),(875,17531416866987303042629638),(876,9298276025712023183453),(877,2974031),(878,576519582350270546),(879,1139514622124392616),(880,563003285842837578),(883,3547447),(884,8043483056850581823569),(885,1859799),(886,576493741612089370),(888,13208332681418425950255),(890,1288077325875011610),(892,1053963273782313164),(893,218258695880776),(894,3285353),(895,3318109),(896,1824026575072108616),(897,224306009833544),(899,12618090908207934595091),(902,3948017612971300872214),(903,1080987620124303517),(906,576519582283071502),(907,3514703),(909,3187027),(912,38689205292383034577305622),(914,3449175),(916,3514711),(920,68725987041368),(923,3514715),(926,1288153190566690838),(927,38688983926947801253593119),(929,316950433453550340663233151036),(930,38690090862204860565749816),(931,3514721),(932,986403780672577675),(934,12322906983029065572432),(937,9335169527061367455956),(941,2842959),(944,1135037413930541228),(945,3449191),(953,37480832969660159670714408),(954,623996742093032377856395141320),(956,3481969),(957,7708172398800220013494626989596701),(958,986391685037965471),(959,7505387856700126030729720984199195),(960,986391133134340230),(961,35063092006408789468790858),(966,842270998598467723),(968,62476312257366017395436919340032163912),(970,2842752),(972,13356005721448725102666),(973,13872496542763753201752),(976,1085496717645291693),(977,36573880323514957748928556),(979,563016481593065532),(980,576493741612023834),(981,563012083009781840),(983,576529479565672540),(984,3440768),(985,3473536),(986,1139534415280079048),(987,8633918497494601515146),(990,911171626797153476288197296158),(999,131951059804241),(1007,1099002567986659442),(1011,62478827583202574600462077227852234808),(1019,990912328840241299),(1020,9150593952648576835612),(1023,8855419025868774957083),(1024,8929291605748087439565),(1026,73148092724476232504434830),(1027,963870386419859479),(1041,2951812344557387202574),(1050,7896044219949998620695),(1054,72846488553454369890590864),(1055,121510666264714),(1056,9150593969141251276858),(1071,911198831170329092483483123760),(1072,8053997654),(1084,623996742129880823407181561916),(1089,76171219020328988810018988),(1095,9003029019348689412179),(1096,9298249016208954138736),(1099,9150675058121249792105),(1101,95667176218673),(1102,12322934004627232448586),(1104,85770296074299),(1105,1121528813870252208),(1107,3449209),(1108,616564870210915885059058565167),(1109,3383424),(1110,13909362977973501091862),(1111,27506272503542194532073478),(1112,70375254491216),(1113,70375254458448),(1114,136901614207129),(1115,3481959),(1116,4722884455657577693222),(1117,544999334170386520),(1118,1058448728514674830),(1119,11142297321521979711530),(1120,11437445227251558113302),(1121,123709622419609),(1122,3506304),(1123,1504255606821888014),(1124,576491542320398358),(1125,13577366650333038387277),(1126,1288079525166702606),(1127,11142315338119512449038),(1128,1094477525801844870),(1129,10537345120),(1130,121504357154906),(1131,1139543212648366288),(1132,1139543212648317130),(1133,183632468197446),(1134,1139513522008596634),(1135,132502963167313),(1136,3481935),(1137,3449143),(1138,3416379),(1139,8486322025807343861928),(1140,616566985978863316084414873770),(1141,12765628834750780399645),(1142,139103322218696),(1143,3481903),(1144,9298244509318241820880),(1145,120407194820742),(1146,15099740188),(1147,1292580927314640918),(1148,827014676889547573699134709774),(1149,2596457950851484363688857282224150),(1150,3209985700644520189978),(1151,4722830383871055749134),(1152,3547439),(1156,139103053766856),(1157,9150593984536427307062),(1158,134702725243050),(1159,842269349062525062),(1160,102815008776326),(1161,1058448728581857446),(1163,842269348257251467),(1164,1062978718233223343),(1166,3383631),(1167,2892111),(1168,3416411),(1169,27808651550416138681237526),(1170,8892393614000302391425),(1171,16644964481),(1172,2744607),(1173,360326455177199633),(1174,16644833409),(1175,1053958323832209555),(1176,157240766185486),(1177,123701165514779),(1178,1139544312227045589),(1179,1040432130981970062),(1180,8486484121853924925523),(1182,133055537406035),(1183,13208413754460270542886),(1184,8633787858466026315806),(1185,8929278060856559296542),(1186,8634085096041432768608),(1187,8265123215508995563547),(1188,9150670557827942449320),(1189,70370824732686),(1190,132505715417264),(1191,1135030266030686301),(1192,972895727079022663),(1193,3449203),(1194,287236849089221411937397956634),(1195,9298244509318241452204),(1196,1053962723422060682),(1197,833263249520951440),(1198,8486484158686758821927),(1199,576527279736946744),(1200,118208171532426),(1201,102816753819802),(1202,563012083009323025),(1203,1288061931101593622),(1204,1918659564040838266886),(1205,32340684347767820887670790),(1206,9298275992726473170974),(1207,3416435),(1208,8634062633022300250250),(1209,11142315338119445266446),(1210,34760454700612563551961138),(1211,8053899350),(1212,233651187531790),(1213,213856219643910),(1214,13651153631026661179442),(1215,8633913992245169733770),(1216,2353044272575195376354240345006122),(1217,9298167940976341516444),(1218,990912328639144095),(1219,11585073224686030372890),(1220,12618554794363924963350),(1221,129207784136843),(1222,2039894),(1223,8892393616199057277072),(1224,129207784038539),(1225,35063091961364546388115530),(1226,1139543212648317098),(1227,1139539913509396685),(1229,139102985822269),(1230,193521630584924),(1231,1139544862318485724),(1232,123153356161078),(1233,2040035),(1234,16242204855),(1235,1859767),(1236,576510785049116686),(1237,70370824765462),(1238,193522167455817),(1239,1117027414004408500),(1240,111834973213594453799485490),(1241,990912328639144083),(1242,3481963),(1243,139104060407989),(1244,1139531663749259406),(1245,842269349196808334),(1246,108211921663782136115421254),(1247,8486322025257252348046),(1249,11585073225236054728730),(1250,3416427),(1251,66526963794000),(1252,8080642289266014240910),(1253,1103514963975757970),(1254,4722848401019082522671),(1255,1085497268072218825),(1256,1044962122311188519),(1257,986391134678106271),(1258,8855491084563197567006),(1259,186372858675272),(1260,1612416766616289350),(1261,127557308907632),(1262,14020088508102268911676),(1263,3408000),(1265,136349642858551),(1266,15200693646216236204092),(1267,576493191252230170),(1268,4722911466257004249113),(1269,69519950030907412308934790),(1270,10551947485560401289245),(1273,13208413754460270772294),(1274,129207784259659),(1276,8929282601297611768013),(1277,14020088512500852293692),(1278,891425031574052344718489616454),(1279,11437373169657520209951),(1280,12617969311018801094687),(1281,1062978719844090060),(1282,1139544861982859464),(1283,4169446095848346984465),(1285,157232243359761),(1286,333304857412976654),(1288,9298244509318241714380),(1289,9335151511563212128460),(1290,846779546229530781),(1291,15090724729618677481482),(1293,186368428949510),(1295,1508765255978467402),(1296,916142128071627735384957280306),(1297,3039567),(1298,1508769654561849426),(1299,4243161010154053894150),(1301,2941275),(1302,284758551638698843234070356050),(1303,129207784521837),(1304,1139531116543705242),(1305,132505379938449),(1306,12618009843415447429145),(1307,792729753094414482),(1308,1085468127255666827),(1311,200666509836360),(1312,34760602292582301121052759),(1313,1080987619922960528),(1314,990912328102273183),(1315,1558304301117038618),(1316,13577366650333239771233),(1317,76473745650166570851860680),(1318,9335174027361318961352),(1319,120960976576587),(1320,1612345848116297815),(1321,1139543212648267957),(1324,1062978719844114637),(1325,26297235971935726618165258),(1326,7383693401798483610300883088785451),(1327,2454453841690544221455374980022299),(1328,25390246441282633329664010),(1329,7627077366491404415415201427030088),(1330,9335169527061367455961),(1332,8966180598543021744346),(1334,9335137999114123043026),(1335,183624683593798),(1336,846853145309220565352855535686),(1337,15906463915),(1338,70376328274008),(1339,37480131907821365445066780),(1340,1085496717980950733),(1341,56831271429371022594851252093598662687),(1342,1630361895557636173),(1343,76473192009122789901680778),(1344,128457260727661745998151750),(1345,986391685037965469),(1346,132506990739537),(1348,73146911988722182323912850),(1349,8929066404872709161106),(1350,1139543212648243401),(1352,1085497267132694729),(1353,8965964399368870273158),(1354,1058449279075721355),(1355,8929215044004330766538),(1356,73148646126798443791212718),(1357,104576326562183575138156550),(1358,9298244509318174744777),(1359,120960977158219),(1360,9335169527061703000269),(1361,599233709255209286277610487951),(1362,73148646153823890047664332),(1363,76473487400253688167137481),(1366,1139539913106481325),(1367,1139547609687875765),(1368,8929070911221921120426),(1369,9187568540778157998282),(1370,576524531696156754),(1371,11437499272096421175318),(1372,9335137998015416770772),(1373,4722884453457749278807),(1374,139104597278893),(1375,130306826453197),(1377,1139544862318100653),(1378,76473745663681217957617864),(1379,8670987639222433071242),(1380,921139219441970303187357958226),(1381,1139547611365736648),(1382,1121523865061097589),(1383,76473708738656327737770163),(1384,12618090910408166268950),(1385,1288077325875011598),(1388,10551947485560669921311),(1389,1094477525197996179),(1390,8117553796212002873523),(1391,12322888965331752198158),(1392,842273747041992855),(1395,626472622208523650349258932396),(1396,9298280541963685331113),(1397,12618090910408166268998),(1398,111225898316026437949849648),(1399,9298240005718076661856),(1403,1630397080600928354),(1405,6936818045462168944774),(1406,648596970684858415),(1407,1058448728716075162),(1408,626472622208528145703354466485),(1409,1035907085978312785),(1410,1058448728715944075),(1411,70729023428980979902242951),(1412,1842004685268148230),(1413,1824007878944710662),(1414,986403780672577695),(1415,102816485294234),(1416,1139540463198052540),(1417,1139531114798727325),(1418,1049465718582927530),(1419,792729753027223687),(1420,1085463728873414798),(1421,1058449279075868826),(1423,8892118868581959327883),(1424,139102986346675),(1425,120960977551507),(1426,8633913992795529773222),(1427,1085463728604979342),(1428,1630361895557619754),(1429,614092012926716688527107997874),(1430,1058470171877130378),(1431,139102986313901),(1432,1049465169229701254),(1433,1040428282691272873),(1434,1139543210836074669),(1435,1288079523287638030),(1436,96218677100583),(1437,1139531116342476954),(1438,35063091988392191936053318),(1439,1103514961828012178),(1440,990912328974688403),(1441,1950085030084952078),(1443,1135011021960085660),(1444,1135011021960126620),(1445,98416425255046),(1446,114852675792886373519163437),(1447,8929066404873044705419),(1448,1135039063399309484),(1449,13651113095330943262802),(1450,111829918476942290041921591),(1451,1612416766616289318),(1452,1878064824006098994),(1453,576487143736950822),(1454,11437499272096421175334),(1455,76171182131347188388020378),(1457,986404327542382734),(1458,1139531115805270173),(1459,129205167022126),(1460,963870386017198219),(1461,1089992620221554834),(1462,9298140864396686942298),(1463,1121528814205796553),(1464,129207784546474),(1466,1504258906229702670),(1467,569517102982069618609310728327),(1468,70371898548246),(1469,138553095626840),(1470,1008885488952279121),(1472,12987084357369814777885),(1473,1085496717980573866),(1475,10603585551),(1476,17531121683048928624328710),(1477,711653962940539014),(1478,846779545692659851),(1479,846779546095444138),(1480,1035914781552861214),(1481,8965964399368870363290),(1482,788217355763310730),(1483,842260551761551502),(1484,96217938935951),(1485,12281716825),(1486,986399381686542483),(1487,10671562848),(1488,15436791879),(1489,1990727),(1490,123159598211216),(1491,101716571013289),(1492,76473487157030168680571050),(1493,8634062613231090950282),(1494,6862977020473640075402),(1495,9335169526511208620205),(1496,1139539913509036205),(1497,788217356300238983),(1498,11585118260681968443421),(1499,871585959134110364018242748513),(1500,1085495068646342832),(1501,1139543212648366256),(1502,1504261105521393734),(1503,968370137823658119),(1504,4722911480553876947000),(1505,986391685037899935),(1506,968383331963191431),(1507,73146948904731627220058258),(1508,73146911988722732079726738),(1509,1139547611231781052),(1510,8486321992267675230262),(1511,1139513522210095274),(1512,8670987648018593210506),(1513,933959),(1514,1062963873080549393),(1515,623994626140594960057253593254),(1516,96768768532615),(1517,1085466478122492072),(1518,132503232192687),(1519,1085496717980590253),(1520,1058466873409249419),(1524,1085491220020134100),(1525,1139544862318485692),(1527,1053962170175938590),(1528,139104060121269),(1529,990912328639144093),(1530,13355929156955920621615),(1531,9298140884736309698590),(1532,31133049948863736691679246),(1533,139104060145757),(1534,12322888965331752443921),(1535,9150548930945954291766),(1536,856721304912327355511609974813),(1538,1117015867252736089),(1539,626472622208528154501192302766),(1540,136345415245849),(1541,13208918152119904034863),(1542,131955691233424),(1543,5132063721132225703145775495020688),(1544,12323438472114914017350),(1545,7895918098815776399390),(1546,128104850071694),(1547,968361341395034254),(1548,8892375602350840471697),(1549,129758144315435),(1550,584378731088909509341715087516),(1551,1139545409590984885),(1552,120406858768467),(1553,13208386729564038815782),(1554,1134986279256858705),(1555,9297861653862831333457),(1556,9664471121),(1557,96768767614991),(1559,569507430690109528331179393158),(1560,87418758496337),(1561,123157584019542),(1562,100615985488010),(1563,9664602193),(1564,114852565094406981922807837),(1565,9298240006267967209642),(1566,1062978719843835950),(1567,120960776274016),(1568,1058442681200779430),(1569,1139543211641249949),(1570,13651113095330339184727),(1571,9335169527061702738093),(1572,1062978719843836079),(1573,842273747646120104),(1575,8634089657373004750986),(1576,9150404784419448447030),(1577,7932942221043364503687),(1578,13872496542763753201720),(1579,500184299868763656465291255862),(1580,1058449279075877039),(1581,1058466323049701515),(1582,8080516178031825715357),(1583,8670811983992216232071),(1585,1878064824006230066),(1586,626472622208523650349258932401),(1587,9298240006267967250602),(1588,34760565385583354886971479),(1589,120410617364555),(1590,13208413754460270772262),(1591,8080516174183870578843),(1592,1139513522210095258),(1593,846779546028318867),(1594,1008926170479853643),(1595,1558304301049856026),(1596,1121528813467541680),(1597,11437373169657520111647),(1598,134705208270977),(1599,708171223601909578370112487526),(1600,8707921668563799457930),(1601,1085463728873529489),(1602,792729753027199111),(1603,8744598960837414461610),(1604,1837537373954220104),(1605,1058470171944280203),(1606,846779546430816403),(1608,12322934004627232448526),(1609,1914089222441812010),(1610,1085496717511073962),(1612,1751930493697449994),(1613,9335137998015349260457),(1614,8633778838621581991950),(1615,9335137990317962666160),(1616,8597218666330316988586),(1618,103371644061172647422779414),(1619,4722884429816101527578),(1620,14314948153214964662301),(1621,576514084724932637),(1622,11437526291494759424041),(1623,111225787635561995961163824),(1624,1139543212648169648),(1625,1139540463197847709),(1626,1094503367077224661),(1628,129206173704365),(1629,111829881547431942942285874),(1630,100954603745421208274419759),(1631,1085497268072161425),(1632,193528878473313),(1633,4722884455657577725994),(1634,1085495617529675945),(1635,1360113478899417105),(1636,9298140897930449190966),(1637,1288077325875011601),(1638,623994626214584604382704558251),(1639,6899906535768945041547),(1640,9298001285247925452954),(1641,12987624852548561412188),(1642,96768164479022),(1643,3288653839),(1644,13208332681419566800943),(1645,15532622434706970304559),(1646,576514084456439830),(1647,95668115865622),(1648,9150233632238566301712),(1649,138554573062273),(1650,12322934004626560786446),(1651,981863890114265169),(1652,824254950418817166),(1653,1139543211641364653),(1654,1062978719373934731),(1655,16106922065),(1656,9664061455),(1658,1103514962096447634),(1660,576510784042164246),(1661,72846488503905427805044880),(1662,8043744286519219970071),(1663,225330477396380492665574211590),(1664,134702188298408),(1665,76171182140359338062487722),(1666,851283145454321821),(1667,64684246680382504472526987),(1668,9298244509318241558704),(1669,986403780672307293),(1670,1094499518719279258),(1671,119857237205085),(1672,98967926169768),(1673,128105185681579),(1674,108203104088588605979025455),(1675,11437733490063571353655),(1676,2891904),(1677,1058466322579603590),(1678,1121530463204868153),(1679,1139514621117661341),(1680,106394622395774244099989596),(1681,9298275989428407902297),(1682,9298244509318174343337),(1683,8486186877131357364311),(1684,9298122867041077305433),(1685,846779545692659869),(1686,316950131222090942203143397464),(1687,1080950778497736734),(1688,138548934877277),(1689,9335142502161846821044),(1690,7895909108658951888924),(1691,842273747645841542),(1693,9298167937122211668057),(1694,9298212923639857995875),(1695,9150566911255912357917),(1696,8633913992243559088167),(1697,100613434908761),(1698,6936818045460759527558),(1699,67706302975003145121497238),(1700,71031291808897980798419078),(1701,9335137998015014060236),(1702,136351656902713),(1703,7932924206644854997131),(1704,138555110064257),(1705,8929278100440655380518),(1706,8486322008206566809616),(1707,1085468127255675049),(1708,9150670557278186627245),(1709,76473450479738993235148974),(1710,70730203939511060128219166),(1711,12765561280206010277919),(1712,132503029792784),(1713,76473708761182573486997692),(1714,1080983763846643793),(1715,13356005721448725102683),(1716,9150404799263593086998),(1717,1139543212648112304),(1718,16107184225),(1720,6715191360210583502862),(1721,1085463728806281351),(1722,1121528814205796521),(1723,96768431890447),(1724,1932092624492609558),(1725,96766553079847),(1726,2039922),(1727,1540287703248683030),(1731,157232243326993),(1732,1585337444088897613),(1734,1288061931101593614),(1735,28110587807869520008265734),(1736,2351232),(1737,576477796478664718),(1738,1058448728514699406),(1739,4722848400468722704410),(1740,15100796952),(1741,136349643120727),(1742,8634062617628936134794),(1744,1499238),(1745,12618608891985211834390),(1746,138546586230899),(1748,4722803382616001224718),(1750,1990758),(1751,930969599781064652067789275161),(1752,1990742),(1753,76170997623352613229904026),(1754,4722884447410435317786),(1755,26297162157915291007500302),(1756,76473745654671269923790993),(1757,1139544860908789941),(1758,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567254,get4 s2567254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30340bb82e11565 0x1442658515030a 0x202c17489270062 0x187449341778212) (w 0x1d3428c8a2485c3 0x4744c3436387de 0x15ec11281df1066 0x1a4678884d103e)) (q (w 0x23845ba83af177a 0x10dc39587270d2a 0x5fc0c187f306be 0x268c42787c30796) (w 0x2e84425861f1042 0x186442883ef0c36 0xba4084880b030a 0xb8442289270062))) (q (q (w 0x20ca112c177108e 0x1c8c10089211802 0xc432684370b6e 0x1fcc42789271ada) (w 0x77c02882e909c2 0xdbe0c1835e86cb 0x15ec2be865b06ca 0x1284322884d0aea)) (q (w 0x2e8442883ef044a 0x268c30c88211096 0xb84422861f0c36 0xf2c0bb8847124e) (w 0x42440581850f86 0x896427805105d2 0xfbc1d7875b0909 0x249c4c682e18666)))) (q (q (q (w 0x6143e183cb108e 0xdb442781091016 0x8940bb82e90942 0x249c04c89271afa) (w 0x187c30e8d068133 0x60c1c0805900ba 0x89404c8515072e 0xc4084880b02ee)) (q (w 0x207a02ec2e9124e 0x12c43484099917a 0x276071809c8213 0x1dca0bbc4a1148d) (w 0x175c0d3821504ca 0x291c09f8a7d0ace 0x24844e2896f0ec6 0x30442f887110e26))) (q (q (w 0xc4028864d0cc2 0x173c23e805d0b56 0x896426851906e6 0x291c1ec8a810e69) (w 0x14411284a111da 0x896426851900ba 0x4fc10a828b0611 0xe540af82b1156e)) (q (w 0x1cd435286e7136a 0x18c2588a470e72 0x25ec38186f30b4e 0x346a680430d12) (w 0x32407b80fb01de 0xcac19b832f0886 0x173c23e83e50c9a 0x1fcc41083f507d6))))) (q (q (q (q (w 0x24b40c287c302fe 0x21341b980510062 0x1cdc0bb8c1080c7 0x15f42b387690e2e) (w 0xdcc28c8063044a 0x18ac4108853109a 0x352c01886271096 0x173c30e892d0842)) (q (w 0x14402e847d0dd6 0x352c1cb883c80c7 0x3be02885930aea 0x18e1f780631089) (w 0x26d42b681df1515 0x207c0d582b30dc6 0x3dc07d800d169e 0x287a09fc8210192))) (q (q (w 0x1a41ad83b70afa 0x5e41958bc5068a 0x213428c813f0886 0x1bac6a6884b01de) (w 0x20cc0c1862b0c4e 0x24b442281851266 0x173c23e805d0062 0x107c5f440ef821a)) (q (w 0x4fe30486430186 0x18c241898d01dd 0x10ea031c3e507de 0x57e4108d4d06be) (w 0x1d543948d9b0869 0xa5c44785170a5e 0x2ebc0d086070cc6 0x15042ad843b103e)))) (q (q (q (w 0x17144108d4d06be 0x211442583330c4a 0x2fa44768623139e 0x60c42889350186) (w 0x35f449680510062 0x1ba0bbc05d00c6 0x291c03481df021a 0x26d439b83b70ad6)) (q (w 0xac437186e511c2 0x128432d8b2b04c6 0x31a037c3730afa 0x2cac112c0b31642) (w 0x1bc5f48605084e 0x20846a6835f0666 0x5fc31086251096 0x213449680310306))) (q (q (w 0x10a4028805d0b26 0x109c112815680df 0x1b2112c4d90c0a 0x18dc37187d111c2) (w 0x10b46a6815f0562 0x14841df862517fe 0x21341b9847d0a4e 0x1740188be90942)) (q (w 0x10a40ab8263125a 0x207c0c28dad07ca 0xd245f4865b00de 0x164c21482250652) (w 0x24b4428817f0306 0x1440bb859d0062 0x1741f280631afa 0x1b41998dac80db)))))) (q (q (q (q (q (w 0x21446d8806310a2 0x14dc4a4406380c6 0x66c59789951776 0x294c588831b043a) (w 0x14541cb86f90b26 0x132c24a898517d2 0x144496884702fe 0x1b6c5ba406d8062)) (q (w 0x5e40ef80690ad2 0x2cc058851905f6 0x21ac43488570286 0xa8437c831b018e) (w 0x19944cf857d0b3e 0x30c28884270cc2 0x35f40bf83b907a6 0x1b409f861d0c36))) (q (q (w 0x1740c183e500c6 0x1452037c0510062 0x13fc326806f11aa 0x1be03180510062) (w 0x2cd411085a119f5 0x26dc33386090636 0x4dc53680510cc2 0x14424a8499130a)) (q (w 0x31e6788bf88167 0x14463e8bf10c95 0x31c42541578062 0x207c30e861b108a) (w 0x92c02e8257018f 0x7a44c0884a82bf 0x207c428884d0c36 0x175c51183b282ef)))) (q (q (q (w 0x15e428b836d044b 0x33c42f88177132a 0x88410d881f0cc6 0x9b40af81a104a6) (w 0x20841dc83db0496 0x20cc30f8b6f06c2 0x155c0ab861910a2 0x14442380b31212)) (q (w 0xf94031806d00de 0x7f44ac42e980ba 0x127c1898bc300be 0x17c5e443098296) (w 0xf6c0af43458016 0x256446b8d6b0772 0x68430f8821068a 0xba40a5849f0612))) (q (q (w 0x24242ab861902ae 0x1b403788470166 0x14402e83e500c6 0x5e44df881e85d3) (w 0xe0c02f80591152 0x187c02884d30922 0x1704016824886cb 0x108c474881f1732)) (q (w 0x52441981d3041a 0xd9424f81450296 0x186c325861f057e 0x167c2c9865f0cb6) (w 0x24242ab861905d2 0x18bc03788470166 0x1441f2806300da 0x18e02e85ab0062))))) (q (q (q (q (w 0x17040168b9912fd 0x23a430f81d3103e 0x83430d864b1152 0x16ac2cf865f0cb6) (w 0xc42ab86190c5e 0x5da037c051125a 0x88412986630be2 0xf6c125815f0342)) (q (w 0x2dbc1b088210772 0x186403781570c3e 0x17405989090aae 0x5240a28051125a) (w 0x15d2037c14b1066 0x1bc2c982e99346 0x144496805d093e 0x33c428b822480df))) (q (q (w 0x207c4ca85f104da 0x94c10d86631066 0x57c0d082210612 0x187c1dc83db1042) (w 0x164c46b8d6b02ae 0x24242ab861910a2 0x144496805d0166 0x208a0afc06f06da)) (q (w 0xee41ed824b19e2 0x20cc0f48b6f06c2 0x17449680b31212 0x2134037836d00a2) (w 0x187c1a2422582be 0x24b405984910c32 0xe1e12b81a08613 0xd841cacbdd103d)))) (q (q (q (w 0x155c0ab8309044a 0x134c0af83831212 0x14402e892d0166 0xd94325422580de) (w 0x89432f865b0c36 0x24242ab806f02be 0x16ac01880510166 0x1022037c92d00ba)) (q (w 0x24b430c83250c3a 0x164c2ce83830016 0xd140e940b380a2 0x192c14e861f0342) (w 0xca4304861b1462 0x16ac24983830166 0x164c2ce859f0c5e 0x14449680310c32))) (q (q (w 0x1994139864a8167 0xca44848609148a 0x1445b2892d0062 0x207c16a8d4682bf) (w 0x8340e988a90342 0x197c00580bb173a 0x18745528409017e 0x16ac30d864b0c3e)) (q (w 0xc430c85930c5e 0x57c1928b65125a 0x74e028859f0b3a 0xc940e9861d0a05) (w 0x167c49680b302be 0x2ce02885930b3a 0x20cc199826d12e9 0x2abc28c8821108a))))))) (q (q (q (q (q (q (w 0x212c30f83fd10a2 0xca44848ac50342 0x15042ab85590aa2 0x16742c9884d0166) (w 0x24b4031805d0b3e 0x1b0a059c06f00a2 0x155c52689090c86 0x171a0afc051125a)) (q (w 0x89633381d38442 0x142139c05109a6 0x32e40bb4225844a 0xd84410824b04a6) (w 0x74c33185f10c3e 0x9cc5268225091a 0x20cc028892d0c32 0x95c1748176844b))) (q (q (w 0x198c1b085f10496 0x242424684d70636 0x68430f88211066 0x1440ab8619044a) (w 0x33c440f4177925a 0x28cc11882738766 0x23842e285c70772 0x17645b2878506da)) (q (w 0x199c2f886090636 0x208413681770cc2 0x55c41982250c3e 0x2cc0af861910a2) (w 0x24b402e806300de 0x8c4063417780a2 0x171c1dc8a330496 0x1984304805d0b8a)))) (q (q (q (w 0x187c410892d00a2 0x24b4059805d02be 0x30411d82fa818f 0x15d420488051532) (w 0x133c2e389a30c3a 0x5dc0a580c7091a 0x1bc059815f0c32 0x1be496805d00a2)) (q (w 0x1d3437e835113f9 0x21143c78a410666 0x122c242861d08fe 0x1da43b187170e6e) (w 0x193428c85670eca 0xdcc317805d0b56 0x144496861910a2 0xe646ba89248167))) (q (q (w 0x1442ba8d4b072e 0x173459e40c7925a 0x17c40d083330442 0x199c33089b7108a) (w 0x146403180510c3a 0x173c29180c7109a 0x24b46be81c71096 0xd8a0afc05d00de)) (q (w 0x187433088450be2 0x1440af83b902ef 0x31c426884b108e 0x35f42e781c70a46) (w 0x57e02e806f125a 0x212c423817700a1 0x71c29180c7109a 0x1bc4968d7d0b9e))))) (q (q (q (q (w 0x57c2ac8a8500ba 0x26820afc05d125a 0x14d42ed8505055a 0x22dc392895315d6) (w 0x1ccc19986451246 0x187424288450e6a 0xdcc28c815f0942 0x18bc03180c7109a)) (q (w 0x71c291884b108e 0x1bc4968d7d0b9e 0x2cc42640c780ba 0x212c063857d0b26) (w 0x1440378847038e 0x1ed2037c06300ba 0x25ea059c5570b7a 0xecc19b80c7808a))) (q (q (w 0x1e2c28a83b9177a 0x1214055847f0942 0x1c5c39b85db0916 0x159c3b2876912a6) (w 0x57e1b9862f0a32 0x186c2be864d1096 0xc4031806f1afa 0x164c426884700a2)) (q (w 0x106a0bbc05100ba 0xc6c0a58a45068a 0xff413f864b053a 0x2fa430f86090fee) (w 0x2cc0bb84cb14da 0xc40bf859f0b26 0x1bc6be85cf00a2 0xdcc4c940b380ba)))) (q (q (q (w 0xc409f805c82ef 0x68209fc05100de 0x171c0e981c783ae 0x4fc3258bf10cc6) (w 0x2cc02e803100a2 0x14bc515848a827f 0x190c2ab8a0483a7 0x17403780b3027e)) (q (w 0x125c41940b380a2 0x684422830f0c56 0x2cd42a0855b145a 0x176c2be86630b8a) (w 0x14402e85190ace 0x1ccc4a98735136a 0x4fe0318373090a 0x10dc159832b13a1))) (q (q (w 0x75e4108d4d06be 0x154c31388450c52 0x1b9c392813f1096 0xdcc24287390e66) (w 0x1444553884d0a4a 0x60c03184a111da 0x173c037805100ba 0x75a09fc0b3108e)) (q (w 0x1f0a0ebc8e30e4a 0x15ac1d981df1aee 0x18a40eb87650e26 0x2cc0c1818500c6) (w 0x189c422422580de 0xba61b982250463 0x4b2184c4b10d5d 0xcbc02289330212)))))) (q (q (q (q (q (w 0x122c24280ab066e 0x1cdc2ed83af0766 0x1d943b489530e2e 0xba442585190ace) (w 0x2134292857d06e6 0xee42de85c1081a 0x14545f4899f0cc2 0x1bc0318169027e)) (q (w 0x173c028803100ba 0x3bc24540ab908e 0x1cdc20e83b90e9a 0x1e1c3a9851511c2) (w 0x17542be84a10f0a 0xdcc28c878302ee 0x149c2918d4b109a 0x173c21080630062))) (q (q (w 0x211c028805d00de 0x42605585f10166 0x75c12b871304e5 0xc4c0d085550b8e) (w 0x3bc49988330c52 0x1740c1818500c6 0x173c292806f00a2 0x3be059884d06e6)) (q (w 0x189c2aa81d71089 0x14431483130342 0x122c4aa87331066 0x18c27382fd01de) (w 0x18a441085f10306 0x173c29281091096 0xee4423884d06e6 0x30c307841d07b2)))) (q (q (q (w 0x2ac03780b300ba 0x170411240ef80a2 0x212c077857d0b7a 0xdcc2e785250212) (w 0x1741dc8847109a 0x3be084884b0462 0x145432d89cf11d9 0x207c66387c2825b)) (q (w 0x15e448c824b03be 0x2c140d083811936 0xac44198263155a 0x189c422835f156e) (w 0x17543c489010dce 0x183c2c98d4b0a2e 0x4b428880c301de 0x212c31488211a9a))) (q (q (w 0x60c0c280630212 0x2cc2e784210062 0x17c4028805d00de 0x1d644fe40ab8156) (w 0xdc43c286b9116e 0x1e0c2ea863706aa 0x14641998b3d08ce 0x77c117844081df)) (q (w 0x14d42b480690346 0x238445b89b516ea 0x18c442941098666 0x3bc08487270862) (w 0x18c2d583330a32 0x20ca077c05d0166 0x126c522810d1386 0x20840eb836d0dde))))) (q (q (q (q (w 0x3bc4258629044a 0x14942be85bd0b82 0x198442282fd109a 0x10741fe827f133e) (w 0x14545f483b9081a 0x2ac23e84cb00da 0x2cc0c180630b9e 0x1bc028803100ba)) (q (w 0x88a055c12900db 0x21143a6835f0666 0x32d431188470c4a 0x18c28a8be90772) (w 0x1bc018805d0306 0x2134425806d10a2 0x18941af40b38156 0x2114199892301df))) (q (q (w 0x132c423862306e6 0x18c42680b30942 0x214403780510306 0x2ce055884b00da) (w 0x1d5439480ef086d 0x145c42283330a5e 0x13742a08d4b0c46 0x24d45f48ab90996)) (q (w 0x2ac42580b30b26 0x60c031806d10a2 0x1bc028803100ba 0x1b61b9884680c7) (w 0x132c4768511154d 0x23ac08a816e80df 0x1bc46a87f3109a 0x202c32684a109c2)))) (q (q (q (w 0x17449684ff00c6 0x1b41d940ab80a2 0x164c47086f9109a 0x199433386ad083a) (w 0x1f0c18a80711b0e 0x2fa41dc83dd031e 0x2adc41980ab0a2a 0x24b431188510842)) (q (w 0x3534028803100ba 0x202c41087dd01a2 0xf7428a406d80c6 0x17401880ab0f86) (w 0x1a4c6c38623125a 0x1f74068806d0dca 0x1b641080631016 0x23543118aa71939))) (q (q (w 0x128426588ed0a22 0x13fc031880b0c9a 0x2ae028805d125a 0xdcc42686eb1a95) (w 0x2cdc35688e10766 0x202c0388051108e 0x14541e983b900c6 0x2ce496805d0062)) (q (w 0x4341d989291415 0xff424a8b3b06da 0x2fa41dc83d90166 0x1fcc03880ab0a2a) (w 0x624031880b0f86 0x144018805d031a 0x18ac03640ab925a 0x13dc1d9406d8156)))))))) (q (q (q (q (q (q (q (w 0x125459d836d021a 0x9bc340872e8157 0x280415a863908c6 0x68c4108c7b01c6) (w 0xecc29f83770c52 0x238c39288e11096 0xccc19a832d0202 0x63c35586ad0656)) (q (w 0x4340b181711256 0x1f0c036884509fe 0x19941f2840d07ba 0x21341ff852510a2) (w 0x107433085bd133e 0x202c1dc83d90156 0x24b428880c300c6 0x3682059c05d00a2))) (q (q (w 0x2b4c1d888210a32 0x1c4435889c512de 0x126c1b683b30e32 0x267c428884d0166) (w 0x202c055841d07fe 0xee4036884500c6 0x30c028851107b2 0x1fca055c92d00ba)) (q (w 0x2cdc06987dd0312 0x2142059c92d02e6 0x24d42f88517188a 0x21342c9899f1a96) (w 0x25bc47083b306e6 0x211c05986a90d5a 0xf4c28880c30156 0x24b4031880b0772)))) (q (q (q (w 0x1b4422805100ba 0x145c528884a8157 0x2ae46a58a690a82 0x137426c859300de) (w 0x211c05986ab0ec6 0x211405585150996 0xc402e892d00da 0x3274031880b00a2)) (q (w 0x128426584e1108e 0x18c40580ab0a2a 0x2ae0288031125a 0x20cc0338053171d) (w 0x2134423870d0142 0x23b406983690cbe 0x172465884a10996 0x96428a87dd0b96))) (q (q (w 0x1f0c1ee818b031a 0x1a403f8071103e 0x202c03688450156 0x1740188051125a) (w 0x27b4414405380c6 0x187c3dd815f0c36 0x155c5b78c190afa 0x1364018864d11da)) (q (w 0x1ce4358805109c2 0x14c6be83ef090a 0x1444250837300ba 0x23b42ab8c1880cf) (w 0x1c440f80670f8e 0x1364029805d00fe 0x167c5b7406780a2 0x18c033880a80db))))) (q (q (q (q (w 0x122c0b5843680cf 0x1c4438989210e4a 0x2861b983330e9a 0xfbc050861b0f95) (w 0xf7440580710f8e 0xc403385150772 0x1740298d7d00c6 0x1f34565899e80cf)) (q (w 0xf641ee880b00e2 0x1f32055c51507a6 0x31e447640b380de 0x1c440f80b304b2) (w 0x1bc40a40b380fe 0x14403380ab0166 0x35f42e780630062 0x352a033c05d00a6))) (q (q (w 0xb8442840ab9346 0x2ac42683730c32 0xee41ce861b1096 0x174423805300a2) (w 0x31a442840ab8942 0x212c2a0884d0c32 0x2ac45185cb1962 0x211c02980510942)) (q (w 0x74a055c05d04b2 0x49c42883ef0a32 0xdcc55788330256 0x167c42683330342) (w 0x32c442585410ab2 0x14445185cb0b92 0x18c405805300ba 0x2841f78d7c8167)))) (q (q (q (w 0x186c4cf884b109a 0x2cc1dc8a330c12 0x207c3e182590156 0x202c423807f00e2) (w 0x18c02e805100ce 0x2634029406780a6 0x347463d406780ce 0x28cc32c85bd0c12)) (q (w 0x28607183b91b72 0x2cc40d08aaf160d 0x2842e58cb10ab2 0x212c42281a30666) (w 0x18744dc82471042 0x964034861f0c36 0x1fc40f80710f86 0xc402980671016))) (q (q (w 0x28602e806300a2 0x242451985570b95 0x1f0c12c80a1099e 0x202c03f8071103e) (w 0x18c02e805100ce 0x11ec104406780a6 0x192c32f861d1152 0x186c0d08c7d02ae)) (q (w 0x96412d825d103e 0x172c30c88d70b56 0x134c26783290aae 0xc402e80530996) (w 0x140c1ad40a180a2 0x764325836b0c3a 0x172c46b825f12b6 0x134c26783290aae)))))) (q (q (q (q (q (w 0x144018805d00a6 0x133c194806d0142 0x14402e805309a6 0x9244e28af68157) (w 0xf42cb83470d52 0xb4425861d0a32 0x15f416a861f0c36 0x95c1298b6f0342)) (q (w 0x21342e580a10156 0x2144033806311ae 0x133c19485570c32 0x14c018805d09a6) (w 0x272016c0510996 0x208442588450666 0x14c30f861b0c3a 0xf6c3e180631016))) (q (q (w 0x133c194802d0772 0xb6028805d09a6 0xeda018c61f00a5 0x1c944708437149e) (w 0x2b4c07186ab0d5a 0xf40188820807b 0x14c30d884b0666 0x18c405802d00ce)) (q (w 0x2082016c053131a 0x23e4423403195a6 0xccc47b403d8766 0x211456980e307de) (w 0x214430f861d1042 0x18c40580670c32 0x186c425802d108e 0x51c0fd402d80a6)))) (q (q (q (w 0x14e1f7848680a3 0x139a02ec3ef086d 0xe5c50140638b26 0x87433340678aea) (w 0x2762cf89950f42 0x2862eb89530f61 0x10ca055c7790f65 0x10da059c45701a6)) (q (w 0x26c46ae40ef8e52 0x20644ef83ef12de 0x277a084c02d101a 0x4b61f7812b96b2) (w 0x12ac245837919fd 0xcd41968921095e 0xdcc39f89df0dba 0xeb421b413f87de))) (q (q (w 0x1eca0abc48b02da 0x19f43d9415f91c2 0x5b6253850882c7 0x172a0b7c3111a09) (w 0x9c1a141778aaa 0x75e03f817083a7 0x27920ecc9b50f65 0x7ee2bf86731156)) (q (w 0x6001800101cd 0x23fa001c0c10505 0xdf448c420980e6 0xb445542238b32) (w 0xc3c4868662844b 0x9ce1008994845f 0x91c29f835703a5 0x74e2aa81b702ee))))) (q (q (q (q (w 0xac62e38c8712ad 0x58a16ac2c90d45 0x37c087416386e6 0x22c2170c17102e6) (w 0xb433742e9894e 0xcd61b683b2865b 0xac2104c02d0411 0x24f434d42b1999a)) (q (w 0xd161f78c768687 0x20621a3c8251056 0xd164078815068a 0x25a21abc9f31095) (w 0xb9c023801103ca 0x231434989ab02e2 0x1c0a173c9df11ca 0x1c0a1b1c447089a))) (q (q (w 0x26fa1b2c3c3077a 0xde60ff8b4f0c42 0xe6631085250a7d 0xe7633a84bd1161) (w 0x23121d8c9eb0491 0xf4e19983bf9af2 0x25621ebc3731985 0xb468c43db880e)) (q (w 0x107e1e488b287c7 0x1262211c5f30f5d 0x1b7a0a8c49502a2 0xadc17d443b861e) (w 0x112e01689aa856f 0x277a22ac02d1295 0x7642b64467805a 0x2c141028a8883b3)))) (q (q (q (w 0x11d637a881088df 0x177c17b80350931 0x1d8201ac6190bc2 0x28223bc2270cbe) (w 0x94c40f40a18a32 0x11fe2f985d688f7 0x120e0cd859f1291 0x14fa243c26d13cd)) (q (w 0x19cc462433f867e 0x125e12b8b32891b 0x2c0a6892f12b1 0xe601c810a895f) (w 0x235a1efc70f07bd 0x42a258ccb103b6 0x187420480bb016a 0xc8c01d847305ae))) (q (q (w 0xc54695403b864a 0x13164d1857685af 0x2e3226cc3151429 0x1fc1db44f3840a) (w 0x38c47b8ad289ef 0x126c4c1849e8a07 0x355c5ed82408a0b 0x1ef440b451384ee)) (q (w 0x15564a288728aa3 0x10ca2cbc4510f71 0x1ec439286cb1842 0x176199805c8b33) (w 0x168a2d0c9891089 0x16ea26ec4dd0626 0xb446240ab8156 0x169e3948ca48b47))))))) (q (q (q (q (q (q (w 0x21da2d7c2051839 0x119a2d8c7cf16fa 0x2064409894318c6 0x16f633c87448b6f) (w 0x23322e6cd911b19 0xf2c1da45e19b22 0x182603887be8c0b 0x94635986d504a1)) (q (w 0x1144307c0d70869 0x18c639287b08c33 0x229c429866d0fb9 0x211a31bc02d0d56) (w 0x212c42288511976 0x2844284639909a 0x286016884d1096 0x74a321c2ef18dd))) (q (q (w 0x67c5d441d384ae 0x19266628bb88c8b 0x40e265810317d1 0x142232cc44f0f35) (w 0x15642e5466b889e 0x2e5c076800c8ce7 0xe234fc1790cfb 0x2dc0bc40f381e6)) (q (w 0x1a9603887d0816f 0x2e0a354c3151505 0x19d45c046b383fa 0x134e2698aa08d87) (w 0x5b20fbc1f7163d 0x19e4074416d8cea 0xe861d0880081d3 0x367236ac6711b5d)))) (q (q (q (w 0x2c1ed46db8016 0x13564cb84d487b7 0x23ea030c02d00c1 0x35443f346df8ce2) (w 0x1b9633887428dc7 0x11ba1efc32507bd 0xb46b4446f8016 0x16be54a85ae8ddf)) (q (w 0x3a237bc02d0d95 0x19dc5e040e98c5e 0x1bf60168d528cef 0x29d2211c6710845) (w 0xc9c1ef46718cf6 0x19ee0168cde87bf 0x16ba386c2011b65 0xd42f745af89e6))) (q (q (w 0xccc0388502806b 0x1c3e0768bb28bdf 0x6822dec44f0b79 0x53c3c64711861e) (w 0x1c8e0718d7e8e27 0x40a393c3051699 0xdb446d410387fa 0x1cce10f89488e5f)) (q (w 0x34d22e0c5c100cd 0x1cd64598d29073a 0xf239cc15f19c9 0x309c365473b82be) (w 0x26446ca473f9166 0x1d1659081a08e87 0x280a3a1c74317a1 0x344c2e2474f8b52))))) (q (q (q (q (w 0x2dc42ca80670b92 0x165618a8a9280cf 0x1716274891f1339 0x1d46004800b011d) (w 0x219c43a8aef02c5 0xf24458475599c6 0x9d614482748eb7 0x224a033c0671a95)) (q (w 0x75a144c87b0ce2 0x20ca0ebc8c50d26 0xb442387c309ea 0xccc21844f59016) (w 0x126c5b5849e8ecb 0x118416583a28ecf 0x11a428a43a388b6 0x324460445b812e))) (q (q (w 0x3f40bc88211a9a 0x11862e789a481fb 0x11a641480e31025 0x1ad2339c2570ce5) (w 0x1da61d786b58716 0x10cc218833308d1 0x14341e08c888ed7 0xcac21847838a12)) (q (w 0x13061c984c08863 0x10da3c2c1bf0491 0x1e1e1f78aeb020a 0x936039824d17f1) (w 0x213c4258aed10a5 0x1f0c1e5878d805a 0x25e43d94793909e 0x1e761b983b28f37)))) (q (q (q (w 0x1f523d0c059107d 0x1fc59b87f509f2 0xb43ca834289f3 0x1a4c50587be8687) (w 0x1e564d588c501c6 0x2d523d6c1e90f51 0x25bc47289c31336 0x1ed61f787228f5f)) (q (w 0x222a3dec2571935 0x4b60b1885d025a 0xdcc3d989b50acd 0x1efe0168847109a) (w 0x179455684dd0df1 0xc4c333821f05ea 0x54a2f2cabd0c3e 0xf7e1ef8c0d030a))) (q (q (w 0x63442384f90211 0x2314349881f181a 0x2e240964109805a 0x1ec095884707ea) (w 0x16dc2d98171112e 0x4241158937109e 0x23143d986930ef2 0x10c0288ccf00aa)) (q (w 0x83c0cd83df001a 0x15f42f882d9005a 0x43417a8263017a 0x167c556821f05f2) (w 0xee430983130cce 0x2af430f89af0a2a 0x14631585e5033e 0x166c0fe85af1901)))))) (q (q (q (q (q (w 0x144265831309ba 0xc4c0cf8d328213 0x1ec44a98638825b 0xbd4131862b005a) (w 0x132c084812d043e 0x1894314831300a2 0x206c22b87d680a3 0x4b614f8dba8213)) (q (w 0x83e36586e91165 0x87e401817d0fa1 0x79e0f380770d9d 0x159a135c0dd04d5) (w 0x14c21efc3890722 0x20aa0e4c1cf0392 0x113c45941cf979a 0x13e60f488be89bb))) (q (q (w 0x2a2c40f81df0d9d 0x1a4410802d1732 0x2f441eb884c8b5f 0x212c01686cf103e) (w 0xf2c23243d788fa 0x1d8c2b381a70722 0x1c542fb85f3138a 0x277c3d883730a32)) (q (w 0x2f443e1884d0142 0x11f42e7802d0112 0x208403483d71096 0x7cc00c88b88723) (w 0x1a7436080e70002 0xb0c16481990d0a 0x1b9c65682b5055e 0x6ac47f866f0422)))) (q (q (q (w 0xbec1318391103e 0x2c05183d703be 0x1bac429884b0b5e 0x5a4016861d0c4e) (w 0x1a416c85cf0852 0x57a000c82102f2 0x12c412f40e7805a 0x302c2e543919962)) (q (w 0x23fc3d8824b0ec6 0x18141da884f0772 0xed6199802d01ce 0x336a1ebc8d51489) (w 0xedc36787b10aca 0x1e6a232c33302be 0x18842b2c02d1742 0x35c22d7c36d00d2))) (q (q (w 0x212c2bd862503be 0x101c5cc881f0c42 0x1a401685af093e 0x15941b68d0c8b5f) (w 0x147e03485af0a3e 0x33642d7c6251041 0xdb43b18ac70a2e 0xb429385650f62)) (q (w 0x2346d6881f108a 0x1a4479814b00aa 0x1f0a28fc6230a3e 0x188c42285af076a) (w 0x1a40468085103e 0x23121dac6211096 0xedc1e283e701de 0x7ce36281f2878b))))) (q (q (q (q (w 0x8440928b0b024e 0x16bc36788ff1b26 0x38c2d743e7805a 0x1a42af800f07ce) (w 0x207c42283b51016 0xf9e42386211096 0x38c0af83c516e9 0x1f0c5d086251042)) (q (w 0x1a442283e7010e 0x1884425800f005a 0x188c42383b51016 0xf9e34985a2878b) (w 0xed4405806902e2 0x179628185ae8b6f 0x1d040b9842d0a11 0xedc38c891d0d62))) (q (q (w 0x127c24c836d0942 0x16dc08685e507ca 0xed4405802d00d2 0xf143118ba1108a) (w 0xdb42b245b78c42 0x1a760348613893e 0x18c43b246c58c46 0x13ec2d74631805a)) (q (w 0x18c41f286c5021a 0x188c422880b1096 0x150435d89bc89f7 0xd441d5836b0d5e) (w 0x2dd424a83b90712 0x28343b188e106da 0x5cc08686ab0d5a 0xf94216840f0d8a)))) (q (q (q (w 0x742af85cf00d2 0x212442588451016 0x2e842db84fb088a 0x18841da83c50c46) (w 0x1a45d085e5004e 0x188c42283b51016 0x4ec006436b8c42 0x234457f413b80aa)) (q (w 0xdac09d869c876b 0xeec50b83628277 0x1c5c3948b750eca 0x1a433788c50d62) (w 0x2124021880b005a 0x101c0068be1099a 0x147c1b5813b07ca 0x2dd209dc5270852))) (q (q (w 0x1ab41bd88e10712 0x1c2c0898d8d141a 0x36dc06d80e10d12 0x1fcc405847d0226) (w 0x3142818820878b 0xf945d083c51066 0x10c02b8059093e 0x147c405855f00d2)) (q (w 0x10e09d85270852 0x10c00684070c25 0x149c214836b00d2 0xf1601685cc8087) (w 0x1fcc40580691066 0x10c02a800d029a 0x36b428f836b0276 0xdcc2b240439b62))))))))) (q (q (q (q (q (q (q (q (w 0x352a02ac847109a 0xf5209dc59314b2 0x14d4232836d0a2e 0x188c5d188450aca) (w 0x6ac29387b3116e 0xdae01686cf03be 0xccc2b289f50df9 0xf5629385230852)) (q (w 0x4340a581d71015 0x211c41984af1516 0x15ec426837303d2 0x149c29182a706da) (w 0xb436781df06d6 0x150c4ed442d8456 0x34440544658a82 0x6340c2867b0fba))) (q (q (w 0x8ac67782291092 0x11142808c3e89f7 0x108c2f984a10c76 0x15f427d899510aa) (w 0x119468a884d0aee 0x214c21683b30772 0x148c1ea88450c3a 0xdac0ef824b10a2)) (q (w 0x22dc47086cf11fe 0xb445587970f66 0x3f21b5c1ab0a4e 0x212c30e81810296) (w 0x6046a643d58c4e 0x12b4184442d96ba 0x9bc54d87f312f6 0x211c157810d026a)))) (q (q (q (w 0x6041ea89e301fa 0x33c403e842d1066 0xdac0348077170e 0x6ac31188510c3a) (w 0x231439b862b1042 0x189c425866f0dce 0x150c68a40fd805a 0xcbc2a485328613)) (q (w 0xb43d980fd116e 0x212c0d5861d10a6 0x3f631588210c4e 0x176c2eb83ef16d9) (w 0x312c16882bc86d7 0x1ca421943d59a22 0xa163128284885b 0x21243e183d1109d))) (q (q (w 0xa1614282bc87a3 0x6ec0fa82530481 0x2bfc5a38b1a8867 0x12b60ce85fc88cb) (w 0x15da27dc5f10b79 0xfbc0b045039a06 0x147e693887282c3 0x3162174c67505d1)) (q (w 0x140e100850318ce 0x4422d7c44f0d85 0x2a424545b789ae 0x231439b81211356) (w 0xccc22784348b7b 0xe4459a8c468b9b 0x179622786708723 0xa601480231179))))) (q (q (q (q (w 0x2f7a2fec2c90565 0xf1c1ce46138a76 0x183e22b860e8c43 0x26da312cc9f133d) (w 0x35ac03146318922 0xd8427385c880c7 0x109e306842689cf 0x55e1f880db02ad)) (q (w 0x6ec1428b210579 0x3a2078c00901e2 0x32c20dec1bb037a 0x184c120406380c6) (w 0x18362df853e87e3 0xfc2309c1bf18bd 0x32820fcc1f904a6 0x4743f943f18b7e))) (q (q (w 0x19d61b6877e8b7f 0x1bec13483ed0bb5 0x1dcc3b6876f12f6 0x85c0e685ad0b22) (w 0x2d6c1a78049002a 0x19bc4808c23046e 0x277c4b787b3116e 0x9a628c81d9071a)) (q (w 0x7ea1a7c3070f4d 0x188c42841fb8be6 0x57e0af8bbc87db 0x119a311c02d0db9) (w 0x14646b3466f9242 0x128c25286ae8d3b 0x21cc2d8824c894b 0x93641387c910ee)))) (q (q (q (w 0x21ba33cc6790a19 0x10dc1f787e108ae 0x3443ee46ab886a 0xd74010803e81a3) (w 0x1262010c4430216 0x36c4428435d8996 0x174e2e98d7c8d5b 0x211235dc4a10f5d)) (q (w 0x177442846c381c6 0x1b160388ce48bbb 0x15b2365c6f51319 0xf4a2b6c1ed06ee) (w 0x193c55a43d3805a 0x1ecc4da85670dba 0x13f2327c02d06e6 0x2240bc44fd805a))) (q (q (w 0x1ba656d88508dbb 0x215442681fb109d 0x75e01681d683f7 0x55a055c02d0155) (w 0xd5c42741578242 0x1c2e1298c4086af 0x214238cc0731aa9 0x9ec42844038806)) (q (w 0x181e303885084f7 0x14923b6c8d110a1 0x178c42845258b9e 0x17b62f688508bc7) (w 0x21422f3c5e710a1 0x173c14145e98bd2 0x1436016850c8507 0x18fa284c02d0a11)))))) (q (q (q (q (q (w 0xb4320463f805a 0x18ee016863a8c83 0x214231ec02d0c79 0x173c20443ff87fe) (w 0x101e20388508813 0x16e22f5c5eb10a1 0xb42d945b9805a 0x195e01686568b67)) (q (w 0x142a329c02d0ca5 0x173c316450b805a 0x177e2ef88508c5b 0x16ea140c28110a1) (w 0x173c4e545bb805a 0x148e2e785228ef3 0x2322390c02d0e41 0xb44f4477f805a))) (q (q (w 0x1ebe49a88508f37 0x1a8a3a9c5cf0ea5 0xb453146a3805a 0x1ec601687b08f9f) (w 0x279a3d9c02d0f65 0x102c42847d5805a 0x1dee016877a8817 0x2a5a3ebc5cf1549)) (q (w 0x173c4fc47e78b9e 0x1fde0168aba8fdb 0x22ca400c5cf14c9 0x173c5a74805805a) (w 0x1e4601687909033 0x2fa308c5cf0c21 0xb438a40bf8b9e 0x20f601688b88e2b)))) (q (q (q (w 0x2ad243bc5cf178d 0xb4458488b805a 0x225e2e78c46911f 0x2142448c5cf1121) (w 0x173c247489f9796 0x143e2e7850e891f 0x3192451c5cf15cd 0xb433648a58b9e)) (q (w 0x1bb601686ec8cdb 0x2732454c02d1351 0xb465548ab805a 0x22ce0168b5a9163) (w 0x163245cc02d11fd 0xb45bc458d805a 0x1ea601687a8917f 0x13ba460c02d19b9))) (q (q (w 0xb469044ef805a 0x23260168ca6918b 0x1b8a466c02d1a59 0x173c43c46e38b9e) (w 0x23462e78c0e90f3 0x2eda472c5cf1601 0xb44af48e9805a 0x13562e784d491d7)) (q (w 0x195237ec5cf0df9 0x173c6034655805a 0x23e60168cf891ef 0x134a1d0c5cf0741) (w 0xb436744d38b9e 0x1a3e016868e8d9f 0x1b4a47dcb9310a1 0xb46ae46d3805a))))) (q (q (q (q (w 0x10862e7842091ff 0x36d2481c02d1b11 0x3144284905805a 0x106e2e7841a818b) (w 0x2ac2366c5cf0d99 0x173c03749078b9e 0x24562e78b3e80df 0xb9a243c02d090d)) (q (w 0xf6c42842e7805a 0x4fe016813e87b7 0x58a0ecc02d03b1 0x173c1a24163805a) (w 0x11be2e7846e868b 0x19aa01dc5cf0075 0xb42cc466b805a 0x24660168d928b33))) (q (q (w 0x18e21dfc02d077d 0x173c05046398b9e 0x1cd601687348143 0x2a2a2a8c02d0aa1) (w 0xb439f491b8b9e 0x4ae016812a8e7f 0x1ce201ac03510a1 0xb43934739805a)) (q (w 0x19162e786448e4f 0x1cea3b3c5cf0ecd 0xb4107473b805a 0x1e560168794841f) (w 0x21421a1c5cf0685 0xb46cb45958b2a 0xb5601682d49243 0x1e0a2f0c02d0bc1)))) (q (q (q (w 0xb40f34783805a 0x1eb601687ac83cf 0x1d6a021c04310a1 0xb46d4475b805a) (w 0xe462e783909247 0x33d21dac3b510a1 0x173c00148518b9e 0x107e016841e8007)) (q (w 0x13722dec02d0b79 0xb413444dd805a 0xb6016815e84d3 0x136a0afc5cf1545) (w 0x34fc43d44db9136 0x212c09e88468b9f 0x26d4492c84d1137 0x24ae0ef89278f66))) (q (q (w 0x189c0468249117a 0x24b65df814b07da 0x29f43df82150f45 0x308c44d83eb148e) (w 0x2134429869b0a32 0xabc132884b108e 0x187408681831a9a 0x1cdc49681a30c4e)) (q (w 0x1ecc4da88b70b46 0x18ac41087b111c6 0x24b65df814b07da 0x2124497cd0f148d) (w 0x168c39b810d108e 0x2efc0a58c53125a 0x12a44d68a9a9267 0x223443a886b0ffa))))))) (q (q (q (q (q (q (w 0x314c007892d1266 0x8943a0861d021a 0x52c1f685a30e6e 0x1c3758bd1177e) (w 0x772375cbbf0296 0x8943d241dd8336 0x24b637589108ffb 0x195a375c6eb0019)) (q (w 0x248c62488d50afa 0x2c34250852306da 0x1f0c4238b410c4e 0x1a411287a50002) (w 0xbf407b81790112 0xbec00186eb017a 0x21344968b0f054e 0x248c100884c9247))) (q (q (w 0x4423492387da 0xfb415389590003 0x157c49686eb01ee 0x101400049239246) (w 0x3dc15383ed1246 0x3de301892d0dd6 0x353c48b808b06f1 0xf4207bc92d01ee)) (q (w 0xec21bcc2250e82 0xec6003808b0406 0x199c332859d183d 0x1ecc28c8c9287a3) (w 0x1bae0b1882a8b3b 0x1bda491c62919f9 0x9b4050492d8942 0x345441049339042)))) (q (q (q (w 0x209a49ac84b109a 0x248249bc82d0ce2 0x2fc1f6493b84da 0x15f432940bf8886) (w 0x250e25e834e927b 0x106624a84190fcd 0x194a4a2c1831a99 0x13062f989fb0982)) (q (w 0x2b444a4c7250f61 0x25563a0850c9297 0x2a7a4adcc1b0f51 0x113c429495f899a) (w 0x25e622786f692eb 0x132c25088531092 0x260645b87b292ff 0x25fe1f6897f1089))) (q (q (w 0x120a283c3b90a0d 0x199c11089838252 0x25fe6be859f12fe 0x261e5618221193d) (w 0x262644783b916dd 0x92c1298209103d 0x28cc3e484e70413 0x133c4c4887300da)) (q (w 0x132c4c389090cba 0x197630d859f0942 0x23242ec810d0939 0x2cd41cb883304da) (w 0x29343d889530be2 0x167c33382fd0aae 0x197455e897f19d6 0x197433382210b8e))))) (q (q (q (q (w 0x22ac426449d8b3e 0x23dc40f883304da 0xc4c17e8523175e 0x17664bf849d112e) (w 0x22ac32ecb15103d 0x87417e826d109a 0x8842cf85d90b8e 0x20cc4bf849d112e)) (q (w 0x25fc24e88970626 0x261c29b8576930f 0x88410e85d90b8e 0x167c4bf849d112e) (w 0x176618c8896893b 0x25fe0cf8313091d 0x261e18c859f1965 0x1b6621806d09c5))) (q (q (w 0x21d4439874d1319 0x1ecc44788e110ce 0x167c44f85230276 0xee430d84a10632) (w 0x310c4c3849d00da 0x1ab22ecc5d900db 0x8943a088490cd6 0x176433384a109c2)) (q (w 0x1b442983190b3e 0xc66071844a80db 0x13742e7c5cf1005 0x7d447345d9911e) (w 0x2746a5419b8336 0x2ca40ef8906813b 0x21341898519109a 0xa9c04e88471066)))) (q (q (q (w 0x1ecc4da8523033e 0x25fc419474d893a 0x24e44bb489f8b3e 0x1284434862f0c46) (w 0x20ec43f83130cce 0x167c44f809d0e9a 0x24ca04ec523093a 0xbf44ca86630be2)) (q (w 0x47424388c903be 0x12742cf82a7108e 0x1b43f9809d0a46 0x1d3630d8896813b) (w 0x270c2dfc5bf108d 0x274036874d05fa 0x20cc24e832d0d2a 0x167c04e861b12fe))) (q (q (w 0x1b46be898300db 0x212c10487c2813b 0x1b4094809d04b6 0x276678805480db) (w 0x136c302852d1b41 0x168c05589010e2e 0x207c2d58229065a 0x2e6403487c30796)) (q (w 0x15e41cc4209810a 0xecc0ef857d06da 0x1c5c2a082330b72 0x168c05589010eee) (w 0x22e4425832d044a 0x9401380691042 0x2e6440f85ab0452 0x82404287c30796)))))) (q (q (q (q (q (w 0x158c2bc884c8157 0x8cc2dc83b30afa 0x168c48087770e2e 0x16ac114832d044a) (w 0x2043e183cb103e 0x2ac006805900ae 0x26ca055c0691732 0x105c52d42098cbe)) (q (w 0x46c1db83c3077a 0xd0c1b9879d0c46 0x176c28b8b2d109a 0x442283ef0256) (w 0xbec3f982631696 0x2c004806905ae 0x1c5c05581430146 0x211c3d889530b46))) (q (q (w 0x1e742748c308237 0x168c38b806906e6 0x176c28b8b5e84b7 0x2d2c000884507de) (w 0x96c42682fb04c6 0x211c08d87b112a6 0x50c00580090b56 0x171446a40018156)) (q (w 0x1d743e740ab8942 0xfa420b888a8237 0x1c04628811a84b7 0x30540d0411b905e) (w 0x16c4447875485af 0xb2436443bd929e 0x35c4a5887110de 0x1b24154812a8787)))) (q (q (q (w 0x1fa41f7894b0be6 0xaa63ec87e10fd6 0x1e1220bc1471031 0x165c3e4449d811a) (w 0x35c4a5886689b7 0x165e3f18845104e 0x211c1f78a351091 0x171636c887a8b3f)) (q (w 0x50c05e823f016d 0x105c00687110c0b 0x1c0658781a08db3 0x18a40db81bf0db1) (w 0x1d0c1048c488db3 0x6000884e8e23 0xc9c3a9474d961a 0x213a3aac3810f42))) (q (q (w 0x1d5423e89b30156 0x1c443a6836d0ade 0x2bfc060843b04ae 0x105c3268143017a) (w 0x127400680690402 0x105c4898201117a 0x2ae36c86290c36 0x50c5878bdd0001)) (q (w 0x620b823b172a 0x1c542be83b917a9 0x211c3e1884d02c6 0xbdc13c800c8e23) (w 0x77c3884715861e 0x22403480010482 0xdb41eb40018c52 0x213c1e583b309ba))))) (q (q (q (q (w 0x11f43d988e10f86 0xf5c0e981a087af 0x25640af80c118e2 0x22442989110002) (w 0x105c3268069011a 0x62928629108a 0x115c33685d10861 0x35343ee86ef0732)) (q (w 0x229c392869f05ae 0xbbc0bc87b10192 0x18a430d8417061e 0x57e36c82490156) (w 0x183216bc3871149 0xa6c38a86630056 0xae292817905ee 0xf5e086814b0685))) (q (q (w 0x4341a1402b8056 0xa6c17b877d0863 0x57c16b802b0b4a 0x2ac0008247082e) (w 0x18a442286d90c36 0x640f861b10a6 0x1f740c1817b0779 0x74c00189590f36)) (q (w 0x24444298089033a 0x18a4422808b011a 0x9e40d082630a4a 0x208448882f7001a) (w 0x77c10086290c36 0x22c04680010482 0x23448882f88057 0x23a2015c02b0476)))) (q (q (q (w 0x301424c859707c6 0xc0bf817b02ce 0x244458782fb063a 0x23400086290c36) (w 0x3532045c02b0112 0x5bc31e8d31173e 0x2f5c69288a70a82 0x7ec3d887a70be6)) (q (w 0x186c42982fd10aa 0x22c100823b0c52 0x1c02015c0010056 0x8fc0db808d1222) (w 0x1fcc25987a68117 0xaa055c855108e 0x2d8c20d402b8116 0x52c389898515fe))) (q (q (w 0x1e9c25084b3108e 0xa5c42a88530fe6 0xde2045c2fd061a 0x30146ca852503a6) (w 0x5fc0be817b0342 0x214a045c08b063a 0x1274006415f83f6 0x80445e84f30c0a)) (q (w 0x6fc302800c82df 0xad42778826847f 0x1ec411288e30e82 0x5ec0c1818104c6) (w 0x51c5b482f30192 0x68c11f81ff122e 0x98c3be423f908a 0x2084475877f10de)))))))) (q (q (q (q (q (q (w 0xefc195853f0a82 0x3534602829b9296 0x5bc29288450cfa 0xbda16bc24903fe) (w 0x2ffc3bf826302ea 0x60c4228d4d0536 0x5d60b7852505ae 0x5d214dc3d702f1)) (q (w 0x5bc422829b0192 0x4015808b047e 0x207c314861b0003 0x22e45088548057) (w 0x2772029c4b300a5 0x3dc40f416f8ffa 0x8fe2bf859c82eb 0x168a14dc4cd17e5))) (q (q (w 0x34ec44c40ef81de 0x212426e885285af 0x22e045883285e7 0x22cc19687191685) (w 0xf0c664882686f3 0xbfc65442a98552 0x46408b88ab12f6 0x6940d4893b04da)) (q (w 0xef606b85fc8353 0x15721e1c3e512b1 0x286c1fd41dd83ba 0xf4c077840f015a) (w 0x112c022807b0666 0x17ac24c40ad88aa 0x2a345f443d78996 0x292a1f1c3250996)))) (q (q (q (w 0x39c1db43fb899e 0x322c3c08d4881cf 0x4940b844b38376 0xc3464644cf80ea) (w 0x157c0e281d88b2f 0x181651985c88bfb 0x176a1a1c3431089 0xbd2306c52f12a2)) (q (w 0x2140bc45298a52 0xecc48e8954810b 0x22f46ca81c28cdb 0x19f659082828387) (w 0x8046ca89bb0e01 0x1b6624886668d3f 0x9d2380c45f0ded 0x2b4c15a8c7b008a))) (q (q (w 0x9d635886e70dea 0x2c004817d0121 0x25ea048c0f50262 0x18ea03bc07d00ee) (w 0x1f62a4852f069a 0x1d4a098c13b14a5 0x5ec277413b94e6 0x11453786908e23)) (q (w 0xdd445484850916 0x1161f784530892 0xedc24580c70e59 0x216a063c37508c6) (w 0xf2426d44498a3e 0x19e2229c7350e7e 0xc1c3724463889e 0x32642524307897a))))) (q (q (q (q (w 0x1bdc34983c1099e 0xb2242c5a3100a 0x136e28084a5069a 0x1a7a033c13100cd) (w 0x2b4c37a8069021a 0x6846258bce8a03 0xefc1d488048a3f 0x1c4e07184548cf3)) (q (w 0x1c5641e82ad086d 0xef238cc5191111 0x297459443bd8356 0x2ec4386472d86e6) (w 0x607b80008e1b 0x3de41983c50fe5 0xf1641988c91041 0x126239ac6711129))) (q (q (w 0x8545c444038806 0x1d361b98b290ace 0x308a039c0730cd9 0x1744216466d9302) (w 0x35c16a877f0b46 0x19e422a42c98592 0x202c36287c285ab 0x2c9a216c84b109e)) (q (w 0x269c5e845d1810e 0x21c27a4679800e 0x90233cc679011a 0x290c20446c598ce) (w 0x34c0c487dc8813 0x202c22a80f70eab 0x1a4046862b108a 0x144c29481a08eff)))) (q (q (q (w 0x14a60dd84331aae 0x68402884610a05 0x14a4256846d174e 0x80412080870046) (w 0x2342230c1bb0efe 0x140c20484cb15ba 0xaf430f85230c56 0x14a425684610c52)) (q (w 0x1dfc100846d0482 0x2401180870cf2 0x71c14240238376 0x17cc62a41c7848e) (w 0x1b8c425885310aa 0x11b4100c2250f2e 0xa7c13f862b0c52 0xafc16882d3053a))) (q (q (w 0x240038bad038e 0xb344b442858376 0xb8c383830500ea 0x2e8442a85650fba) (w 0x1a5442288331016 0x214c2d18729065a 0x16a42ba836d0402 0xa5c0c684d504fe)) (q (w 0x18ac236826310a2 0x18a415e861f134e 0x9240ef800f050a 0x71c2568185050e) (w 0x2445e8007175a 0x8060dd8023048e 0xc8c1a0809f005d 0x71c256809f8e9e)))))) (q (q (q (q (q (w 0x91c0048007175a 0x22f431589a70c52 0xa1610081bb0046 0x1fdc41a8d5f0211) (w 0x217c63f86ab07de 0x1ac439487370656 0xcb42d1802f0eee 0x13842be8037044a)) (q (w 0x1d1433184a111da 0xa5c4228285031a 0x187c315846d10a2 0x6140ce824b057a) (w 0x1c5d681c7095a 0x80431482470012 0xde0dd8023117a 0x1cdc4198c010fe5))) (q (q (w 0x193409684e10b46 0x269c236809f09fe 0x18a401b862b108a 0x71c12384ad0402) (w 0x8c45e8007175a 0xba01bc0090376 0x13d204fc36706b2 0xc9404f816502f2)) (q (w 0x148c2e085d10646 0x22f423682470c52 0x27e0dd8023006e 0x67404f804116ed) (w 0x17440038bad038e 0x2401b862b0c52 0x27e0dd8023117a 0x174404f818309e9)))) (q (q (q (w 0x8c0dd8037117a 0x1c5d681c70262 0xdc23686290a46 0x6ec01188bd0012) (w 0x4262658a52813f 0x10642b88a91012d 0x369442940978a2a 0xaf41f282630256)) (q (w 0x6240c182d102a2 0xf641a0802f0082 0x17440ce8249012e 0x424315861f0c52) (w 0x1c5d681c7013e 0x6ec01188bd0012 0xe2020c03708da 0xb4446182bd0532))) (q (q (w 0x1ea441940978376 0x25c0c78179021a 0x1041d584cd0116 0x18ac04f87ed0212) (w 0x71c01b85d108da 0x1c45e8bad0012 0x6ec011824903be 0x202c4b3873c806f)) (q (w 0x1c1c09740419066 0x10204bc05d0666 0x3e4064832d0d62 0x6ec01188bd006e) (w 0xb8c02582e48047 0x10633f884c806f 0x58a04fc259109d 0x9a42ce412f8afe))))) (q (w 0x54622383748263 0x39a0b2c1a31079 0x80c67640e78666 0x80629585d6838f) (w 0x1241f5845d0d21 0x13b4284850b0712 0x1cdc3a381710a7a 0x123c4a90d26))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5030609566527761580877169369702446),(1,950359589014364275),(2,220453289410566),(16,4381532852081048213366829793575056),(17,1058469619772547207),(20,1058448728514551943),(21,69823362131476081516896302),(22,58829979648070),(24,1288129554824814606),(26,68312389427989571186147442),(27,1414163272303001611),(28,65289410679054060817121415),(29,9187428918740993122419),(30,100953940049995807582715918),(32,128655343083563),(33,129207314276466),(34,57495885442121480643095490468843241478),(40,1139534413333717165),(41,104576695600647841765367834),(42,1053968771273375758),(45,96768768565387),(46,12618090917005437362198),(48,1117019163707097185),(49,1139543212648005808),(50,2515296122368783587787465577086982),(51,1139543212648317146),(54,139104395567159),(55,9335137998014946975859),(57,3579064711052293169169),(59,213858165866511),(62,113652235457531251960594505),(65,1058442681200550027),(66,716157013214765191),(69,138550948626493),(72,824254399992012947),(75,56826829551951517878063400108383453199),(76,1058448727910498350),(78,8634112174271495274543),(79,97318524297328),(80,1053968764427460658),(85,9298140883638408863804),(86,4206321569051258904598),(89,12618117929806504124441),(91,6936818032266620067982),(92,12322888959833321889823),(94,103366643761299),(95,8154433776309922652310),(97,132506252378321),(98,842273747041992818),(99,31608697295080418924138855075098418329493780447238),(104,83566574952471),(115,56630687907854),(116,1035928528602734689),(119,47834259308566),(120,626464157661498782072014315655),(121,65289927264466360981422215),(123,102265050619918),(126,1761327),(129,76473450434699150415782092),(131,3099395317540793450536),(132,9335137998014946959541),(135,1841989291971141638),(136,990912328102273181),(141,4192877687674215211631825992392432482469347382),(148,1892466),(149,63779392602162),(150,139102986379445),(151,563012083009675306),(152,307043890308155370335036063782),(153,104580717184511244448808986),(157,76473708666594335116320883),(158,13355960682153648021546),(159,4612203991214515216415),(168,240187873967672305668554113030),(169,981871590655615111),(170,981886983818403975),(171,104584702257691367991140371),(174,851282596235452572),(175,9298276037814301646908),(176,284753715345052498620337020950),(177,59380809293866),(178,752164366870962246),(182,1585335794821455960),(183,563012083009683516),(184,157232243359758),(185,157232243326990),(186,118210050646062),(187,1085494517749383337),(204,222104838832168),(205,8486344547104082747565),(211,13208413748962376736809),(212,34760565182894980355907613),(222,824254950284402785),(224,467997858884264306003884032134),(225,71032878246906568029356166),(226,128658296430691),(227,1062978719373975691),(228,1612345298024603689),(231,8634112154473641828406),(233,8892371099301103132841),(235,3154370586),(236,58830449360938),(238,623996742093032377855052742828),(243,463903200903553035),(248,32038452888361113923944458),(249,14905446625006609326090),(251,1085463729074856075),(252,1085496718316134573),(253,9298240005711164497980),(256,111829918476949987696984103),(259,76473450479738993033724076),(260,76473302833720013427794067),(263,981870490338205784),(271,1116980126815584272),(273,9335110967619747274927),(274,413),(276,131951059410991),(278,6494001589552519897103),(279,1139540460647653546),(280,1892438),(286,136904298930380),(287,4612203994514123972650),(289,792729752825872427),(290,12323506031598225203214),(291,583944648542483942448531210623009882783750),(294,594280740356571452454466150447),(296,4132304886632685076520),(301,517967839459205205),(308,2515303550009019421672902249234470),(309,11437373171306787553299),(313,9335137998015013806255),(314,8782565635006407006921443971874822),(317,102816485367922),(319,1139544861244612796),(320,102816350888050),(321,819754100241612915),(324,1117024664016584792),(326,11437499272096353927190),(330,102816753819818),(333,1013430326775996573),(340,5111781306087595994025131221123159),(344,76171219020335034714685615),(347,842273747042099354),(348,8670951602178875580575),(349,824250551701291150),(356,4464630028179209642009),(359,2103172047373022330904),(362,436897548205285398),(363,9298276029016866521177),(368,15090724712026491559950),(371,264937304471315608136696676370),(372,68725987041360),(377,136354474942544),(384,14020088512500382261301),(387,37783396492990288788676637),(388,886401642377635721902182293551),(396,47832447049754),(400,220457719136328),(406,432),(408,96768432914478),(410,183632065593358),(412,34759827421229969580310534),(415,8560329705973458714759),(417,1053962173934362650),(418,856725237389422654143160631322),(419,856725237389530740534217719834),(423,4612231017210392829981),(427,13208949747138566045766),(429,132506990485703),(430,1139534415481421978),(431,100065759387671),(432,132506990485680),(433,1837521980254511180),(434,224307956056145),(437,916151799441142539984130727986),(439,1013409982387511319),(444,8486322008206633984042),(451,1085466478122492076),(456,626472622171607629909111996531),(458,132503232192558),(460,1053969871657287846),(462,68725986951197),(463,1414190210337841178),(464,1067473522573025395),(465,4464512927989814886425),(466,15100747806),(469,123709890977992),(471,183623811153990),(472,8671005642625087955083),(473,183623811153934),(474,71031291772857637833588850),(475,183623408467982),(478,93696215596118192817561625),(479,48384350666774),(481,1053962719663833171),(482,837769593967050778),(488,9335137989766931775669),(489,56630755123222),(490,3793263735438554786575352534868118),(491,9335065931621728469106),(493,1053962719663906930),(495,1630361895557537869),(497,9335137998014946959561),(499,287),(502,1761394),(504,72846525437937515333279914),(509,626472924366164547869290889416),(511,120410819158130),(513,990912328974418034),(515,120410684416114),(516,72543851175597248313688179),(517,1139540462795399282),(523,6899902034917492613235),(524,8117553800061971415155),(525,70730241085215083955568755),(527,6510280721),(528,9335169526510873321587),(529,563016481593196636),(531,75263749811297729922900116),(534,12323506031602990973015),(536,1053962169974939735),(537,8892172917275381571719),(538,1540279456911376406),(539,1540278906820018198),(541,139100906021032),(544,93469629595694),(548,8486511197880870289497),(549,2080587798),(553,623989487541639186445048225879),(554,2080555022),(557,614091105974079552172769075408),(561,1585333595798167632),(562,76170997447705630625464474),(563,416),(564,8486322015906839584791),(566,1499250),(567,71031291804385585078034547),(568,933942),(569,136903761952921),(570,86446460955412531392208922),(571,130307833176253),(573,132503030833198),(575,13651153631026661310514),(577,9335169526511208628397),(578,3579078226247946592279),(579,517946396431958042),(580,1558296054712582170),(581,1558295504352788506),(582,28723617905),(583,9335169523759611019379),(587,1085494515534741673),(590,1040427732599824519),(594,1747449987975569480),(598,131953543487632),(599,1053962721878720659),(600,1139543212648169641),(601,71032730817071915745009831),(605,1837521980522823709),(608,63140865400600210088290008187105935388),(610,136905037275306),(615,157236269932555),(616,986399382491603098),(617,9335169526510470668403),(618,8670987648570161209459),(620,1139513522008613021),(621,14315155339691296514137),(622,66526963753040),(623,13429788193594314203180),(625,139103053611165),(626,76473450484245341574242449),(627,1139543212715114672),(628,1504264404458881038),(631,106394770402078996147478615),(632,1585333595798208585),(633,1058449279075737739),(634,119859250970768),(635,1504242962169978911),(636,91277847448039477437923375),(637,9039449585005080797240),(638,2080587793),(640,86446866914429972905386015),(641,9298240006267967332527),(642,76170591763467142023053466),(643,941318849084227671),(644,193520556802136),(645,193520556802128),(646,193520556769360),(647,75264192573692292235722867),(649,72844680538322124993282214),(653,3911169165217732329512),(654,117581244339748101895807014),(655,9334894775044209459368),(657,15436898419),(658,15705333875),(670,12765561280205473407007),(679,1010267275345448851108805279782),(680,111230030553349177599197214),(682,8634112177563386011744),(686,623996742093032377854448730280),(690,126458199097358),(694,1630361895557357579),(710,7707625169460437423097580949741640),(711,61147003124512628533347499552801423432),(714,9334894770645156020338),(715,842272646657949843),(716,8080367511959618904086),(718,517973337956999210),(719,103371422700243762840789017),(720,12618554848791562485782),(721,428),(722,9335151511563211866284),(723,129665780637790831972638742),(727,12987070844371909402653),(728,131956428898385),(729,1657386792527921232),(730,13577348635934797389872),(731,1139531115805499549),(732,1657386792527724592),(733,1657386792259289136),(734,50032745373715),(735,119857236893723),(738,9298276029017134923869),(742,12618117938603604238358),(743,9150593986733705986141),(744,1085463728604979335),(745,136895842115635),(748,74961665939322517894914128),(750,16443531378),(751,16443400306),(752,50031738740750),(753,134705409581170),(754,66528037576791),(755,15235440754),(756,15235178610),(757,14161436786),(758,124808731189362),(759,3800421137435416846353),(766,1035891143395065898),(768,921139219441970303187357696050),(769,1761334),(770,1085497266796888209),(771,139104664068210),(772,819734300642762767),(774,61484056442545548688442607980019204146),(775,12618117929805699014681),(776,9150688572223633391731),(777,8671010148973494280327),(778,1058470170803527819),(779,1288077324264357913),(780,12618009843414642122777),(784,68727060832285),(785,58830046847058),(786,76473561187229983072297136),(790,1117019165787865203),(792,9335115471219240378523),(795,10589548074587539562552),(796,111834272426527470155358258),(797,1693419988130267224),(798,1693419988130267192),(799,1693419988130136120),(800,1693419987324829752),(801,8080525187430506422427),(802,9334894774494520754291),(804,8892344070006086434985),(807,4612203991214985011282),(808,1139531116342124698),(809,1711436585663037500),(810,16107626593),(811,1711436585126035516),(812,113643491678320666228826199),(814,1049465718582886446),(821,1585333595798208599),(822,517972787999858726),(823,347),(824,7584096344),(825,1121528812326477993),(826,7505387883296789250697935456788507),(827,544997684231733304),(829,11678236694),(830,9335043393282626437235),(832,216055242899462),(833,218254266155014),(834,213308745809960),(835,222652312666118),(836,224851335921670),(837,1842038771873669164),(838,1914056233065988110),(839,1080943082385825830),(840,3099395317538511470598),(841,3514655),(842,3547451),(843,851248505401106459),(845,1558374128561045530),(846,109412398879118454434881627),(847,1058448728514576526),(848,108203325485551235583762519),(849,66528238829624),(850,1116971880478400527),(851,3383583),(852,1139531114798792861),(854,933974),(855,213310893555784),(856,3547423),(857,1085496717980688557),(858,6774587279018832520536410773061702),(859,220455571390504),(860,216059672625224),(861,8458391237142673787398800298926106),(862,986391133402873998),(864,3186987),(865,117651435413527),(866,76171182131347187582714022),(867,3350827),(868,563016481593032760),(869,1288166386316861466),(870,6936818046562150465651),(871,463901001343385614),(872,2744623),(873,50583642456090),(874,113643639274792352479641625),(875,17531416866987303042629638),(876,9335115471219240435867),(877,1053962721878532243),(878,788217356300238993),(879,309521584070549423609117614102),(880,563003285842837578),(882,37783396492990289057349692),(883,3547447),(884,842266599142613106),(885,8633895941007986835498),(886,32989308665882),(887,1116992773346967574),(888,13208332681418425950255),(890,1288077325875011610),(891,6510313560),(892,1053963273782313164),(893,218258695880776),(894,1053968764359983142),(895,3318109),(896,66526963793945),(897,224306009833544),(899,12618090908207934595091),(901,1085496714558021798),(902,8670987630975357657242),(903,788217356300263559),(904,871585959133844652189983449175),(905,47832447049742),(906,6936868843000473018281953585455155),(907,3514703),(908,8855491060922825105507),(909,3187027),(912,3579064714900986707990),(913,12618036865013211652127),(914,3449175),(915,14020088509751536082989),(916,3514711),(918,901329760961728956335557140556),(919,183632469254214),(920,68725987041368),(921,74962293182675219765354664),(922,1135039055814991960),(923,3514715),(924,508963388580306958),(925,8634112174271494750222),(927,1134992877668802648),(929,8670987648018593210537),(930,1139531664017686696),(931,3514721),(932,986403780672577675),(934,7342497225312351914061631659786246),(936,86871284777103),(937,9335169523761758765171),(938,1013396233659867159),(941,6510313489),(944,1135037413930541228),(945,3449191),(946,1540287703315832914),(947,8080637785666051260531),(948,826975986208353579167042306118),(949,103371643899066700337438802),(950,842271545871089778),(953,37480832969660159670714408),(954,623996742093032377856395141320),(956,1103499570611110003),(957,940939013525403965817992208413),(958,986391685037965471),(961,1837662170403053656),(963,103367400738063147178860569),(966,13577920662914648899632),(968,7626493056676983223126425174900808),(969,13577920662914649423920),(970,819734302857355290),(972,13356005721448725102666),(973,544983387359035417),(974,1504261105521393678),(977,36573880323514957748928556),(979,563016481593065532),(980,32989308600346),(981,563012083009781840),(982,481918149437284378),(983,1139540463198052466),(984,420),(985,424),(986,103367400792108542871396383),(987,8633918497494601515146),(990,9335137998015349252265),(991,128657491066978),(999,931039717331005828323848421448),(1002,32438948806682),(1003,70730278001254219290083443),(1007,1099002567986659442),(1011,8117553798412569755763),(1014,8670983144970533838963),(1019,517970588104065111),(1020,9150593952648576835612),(1023,8855419025868774957083),(1024,9335169523761758806131),(1026,6510280784),(1027,963870386419859479),(1036,6899902034917157068915),(1041,2951812344557387202574),(1054,517972787932479526),(1055,121510666264714),(1056,9150593969141251276858),(1072,8053997654),(1083,56826413437437135541125235),(1084,623996741465770981068261556284),(1089,76171219020328988810018988),(1093,63779392733266),(1095,6510313552),(1096,9298239943588489093232),(1099,9335169526508390031475),(1101,13356478657134496407594),(1102,12322934004627232448586),(1105,626472622134709627167352127603),(1108,50032745693198),(1109,481918149437308975),(1110,13909362977973501091862),(1111,27506272503542194532073478),(1112,53332421509149),(1114,136901614207129),(1115,3481959),(1116,463901001410535438),(1117,544999334170386520),(1119,3154370582),(1120,53332153016342),(1121,123709622419609),(1122,12987624804171660402780),(1123,1504255606821888014),(1124,517946946456313882),(1125,13577366650333038387277),(1126,37481165033591828967596120),(1127,11142315338119512449038),(1129,10537345120),(1130,121504357154906),(1131,1139543212648366288),(1132,1139543212648317130),(1133,183632468197446),(1134,1139513522008596634),(1135,132502963167313),(1136,3481935),(1137,3449143),(1138,626472622171535567917967384691),(1139,8486322025807343861928),(1140,106394770402113081545195617),(1141,66527433523256),(1142,139103322218696),(1143,3481903),(1144,9298244509318241820880),(1145,120407194820742),(1146,15099740188),(1147,626472622171607639805522198643),(1148,50031738740758),(1149,6936818041063652671602),(1150,3209985700644520189978),(1151,8634058098082430205982),(1152,3547439),(1153,193520556793933),(1154,517964540790104090),(1155,6936818044912748806259),(1156,139103053766856),(1157,9150593984536427307062),(1158,134702725243050),(1159,842269349062525062),(1162,1103481976277581939),(1163,842269348257251467),(1164,17044175241230),(1165,6899902032168378056819),(1167,2892111),(1168,481917599077490714),(1169,8523377664426363838487),(1170,13356496678136987934762),(1171,1053968771272564778),(1172,2744607),(1173,1053968771273023603),(1174,14831853656),(1175,104580126879701933228777498),(1176,157240766185486),(1177,8634112154473709068347),(1178,108207494967663784778072111),(1179,1080987068085764150),(1181,4243233054552609906714),(1182,1711498158918238268),(1183,13208413754460270542886),(1184,8633787858466026315806),(1185,4612231017210728374301),(1186,1117016414861123641),(1187,8265123215508995563547),(1188,343),(1190,132505715417264),(1191,1135030266030686301),(1193,3449203),(1195,9298244509318241452204),(1196,1053962723422060682),(1197,8707921659758041849882),(1198,8486484158686758821927),(1199,1013430323218956363),(1200,118208171532426),(1201,102816753819802),(1202,563012083009323025),(1203,1288061931101593622),(1204,1918659564040838266886),(1205,32340684347767820887670790),(1206,9298275992726473170974),(1207,3416435),(1208,8634062633022300250250),(1209,11142315338119445266446),(1210,136345952133207),(1212,66526963794007),(1213,213856219643910),(1214,13651153631026661179442),(1218,990912328639144095),(1221,129207784136843),(1222,2039894),(1223,8892393616199057277072),(1224,129207784038539),(1226,1139543212648317098),(1227,1139539913509396685),(1230,193521630584924),(1231,1139544862318485724),(1233,2040035),(1235,1859767),(1238,193522167455817),(1241,990912328639144083),(1242,3481963),(1243,139104060407989),(1245,842269349196808334),(1250,3416427),(1251,66526963794000),(1252,8080642289266014240910),(1257,986391134678106271),(1258,8855491084563197567006),(1259,186372858675272),(1260,1612416766616289350),(1270,10551947485560401289245),(1273,13208413754460270772294),(1277,14020088512500852293692),(1278,891425031574052344718489616454),(1279,11437373169657520209951),(1280,12617969311018801094687),(1283,4169446095848346984465),(1285,157232243359761),(1288,9298244509318241714380),(1289,9335151511563212128460),(1291,15090724729618677481482),(1293,186368428949510),(1296,916142128071627735384957280306),(1299,4243161010154053894150),(1303,129207784521837),(1306,12618009843415447429145),(1307,792729753094414482),(1308,1085468127255666827),(1311,200666509836360),(1315,1558304301117038618),(1316,13577366650333239771233),(1318,9335174027361318961352),(1321,1139543212648267957),(1327,2454453841690544221455374980022299),(1328,25390246441282633329664010),(1334,9335137999114123043026),(1335,183624683593798),(1336,846853145309220565352855535686),(1337,15906463915),(1339,37480131907821365445066780),(1340,1085496717980950733),(1341,56831271429371022594851252093598662687),(1342,1630361895557636173),(1343,76473192009122789901680778),(1346,132506990739537),(1358,9298244509318174744777),(1359,120960977158219),(1371,11437499272096421175318),(1372,9335137998015416770772),(1375,130306826453197),(1380,921139219441970303187357958226),(1382,1121523865061097589),(1383,76473708738656327737770163),(1385,1288077325875011598),(1388,10551947485560669921311),(1391,12322888965331752198158),(1392,842273747041992855),(1396,9298280541963685331113),(1397,12618090910408166268998),(1399,9298240005718076661856),(1405,6936818045462168944774),(1406,648596970684858415),(1407,1058448728716075162),(1409,1035907085978312785),(1410,1058448728715944075),(1412,1842004685268148230),(1413,1824007878944710662),(1414,986403780672577695),(1415,102816485294234),(1417,1139531114798727325),(1419,792729753027223687),(1420,1085463728873414798),(1421,1058449279075868826),(1424,139102986346675),(1425,120960977551507),(1426,8633913992795529773222),(1427,1085463728604979342),(1428,1630361895557619754),(1430,1058470171877130378),(1433,1040428282691272873),(1436,96218677100583),(1437,1139531116342476954),(1440,990912328974688403),(1443,1135011021960085660),(1444,1135011021960126620),(1445,98416425255046),(1448,1135039063399309484),(1449,13651113095330943262802),(1451,1612416766616289318),(1454,11437499272096421175334),(1457,986404327542382734),(1459,129205167022126),(1460,963870386017198219),(1463,1121528814205796553),(1464,129207784546474),(1466,1504258906229702670),(1469,138553095626840),(1475,10603585551),(1476,17531121683048928624328710),(1477,711653962940539014),(1480,1035914781552861214),(1483,842260551761551502),(1485,12281716825),(1486,986399381686542483),(1488,15436791879),(1490,123159598211216),(1491,101716571013289),(1493,8634062613231090950282),(1495,9335169526511208620205),(1498,11585118260681968443421),(1512,8670987648018593210506),(1513,933959),(1516,96768768532615),(1524,1085491220020134100),(1525,1139544862318485692),(1527,1053962170175938590),(1530,13355929156955920621615),(1531,9298140884736309698590),(1533,139104060145757),(1534,12322888965331752443921),(1538,1117015867252736089),(1540,136345415245849),(1545,7895918098815776399390),(1547,968361341395034254),(1554,1134986279256858705),(1556,9664471121),(1557,96768767614991),(1559,569507430690109528331179393158),(1561,123157584019542),(1562,100615985488010),(1563,9664602193),(1564,114852565094406981922807837),(1565,9298240006267967209642),(1566,1062978719843835950),(1573,842273747646120104),(1575,8634089657373004750986),(1576,9150404784419448447030),(1578,13872496542763753201720),(1579,500184299868763656465291255862),(1581,1058466323049701515),(1582,8080516178031825715357),(1589,120410617364555),(1590,13208413754460270772262),(1591,8080516174183870578843),(1592,1139513522210095258),(1593,846779546028318867),(1594,1008926170479853643),(1601,1085463728873529489),(1602,792729753027199111),(1604,1837537373954220104),(1605,1058470171944280203),(1608,12322934004627232448526),(1610,1085496717511073962),(1612,1751930493697449994),(1615,9335137990317962666160),(1616,8597218666330316988586),(1618,103371644061172647422779414),(1622,11437526291494759424041),(1623,111225787635561995961163824),(1624,1139543212648169648),(1628,129206173704365),(1629,111829881547431942942285874),(1630,100954603745421208274419759),(1631,1085497268072161425),(1632,193528878473313),(1637,1288077325875011601),(1640,9298001285247925452954),(1641,12987624852548561412188),(1642,96768164479022),(1643,3288653839),(1644,13208332681419566800943),(1648,9150233632238566301712),(1650,12322934004626560786446),(1651,981863890114265169),(1652,824254950418817166),(1653,1139543211641364653),(1655,16106922065),(1656,9664061455),(1662,8043744286519219970071),(1664,134702188298408),(1667,64684246680382504472526987),(1668,9298244509318241558704),(1669,986403780672307293),(1671,119857237205085),(1672,98967926169768),(1675,11437733490063571353655),(1677,1058466322579603590),(1679,1139514621117661341),(1681,9298275989428407902297),(1682,9298244509318174343337),(1687,1080950778497736734),(1688,138548934877277),(1691,842273747645841542),(1694,9298212923639857995875),(1696,8633913992243559088167),(1697,100613434908761),(1698,6936818045460759527558),(1702,136351656902713),(1706,8486322008206566809616),(1707,1085468127255675049),(1708,9150670557278186627245),(1709,76473450479738993235148974),(1712,132503029792784),(1713,76473708761182573486997692),(1714,1080983763846643793),(1717,1139543212648112304),(1721,1085463728806281351),(1722,1121528814205796521),(1725,96766553079847),(1726,2039922),(1734,1288061931101593614),(1735,28110587807869520008265734),(1738,1058448728514699406),(1740,15100796952),(1745,12618608891985211834390),(1746,138546586230899),(1758,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92618b84e307a1 0x223a142c1210d11 0x1c5c1dd83b30716 0x9740bb42978b46) (w 0x32e065868682ef 0xa7603d8337076d 0x20ca14fc0ab10a5 0x1292166c847024e)) (q (w 0xecc00a834d12f6 0x133c0908481075e 0x121422c86ae85a3 0x168c34984cf1932) (w 0x32b428d85d685a7 0xcae04588c885cb 0xd0612585c90451 0x207a1a6cc83103d))) (q (q (w 0x1dc342435984b2 0x1a0c384837a80ef 0xdd6169844a86cf 0x2c221bdc10d0b31) (w 0x350415a438b80f6 0xcb422a86e700d2 0x201446f88ea87a3 0x4c00a883c87b3)) (q (w 0x12c02681d88027 0x7d60fa881e88c3 0x1122219c433103d 0x26ec40f44858666) (w 0x138e28b89d889c3 0xad2276cd95103d 0x146e0d58cd90ba6 0x20a2294c5410aa1)))) (q (q (q (w 0x2212295c8250fee 0x140440f4551815a 0x15d634f881e8a03 0x21ca2d4c46102e1) (w 0x203a2e0c3d305aa 0x174e40688130fee 0x12d41e089d714e1 0x201439288e114de)) (q (w 0x19e63d887b30dee 0xefe2e08b91077d 0x1ec406b87251949 0x19cc40f452b8a56) (w 0x5c402680e68b83 0xf043b2833900ea 0x1ac439288e114de 0x1ecc37b880501c2))) (q (q (w 0xccc1e9832d0f62 0x1d409189188ce7 0xb1c0d886bf0d02 0x1b9c1368ab7056a) (w 0x4e42cb41b1865a 0xa36071828c8b2f 0xf1c1998a6f14f5 0x332c3e5467f933a)) (q (w 0x113435a46819052 0x1fdc6734683888e 0x66e129819a8d3f 0x2dd2129c6711101) (w 0x29bc383837714c2 0xccc44e83c70cfe 0xf3c4024377933a 0x94e3398252879f))))) (q (q (q (q (w 0x207440a83ef0c9d 0x1aae4068941101e 0x1ad6423813f1099 0x1afe415813f1049) (w 0xd1a371c90b126d 0x113c46643478dea 0x181612c86048e0f 0x1222384c0e3117d)) (q (w 0x1a92244c88f074e 0x97a352c069164e 0x2fac2728611033a 0x13962c9889700c6) (w 0x25ea308cc9909b5 0x20ac35783730b7a 0x1c962d18693099e 0x1a1239ec0e30d59))) (q (q (w 0x38c118474f9932 0x23e431488210eff 0x142a3c0c833108e 0x2cea1ddc3bb0972) (w 0x35ac1948625083a 0x294a285c4d300c6 0xeec1b146259212 0x112c03d87411612)) (q (w 0x1e1622a82d5044a 0x211422780e305a9 0x214c31488210c4e 0x1d5419d42d59092) (w 0xd2c00c8b090e0a 0x126c1b683b309ee 0x168c08684cd0e2e 0x2e1c45f81d701ee)))) (q (q (q (w 0xb543c0852702d2 0x22c4fd42d59066 0x128426684cb11aa 0x6c219dc4ff08fa) (w 0x112c22a811f00f6 0x2084313884501c6 0x20cc29382d50c52 0x1e120d8c12910a6)) (q (w 0x19ac66942d581c6 0x13de1b187828697 0x26b438184590f05 0x1d464c47058776) (w 0x29dc3578d8d12ce 0x46c1a9863a8eab 0x5ce06f81728237 0x112a1a9c37b0895))) (q (q (w 0x1a221bdc4550716 0xdee1bd80df01b2 0x1f0a1c5c0d10ddd 0x282c3ee8781831a) (w 0xe2e1c588208f07 0x16f42b3807b00c9 0x14f41c985e11652 0x90c40f47858ace)) (q (w 0x1836319860c8487 0x163a33ac3e50ce9 0x1e863bb845908ba 0x26744d684590b1d) (w 0x21123f5c3c70ce2 0x11742c646738ce6 0x129c174873108b2 0x15a22c6c2250f4a)))))) (q (q (q (q (q (w 0x20fa3fec1e50b0e 0x164c6b1866707c6 0x230c08542038406 0x132c08186f8901b) (w 0x16042d9410389a6 0x120c18d483587be 0xf8c0848d6302ba 0xc6e3ad87c282bb)) (q (w 0x18c333809f0942 0x347a04fc5930b56 0x44c28587f304ae 0xbf43d4810d059a) (w 0x26546ac81df013e 0x6c4419852311ee 0x18ac30b8844813f 0x1dca1f1c59d05be))) (q (q (w 0x1c0453e83e30432 0x214c41987dd1a9a 0x119c4e285a30d26 0x212c3d887630392) (w 0xb3a1f1c28f0362 0xb7c109844b0e9e 0x7242b3859d009e 0xb3e14787b10ec6)) (q (w 0x1dcc1ef8393138d 0xf8c08082cf0432 0x27144298833051e 0x1ec43b181c908ce) (w 0x19ca080c1b11096 0xb321f1c84b0c56 0x120e2fe810d153e 0x1f746a6845f07c5)))) (q (q (q (w 0x24ca30bc8530362 0x19ac31a88450c56 0x8943a088330dee 0x43424d82cc8ce7) (w 0xf1407880e88e9f 0xdb433984a10e9e 0x20cc5fa8567103e 0x71415f8467138a)) (q (w 0x120c1cf40f1909a 0x282241c833042a 0x120c3b985f704ce 0x3c433984a114fa) (w 0x21340e481010c2e 0x214c419809f038a 0x1d8c2d588551096 0x271419686950f62))) (q (q (w 0x142a078c1b108ce 0x4341668109070e 0x77c10182fd0f52 0x23dc4ca8d5911b2) (w 0x40641981b10a46 0x112c0cc80cf0195 0xb3c02782df0426 0x1d8c0e485670b3a)) (q (w 0x199a065c28f0f62 0xe3429e80cf91aa 0x15f410c87730726 0x215417e828f0196) (w 0x119c4e285a30e6e 0x4263d887630392 0x80e16684cb0e9d 0x1bb4053826705cd))))) (q (q (q (q (w 0x19d41ae428f8896 0x80e08682cd0406 0x21340e48109051e 0x3c44248101038a) (w 0x16ac42a884b1066 0x27143d889530ec6 0x2122078c1b108ce 0x190204fc09f0202)) (q (w 0x69c2a588211a86 0x17dc05486870332 0x5c405085db0022 0xb7c10982db0896) (w 0x20cc2b3859d009e 0x1a4c11287971096 0x1ec44a987630b46 0x21340e28467138a))) (q (q (w 0x137c22c8a3e8203 0x223c37b83df06a2 0x15f410c8bfb0213 0x21542d582fd0202) (w 0x21340e28467138a 0x208464c8ab68203 0x116442286af0c56 0x1bdc33583df06a2)) (q (w 0x238c1128741111e 0x159c02788330f62 0x212c2ce8467138a 0xf145cd83e2809f) (w 0xdb402784a10e9e 0x71423389c50ace 0x135c3f9404f909a 0xe7c24182cd0226)))) (q (q (q (w 0x10343a942cf9066 0x20cc09381130986 0x19216fc4a110aa 0x1bb40b8801104e2) (w 0x1bfc16f844b0f52 0x42453e85910ee2 0x404027857d059e 0x1a4c2d588531066)) (q (w 0x271419686950b46 0x6c40e280f108ce 0x13e42a809f109a 0x2842f8827f0f7d) (w 0x714425859d05b6 0x2152032c2fd109a 0x158c44d40cf819e 0x15f4067847d0f0a))) (q (q (w 0x16ac41982fd00ca 0x119c4e285a30e6e 0x27c42681b1038a 0x196027884910aa) (w 0x1ec44a982031065 0x19b2078c467138a 0x77c034854b1672 0x1ea40b8828f103e)) (q (w 0x212403280f10f5a 0x27c0e2884d009e 0x214c41985a30d26 0x13e42a81b11096) (w 0x2122032c4a30df5 0x212c429884f0fd6 0x13c11287770e82 0x3da04fc55f0362))))))) (q (q (q (q (q (q (w 0xf2c1d487c30316 0x3c604f804f109e 0x1a4c0b880690459 0x3de0d1824b0b46) (w 0x44c3f9818b186d 0x16cc078893f01ee 0x213c2a188330b6a 0x8943bb884b10a6)) (q (w 0x6c402787b10ec6 0x10743a940f1813e 0xb341ae84cb0cc2 0xd2451340f7821a) (w 0x128447686d30a7a 0x1cdc42a80cf0cce 0x4062be84ff0b46 0xbf43d481df0aed))) (q (q (w 0x112c0b880110202 0x27c078857d01ee 0x1a4c42a88330a46 0x1d3a04fc1b10b46) (w 0x1fcc26b86510cea 0x20cc08682cd0226 0x119c4e287b112a6 0x26b4169860281e3)) (q (w 0x20d411287411742 0x1ddc23389c5109a 0x212c2a181c5044a 0x11643aa882081ef) (w 0x19c44ce89ad0c56 0x1d0407b88331742 0x1ddc23389c5106a 0x213c2a18357044a)))) (q (q (q (w 0x112c3d887631096 0x21540e2884d01e2 0x90a07bc5a30d26 0x16d45fa859d0496) (w 0x18ac06887248203 0xcbc523818d0822 0x1cdc5d084f50d36 0x5a423389c5106a)) (q (w 0x14c400d82250eee 0x1ec43b1884b0a86 0x2134078844b0b46 0x18f200dc847038a) (w 0xbf42f8828f0392 0x11f426580cf0cc2 0x2124080857d0036 0x3c40b8806901ee))) (q (q (w 0x21341ab85310346 0x1d8c4e2809f038a 0x150c3bb87970d26 0x8942d187b108ce) (w 0x20cc42a804f109e 0x6e0d8884b10a6 0x194c25082dd1441 0x13e08685f30846)) (q (w 0xdec00780611041 0x48c08f87050d12 0x1d0400d88531066 0x180a04fc1b1044a) (w 0x211464480cf8d16 0x18f431d844f08ba 0x12e425a83050f46 0x20cc21186530602))))) (q (q (q (q (w 0x8943d287970be6 0x406138868881ef 0x77c3ea870500ea 0x4407b857d0aee) (w 0x148c04f844b02e2 0x214c00d884b1066 0x168c34982250e82 0xee422d409f8362)) (q (w 0x2cc03888450766 0x1f0c1b683e50fba 0x126c24c81890afa 0xcec3f9804f0316) (w 0x20cc08682cd0226 0x1c5c11287a510a6 0x1ec44a985a30e52 0x22c49e40718362))) (q (q (w 0xf7412c818b0b92 0x2e1c505881f0f86 0x1c40b8864d02d2 0x6c2f9809f1092) (w 0x1a4c11287a510a6 0x33c38140718b46 0x116422e88450b16 0x1ddc32c80f71196)) (q (w 0x8943cb8c550a86 0x6c4425884f1176 0x27e429801b0be6 0x162c1d188d30fb9) (w 0x44c3f9804f0b12 0x8943d28833059a 0x1e02027c7b112a6 0x4143c140b39416)))) (q (q (q (w 0x27c424804f0896 0x1c442788bb18aa 0x214c00d85f31096 0x168c34982250f2e) (w 0x12d43d1404f8362 0x16146a185090c76 0x1e5c3a0884b01ee 0x8943d285f30e4e)) (q (w 0x1302038c83304ce 0x44c16e87a70822 0x1ccc2ae409f824e 0x1f0c67482591632) (w 0x5a45c38a0b103e 0x27c326817100d2 0x1f4426893300e2 0x212c3d887630f2e))) (q (q (w 0x13c05081c51116 0x6c11287a50be6 0x168c349883310a6 0x15fc06540718362) (w 0x1c4427815f18aa 0x271402781c5109a 0x20cc11284670f2e 0x17cc32681b11096)) (q (w 0x267200dc8530036 0x2b2027c3c705a2 0x1b8a038c0e702d6 0x286c1fc409f8dea) (w 0x19c27188d68197 0x3de302881e819f 0x1a22082c0e30b99 0x49e0748705001e)))))) (q (q (q (q (q (w 0x32a043c087103d 0x291c2de848b0956 0x4439b807506e6 0x112c2d1869302e2) (w 0xe2402683668197 0x6260708b75076e 0x17842d187370911 0x1cf44104203894e)) (q (w 0x20cc42388f908da 0xdec410422d8036 0x49e42a8705024e 0x89433887a1138d) (w 0x211422787648487 0x135c328840307ca 0x48c08f87f3024e 0x212c419810d0226))) (q (q (w 0x168c39482250e82 0x211437a8470823f 0x8b4429811f07da 0x6c42d186930036) (w 0x126426687f2823f 0x1fca091c10d0226 0x434089807112be 0x34c3ee80b308fa)) (q (w 0x20cc1f68845015a 0x168c349847d1096 0x6c116811f1092 0x384022401b8362) (w 0x1fdc199815700ba 0x1cdc39487170d26 0xe3c2c740458b46 0x1cbc24a4071863e)))) (q (q (q (w 0x2ce0e28356815b 0x34e41b82e91085 0x6a070c07b02e5 0x86c03141139afa) (w 0x18e6ad8995040e 0x47e2c98997131d 0xf945098abf0cc1 0x49e2eb85db0be2)) (q (w 0x55e286816d1ac9 0xa320b6c44f06a5 0xf9468541738356 0x175c20983f6840f) (w 0xc2c123821b8bb6 0x1bcc3c5871d0c02 0x175c64c80050526 0x121c28c821303da))) (q (q (w 0x1ec44a988c904da 0x3642d186930dea 0x24fa002c44b01be 0x37c0d78455002a) (w 0x223a00ac7b10ec6 0xf3a038c3cd00e2 0x30ac15a421388ba 0x8b63d888e308aa)) (q (w 0x1e4137826512d5 0x1ec44718455056a 0x84434381f280f3 0x5ac36788b90096) (w 0x1c2025c0d901be 0x13a2038c2250eee 0x13603a8171009a 0x1d641d805d106d))))) (q (q (q (q (w 0x1bc20b5c4a1111d 0x24c36741f384d2 0x1632049c1e909f2 0xccc3b442478be6) (w 0x113422383c7133a 0x39406e815084b3 0x1d41e087310dc2 0x168c39480d31086)) (q (w 0xf24174407587de 0x5241bf876681a7 0x113c18341498016 0x113c0ab873482a3) (w 0x29220abc34b0b8a 0x4c19c42678a86 0x18744228c91089a 0x25042b68a7d0bb6))) (q (q (w 0x205c1368671133a 0x1d1c38b88091026 0x27143d889530b46 0x7cc5fa426988ce) (w 0x45c03b897283e7 0x24ec0d482ff0606 0xcb4480826d1156 0x116403886ae80ef)) (q (w 0xef2038c213119a 0xde208bc72b0dce 0x1cc433c428f8496 0x113c4968a528527) (w 0xf9463581d8859f 0xb463d889530bb6 0xb4e3dd87f9083d 0x1f043f883c90739)))) (q (q (q (w 0x12f446242db9086 0xb4e39f82d31a46 0x18f216ec52d11d5 0x9b42f98b5d0402) (w 0xb2622b82c88403 0x207a16fc6bb1209 0x6ec40f41b38366 0x6fe0df881e8377)) (q (w 0x207a0dac1b5103d 0x90440f408d811a 0x95e12b881e8483 0x97a105c22b0415) (w 0x7fc40f425f8456 0x226044881e83ff 0x207a11dc23b103d 0x95440f41b7836e))) (q (q (w 0x8e611c881e84ab 0x29fa173c819103d 0x2ccc40f42ff8456 0xc1e5d7881e8603) (w 0x207a185ca37103d 0x2f4440f431f974e 0xd2e58c881e8693 0x207a1a9cc57103d)) (q (w 0x321440f436797b2 0xe1e639881e86ff 0x207a1c4cc6f103d 0x8ac33d438d99d2) (w 0xea611588f68747 0x207a1d9cd57103d 0x8ac03143b795f6 0x70611581c080c7)))))))) (q (q (q (q (q (q (q (w 0x207a1e0ca39103d 0x20c40f43c59916 0xf3648b881e8107 0x1eda1e7c8fb103d) (w 0x328440f43dd8456 0xae615c881e87bf 0x207a1f1cc2f103d 0x16c40f43f99636)) (q (w 0x100e57f881e80b7 0x207a206c70d103d 0x9cc40f41f783ee 0x74e0e9881e84e7) (w 0x207a208c8e7103d 0x8ac25742b18562 0x107e6b9881e883b 0x207a211c497103d))) (q (q (w 0x190c40f42238446 0x116e289881e88b3 0x207a22ec70f103d 0x2c5c40f44718e86) (w 0x7e60fc881e8907 0x207a1c8c22b0721 0x140c40f43b5876a 0x1196232881e8913)) (q (w 0x207a014c029103d 0x184c40f43f187e2 0x125e36e881e8917 0x207a251c595103d) (w 0x6f440f44ab8e16 0x12be487881e837b 0x207a0cdc19b103d 0x127440f43b18762)))) (q (q (q (w 0x6000881e893b 0x207a20bc417103d 0x12cc40f44b5964a 0x70e0e1881e8967) (w 0x207a048c22b0121 0x71c40f43d187a2 0x12e62e8881e838f 0x207a011c023103d)) (q (w 0x1ef440f44c18d8a 0x8b6116881e8987 0x207a115c22b09c9 0xc1417144df8d4a) (w 0x254c16182e503c2 0x1ec436486e70d2a 0x291a0f0c26d065a 0x6c40542e58952))) (q (q (w 0x213c6778242860b 0x19342af884b1092 0x8ec0bc424390a6 0x2584243810d0a16) (w 0x26540ef83b11066 0x19c15383a90c5a 0xc1412183a98a46 0x1c43b1851c89c7)) (q (w 0x32c2038c5430f62 0x20141dc83c91ac2 0xfb44228849089e 0xeba272c4e30486) (w 0xf24402888f0d06 0x11f420580f70fa2 0x102e2d187170666 0x17741dc816b133d))))) (q (q (q (q (w 0x1d8c2058067019e 0xccc2c9855f0f62 0x2114272887b110a 0x5ae12184e307da) (w 0x1d8c37883ed1741 0x145c271884b0f62 0x5ae121816b00c6 0x267c46b84a10a0d)) (q (w 0x1a8c47585f10a82 0x5ec6a64243889e 0x250c10087f30817 0x8943cb88491096) (w 0x1ec44a9832d0dce 0xa9c419816b10aa 0x113c14944e3860a 0xa4e1f688451742))) (q (q (w 0x5ac42a884909c6 0x4744ad416b90a6 0x2354265883f05fa 0x16cc2be86610cc6) (w 0x6143f987c30796 0x13fc62a85f102fe 0x8943cb87770c9a 0x212c42789450a86)) (q (w 0xc140b582a70762 0x30c067411d9066 0x5741d48bd30f5e 0x4742c9884b02fe) (w 0xc140b587b10ec6 0x47607e8844819f 0x1b9c47582b3085e 0x150c0d5893f065a)))) (q (q (q (w 0x1a3a1d4c7b10ec6 0x150c1d48d4d031a 0xa9c425884f0356 0x6ac5ab8ab88753) (w 0x145c291884b0f5e 0x1d8c1d4859300c6 0x33e067816b0f62 0x2f4c422860f1b31)) (q (w 0xea62d1872907da 0xb1c161821503e1 0x80401b82e30ca6 0x22c1d4826d0be6) (w 0x20cc425885502fe 0x8943d287970abe 0x254c19686950dce 0x5fc04543a98f62))) (q (q (w 0xc141d4816a885f 0xd7c35643a9819e 0xa9c10082b30306 0xcb437382250f2e) (w 0x212c41987b112a6 0x212c0d5894510aa 0xea4182816b054e 0x14b430740cf819e)) (q (w 0x33e067885282d7 0x120416f42018c3a 0x19c44ce889d04b2 0x20cc4258849109e) (w 0x1c5c112874108ce 0x21146be855f0b46 0x33a16fc0cf0c3a 0xe941af43a99afa)))))) (q (q (q (q (q (w 0x9b41538ab713fe 0xb341f281228903 0x1ac407186f501de 0x1452091c833065a) (w 0x235422283e5015a 0x1e1c1e980ef108e 0x202c0c187dd06be 0x21145d084810246)) (q (w 0xa9c419884b0c3a 0x1b9c16f84ff0c9a 0x168c3948717065a 0x2b60678d7d019e) (w 0x19c417482591319 0x2124427885519de 0x1c5c11287411096 0x2b4067855f0b46))) (q (q (w 0x21140c5842c84b3 0x202c5da87f30c3a 0x1c5c419826d04b2 0x2b442a884f091a) (w 0x62e067832d0d2a 0x13040ef842f05c5 0x60c1af82b50346 0x2114373883304da)) (q (w 0x148c19686950c3a 0xa9c06780ad04b2 0xdbc42240ad8316 0x212c0d582b50c3a) (w 0xa9c419826d0316 0x2b419686e704b2 0x5cc40540ad819e 0x151408341739096)))) (q (q (q (w 0x2b605683a88317 0x215467782e9108d 0x194c1f88acc84b3 0xbf43058bea85bf) (w 0x35ac17182571a22 0x164c4ca8a4d03be 0xb5442a42e994f2 0x187442288491016)) (q (w 0x148c196869505d2 0x85416f42d584da 0xb8c0ef81f10aee 0x20ca01bc55f006e) (w 0x7c605680cf05aa 0x211c166820310a9 0x20cc101c8491016 0x2b429181f100ce))) (q (q (w 0xdb446d8b6e83e3 0x29e42c988d9149a 0x5ec0c082da859b 0x1ca430c87db059a) (w 0x20ec19985a30e2e 0x187442285231072 0xb3605680cf03e2 0x60416acd310635)) (q (w 0x2e8430c87dd02f6 0x1ca417488451092 0x148c19685a30d2a 0x33c166826d0c3a) (w 0x2632166c1f1015a 0x33c41c883700ea 0x2b429182cd00ce 0xb6e0be87c280eb))))) (q (q (q (q (w 0x129c3bd875b0fe6 0x1e94424884710aa 0x1cdc1968695044a 0xb3403380750b46) (w 0x35f40f880ad0a46 0x1a2427b4075819e 0x26341dd826b01ca 0x9b40d581e7056a)) (q (w 0x20cc425884910aa 0xcb437382250e82 0x2b42918063019e 0x1d60678d7d00ea) (w 0xda0f3c2e900cd 0x2adc15f82c50582 0x5fc3ee835f0116 0x48c11e880b0306))) (q (q (w 0x8943d280750fda 0x2e8415388450dce 0x1a540f388550402 0x148c419826d065a) (w 0x23d201bc0cf015a 0xdc4238ad90ef6 0x80442281e710aa 0x1e9435886950e6e)) (q (w 0x9b4112832d0b46 0x1d405680cf1066 0xdbc0b940378a46 0x6ac15a861d108a) (w 0x1b9c03a82a71096 0x20cc13680cf065a 0xde0678d7d006e 0x117c3f9817b0fb9)))) (q (q (q (w 0x33bc42386711162 0x1d64298849109e 0x214c42485e5109d 0x33e3138845015b) (w 0x189c01b4123806e 0xdc0d8880a82e7 0x21143cd8d9883cf 0x806429826d03e3)) (q (w 0x20ca11ec0d70fd1 0x5cc09181e70402 0x128427d8bea8247 0x6844228a53062e) (w 0x80603684c30c4e 0x1b9c55b817b06bd 0x17cc227863f0f3e 0x8043138855108a))) (q (q (w 0x214c153840b054e 0x68416788448403 0xdc03684c30c4e 0x21540a8884484d7) (w 0x8043f9826b0c4e 0x48c01b88531092 0x23520a8c1e71066 0x68422b8a5302c2)) (q (w 0x193415387dd06be 0x21140c1894500da 0x13fc15384c30c4e 0xd7c45686d482c3) (w 0x21140c18d4d0fba 0x80615388550c4e 0x544419803702c2 0x546429812303ce))))))) (q (q (q (q (q (q (w 0x202c429817303e1 0x20cc13680370362 0x21542f981e082c3 0x12c452981a083c3) (w 0xee425081e100da 0x2114179844f0cd6 0x157c112874102e6 0x20cc09181510a4e)) (q (w 0x584424803710a6 0x2122091c0370252 0x186c091415184b2 0x38c1e84037806e) (w 0x58619283fa8247 0x2052091c0370245 0xc1401b881104d2 0x1d9c02f844082e7))) (q (q (w 0x1a408681a30016 0x115437a828d0246 0x20cc136817301c6 0x1b9c358861d108a) (w 0x12091c305065a 0x212442681c501e2 0x5cc32680371096 0x48c41982031066)) (q (w 0x223c2508126800b 0x254c4248cef038a 0x1fac43f40f18f62 0x1d0443a8889111a) (w 0x3c2091c2250eee 0x3c6419803704da 0x1d40b9c61d0c71 0xdc07887b112a6)))) (q (q (q (w 0x1d6419826d000a 0x3c608681370655 0x26742ed836d040d 0x213c42681c50f32) (w 0x8943a0884910aa 0x119c4e287b112a6 0x9b4002803701e2 0x1d40a880751066)) (q (w 0x1d638c8880800b 0x254c26581c5024d 0x9b400280370f62 0x15143d540f19066) (w 0xdc41bd870306ca 0x24cc3cc856d0bf2 0x213c405884d038a 0x2714153884b10aa))) (q (q (w 0x1874361412788ce 0x20cc01b812683c3 0x93c0c5412781e2 0xf2c4b283710f56) (w 0x1ff43cc85fb0bf2 0x21340e289330f86 0x27144258855109e 0x3c4093818508ce)) (q (w 0x1401b82a71066 0x17dc1978106800b 0x187442989f3034e 0x176c2c185810826) (w 0x71449987bf0c72 0xa9c425884f109a 0x1ec44a9826d0ec6 0x164198005006e))))) (q (q (q (q (w 0x213c423869d1099 0x25a2078c84b10aa 0x14bc1f981cb035e 0x15b42ed85fb107a) (w 0x7144998ba10ffa 0xa9c4258855109a 0x9b423389c50ec6 0x2fd2083c7b112a6)) (q (w 0x71449a84f90b5a 0xa9c425884f109a 0x1d8c19689011066 0xdc23389c50f62) (w 0x189c0f84005800a 0x6c4429880b019e 0x186c419826d000a 0x49e6be8005800a))) (q (q (w 0x212442987070d59 0x213c002864d1096 0x146be80050252 0x212413388528317) (w 0x213c426884b10aa 0xdc0c582250eee 0x146be80050252 0xd5c2b083ae8317)) (q (w 0xf2c2d983ed1742 0x212c2a1818d0f86 0x6c6429884f0252 0x353433b84570d59) (w 0x4a442581b10fba 0x213442782a710a6 0x8943bb818b000a 0x1ec43b185a30e2e)))) (q (q (q (w 0x345a002c127006e 0xd640c084b51a9a 0x144198037054e 0xb8a093c01b1016) (w 0x9443f981e50606 0x353416382c302f6 0x92c25a81a316ba 0xdc42685ab054e)) (q (w 0x6c405800510a6 0x1a54373883304da 0x212c0e2860c8317 0x211422286270142) (w 0x3241e48463100a 0x8943a0826d156e 0x1d8c19686e71066 0x6c601b87b112a6))) (q (q (w 0x211431a86271265 0x6c41e48463100a 0x8943a08853054e 0x1b9c09387c31066) (w 0x140368037065a 0x60461441b19092 0x5ac15941cb9016 0x35343ee835f11d6)) (q (w 0x1b9c39482f30396 0x212c227832d0b46 0x6c41f68129108a 0x6c42982a71092) (w 0x1a14019809482d7 0x7b4220897b00d2 0x291c181815b03be 0x211c2df88c9090e)))))) (q (q (q (q (q (w 0x95c0d082870206 0x68c42287f3096a 0x1e6c0bf8017019a 0x49c3e186ef16ba) (w 0x1a64373818b0e6e 0x1b4112832d0b46 0x35341368853109a 0x5ac0c187dd054e)) (q (w 0x14419801b1016 0xb743074017806e 0x1f741af82b308ae 0x1b9c39481831a9a) (w 0x2114425832d0b46 0x5ac00b83ed0252 0x6c4058853054e 0x1dc0bd87f2802f))) (q (q (w 0x1b9c656801b1016 0x20cc1368853065a 0xce01b884d002e 0xcc3ee879b0239) (w 0x5c429883304da 0x202a03bc3ed0067 0x1f0a04ac01b02f6 0x17fa049c0930302)) (q (w 0x1d642a687cf032e 0xc8435c87910f1e 0xe3c25b8093135a 0x211422784dd0cd6) (w 0x16ac04a87f300ee 0x202c42988330c9a 0x1e5c2d187470036 0x5c1968901044a)))) (q (q (q (w 0xcc01b8005109a 0xef408e40779092 0x4a419686e71096 0x214c01980770fba) (w 0x6a43f94033802e 0xcb43738b5d02fe 0x212c1de86ac80ef 0x1f7419686e710a6)) (q (w 0xa9c0c18d4d00ee 0x6c40580170066 0x4a44198037109a 0xcc0c18d4d00ee) (w 0x20cc426880b002e 0x5e00d8037054e 0xa1c4bd878b0c01 0x12d412b81a10ada))) (q (q (w 0x2adc0d181af0152 0x18bc036864d16ba 0x119c4e2832d0dce 0x9b42ed8037109a) (w 0x5c00287b112a6 0x7a40d581f2800b 0x1d8c426884b038a 0xce3d88467138a)) (q (w 0xdc42581c50009 0x193401b80331066 0x86417140059066 0x1e3c35b81e50b3a) (w 0x71414886010392 0x1a5442680a11096 0x1ec44a98763065a 0xdc419826d000a))))) (q (q (q (q (w 0x35f400b862f0c9a 0x1600b861b002e 0x5e4298da50141 0xcb4358806b0b51) (w 0x187408388448067 0x14419826d002e 0x44c4054037806e 0xdc149406b806e)) (q (w 0x214a036c00510aa 0x212403680779afa 0x115c1e9406d806e 0xdc1f6884501ae) (w 0x5a41d287dd1096 0x1ac036803700ee 0x34c41e482da806f 0x1d0442482f30cd6))) (q (q (w 0x214a035c853044a 0x211403581290402 0xdc419880b0c4e 0xdc30d80050036) (w 0x6e1938160800b 0x3e4042817d02a9 0x20845cd8670806f 0x2082036c005109e)) (q (w 0x24e30f8077800a 0x14ca036c06d1091 0x1ddc45b85bb19ae 0x1ecc2a183cb0e72) (w 0x214c3e18ba1044a 0x1dc31588451096 0x213c182806d030a 0x18a403b406d8126)))) (q (q (q (w 0x2412036c06d012b 0x33642488471a1e 0x41e07481bd0971 0xf62089c0930609) (w 0x20bc6a687d908be 0x160368005104e 0x253c04587a91081 0x5e4086814500ce)) (q (w 0x20c61a800d02fa 0x6ec1a681df0a46 0x22466a8181000a 0x20e03683590226) (w 0xc1c106805b0575 0x157202dc06d19aa 0x23cc24b8c3503ee 0x16c66a81bb071a))) (q (q (w 0x1b41a6808906b2 0x18443c41278226 0x16c0be808b024e 0x335400281bb0106) (w 0xd34044818106b2 0x5e2002c06d0226 0x30d412b81a10c62 0x26540e3811f0476)) (q (w 0xc1c2c9806711b2 0x212202dc06d0226 0x8943a0808389de 0x47e315817b108a) (w 0xf2410f412780ee 0x3240bc808d01d2 0x4dc0ac850d0b32 0x212422982250e82))))))))) (q (q (q (q (q (q (q (q (w 0x1dc3158845180a 0x23a44244145824e 0x49c0a282250e82 0x1403b852300b6) (w 0xf2426e40058226 0x49e44687cd00b7 0x6ec046820d0881 0x1844244145800e)) (q (w 0x1b4183814502ab 0x16002811300ee 0x1dc315806b1089 0x1bda002c113000a) (w 0x18c0be8d431a62 0x1ae429852300da 0x1b40318849023e 0x44c00280770a46))) (q (q (w 0xafc60286c8823f 0x5e401282bd0c56 0x3a44be80f904c6 0xdb41f28cbd10a6) (w 0x4dc250849b0932 0x1ac08f82d3118a 0x1c5c3a389531092 0x1b403185a30f62)) (q (w 0x44c00280770a46 0x12dc138869080c7 0x26b4380856d14fa 0x7143f9884d1242) (w 0x168c3a388330fba 0x21408687b3136a 0x3a400780f902fa 0x263a035c18110a6)))) (q (q (q (w 0x233c2ce824b0afa 0x212c6788041109a 0xcb4480806d1066 0x134c03b884900d6) (w 0x15b4080404180da 0x71400b884d0e0a 0x1ecc4da883310aa 0x406315841a80d7)) (q (w 0x3a4020800f00d5 0x168c3a3884910a6 0x44c002807700c6 0x1dc01b8060800b) (w 0x137434f8b02806f 0x212401b8853089e 0x1dc002862b108a 0x44a002c0950226))) (q (q (w 0x134c37c403782fe 0xe7a020c06d02ba 0x15243d183390232 0x18ec32984bf0596) (w 0x22c2f9834f0d92 0xf941f4804110aa 0x115c1e9876501aa 0x254315884b108a)) (q (w 0x1e5c08981830fba 0x168c394832d0d2a 0x1e9419d80370fe6 0x1dc4298833044a) (w 0xdc0024041800a 0x19c3158342800b 0x1fcc2df8c3910aa 0x148c0368833108e))))) (q (q (q (q (w 0x8943d28077000a 0x214c03b86290082 0x1ee456f87e4800b 0x1f8402e87e4806f) (w 0x1762d385a28083 0x1dc23680930009 0x7dc1e081a0800b 0x1ae16c800480c7)) (q (w 0x3405e865f1681 0x70c03480e7108a 0x15ec1b683c5187a 0x1b60028b670a46) (w 0x92c42785b510a5 0x1b4004891b0712 0x30f42be8b670912 0x1ddc42580050a46))) (q (q (w 0x124433e406d844a 0x68c038884a80ef 0x214c42480430882 0x2d9c2af864d109e) (w 0x31b44254071800a 0x214c02184410346 0x1c42448517109e 0x1b45b387b3116e)) (q (w 0x19544244043800a 0x2272021c04300db 0x212442585011252 0x14410884f1016) (w 0x1403b891a80e3 0x2f4060820880ef 0x211203bc00500ee 0x15ec1b6861d00e2)))) (q (q (q (w 0x140218b670a46 0x10c30f80431afa 0x1c648a85a48087 0x1aa426b8b211145) (w 0x12ea045c005062a 0x24e4ce83ad05c2 0x17f43f98357135a 0x213c4058849038a)) (q (w 0x8943a088531042 0x1ecc45b832d0d62 0x48c0ef808b012b 0x29cc567408b8c9a) (w 0x16dc35484d70ca2 0x3560028141062a 0x140fa80430115 0x85c36381ee8117))) (q (q (w 0x26743c685b30976 0x1fcc02682130a86 0x21244258cef012a 0x1d04429884f1016) (w 0xcb435882250eee 0x25603587b311c2 0x2c4c32681138246 0x22e021808b000a)) (q (w 0x466442823f1131 0x27cc41880931039 0x1d0428c823f03b2 0x22dc19686b1044a) (w 0x221a049c2130f66 0xb82049c0930c42 0x1c141ce81d9074e 0x20b440b889500ea)))))) (q (q (q (q (q (w 0x1ac411287410126 0x4644494093865a 0x215411f884a8233 0x1d4448888a823f) (w 0x5044ac83e5023e 0x213408c80930fe6 0x2bbc2ce4075800a 0x213403a809390e6)) (q (w 0x1d600281df03fe 0xbf417c81410129 0x14426807503f6 0x1d6021808b10a6) (w 0x22e11f86210ff5 0x112c5648c990f15 0x126c24a810d07ca 0x128420a81d906da))) (q (q (w 0x19c44ce804d0a32 0x8943a08831110e 0x1ecc470832d0d62 0x22c04ac7b112a6) (w 0xb9c00189588117 0x47e0028b0f05f6 0x204c09bc23f1039 0x56628c8886828b)) (q (w 0x21d20a2c145102d 0x9dc00240938126 0x57613c800482b7 0x120b0c27b0009) (w 0xc340024169861e 0x5f60fe800482d7 0x120c5c2050009 0x1db4002419796ce)))) (q (q (q (w 0x53e0a780048353 0x120a6c14d0009 0x52c00241418282 0x51e0a380048297) (w 0x120d7c2f10009 0x4d400241b185da 0x50e0a18004826b 0x1209cc1390009)) (q (w 0xbe400241c385ea 0x72617b8004838f 0x120e5c3150009 0x1ac0f741e585f6) (w 0x7a60fa800483cf 0x120f6c1ff0009 0x9f400241ef8502 0x7ce175800483e3))) (q (q (w 0x120fac3130009 0xbbc00241f78622 0x7f64b1800483f7 0x120ffc90d0009) (w 0x26cc00242018d7a 0x81637480048407 0x1205ec0bd0009 0xb9c00242078e92)) (q (w 0x83617f80048413 0x1210bc06b1711 0x21dc0024219972e 0x93e1a48004843f) (w 0x1204cc0990009 0xa54002425189c2 0x99e625800484b3 0x12134cc5b0009))))) (q (q (q (q (w 0x2e74002426b86a6 0x9c6638800484db 0x1213bc3870009 0xedc00242798712) (w 0x7060e0800484f7 0x1213ec3cd0009 0xf3c00242819a8a 0xa366688004850f)) (q (w 0x12148c3dd0009 0x44400242938572 0xa5630a80048223 0x12062c0c50009) (w 0x241c00242b38d9a 0xae61fc8004856b 0x1215dcb050009 0x261400242bf8806))) (q (q (w 0xb1620680048583 0x12165c6db0009 0x317400242cd95c2 0x8be1178004859f) (w 0x1216ccc3d0009 0xac4002427384e6 0xb6e27680048563 0x1216ec41d0009)) (q (w 0x11bc00242b7856e 0x88e111800485bf 0x12170c4f30009 0x2c3400242e39682) (w 0xba621d800485cf 0x12175c4590009 0x2dc00242ed88b6 0xbbe48d8004816f)))) (q (q (q (w 0x12178c4d90009 0x1df400242f38d66 0xd601a800485eb 0x1217bc6450009) (w 0x11c4002405180a2 0xbee1da800485f3 0x1217fc06b0dad 0xf5400243038912)) (q (w 0xc362328004860b 0x12187cceb0009 0xa400243118866 0xc4e24580048053) (w 0x1218acb0f0009 0x128c002431793a6 0xc8625780048637 0x120cdc19b0009))) (q (q (w 0x5d4002429b8536 0x6000800482eb 0x12193c4170009 0x12cc002402b8056) (w 0xcbe69b80048657 0x1219dc5970009 0x1ac13a43498aea 0xd36280800484eb)) (q (w 0x1d321a7c51f0009 0x2374002435380d6 0x25e0358096800b 0x2172025c06b0095) (w 0x205443f867f0c3a 0x1d0423e88751112 0x1ca43d988e1044a 0x1ae03a80430b46))))))) (q (q (q (q (q (q (w 0xdb430e8cc10fcd 0x8943a0851903b2 0x6c035884b03be 0x10da00dc0750086) (w 0x38c199810d0786 0x21cc30e88450dea 0x213c00d88271022 0x168c394832d0d62)) (q (w 0x6e0f680750086 0x26741b684a10221 0x22c04a857f0ad6 0x1ecc4da82250e82) (w 0x6c0498145109e 0x1d4317804300d6 0x111c1bb401b83be 0x1d041298469089a))) (q (q (w 0x1ca43d988e1044a 0x16e2035c44b0b46 0x1ddc2c1821119de 0x73c2ed408b844a) (w 0x24e06c80a70152 0x43423e806b1319 0x1b2c413406b823e 0x20b204ac32d0d62)) (q (w 0x1ac404a806b0d96 0x202c08f810d065a 0x6e02180750036 0xc840d484070069) (w 0x21240b6855080d7 0x11f4371880b01c6 0x9542414075908a 0x6c1f68074812b)))) (q (q (q (w 0x30ca00dc01b1afa 0x22dc43a88730d42 0x195443d846d0f66 0x187c00d884f0086) (w 0x1c8c442401b8036 0x1dac485844f1036 0x327c24d4043908a 0x134c0d0838304ae)) (q (w 0x1d60f6819702d2 0x156c26887750651 0x5ac0d082570562 0x7b40cb895907fa) (w 0x29e0cd81c900ea 0x1574054c35905a9 0x67418e40d9832e 0x10c03a80a701b2))) (q (q (w 0x25641f285a30e52 0x6c0cd81c91092 0x1f0a053c19703da 0x15a4505857d01ee) (w 0x77c0e2884d1016 0x42c0c840d9832e 0x7c332812d054a 0xd9c4a68cd5017e)) (q (w 0x7ec472862d067a 0x5040f6814d001a 0xd640c941118036 0x204c5a98814825b) (w 0x19941f281710be2 0x44405f844300d2 0xcf40968367129a 0x254c19686b111ca))))) (q (q (q (q (w 0x7b40a6800d0f62 0x65c08681fb0282 0x205205fc01b0c5a 0x1a40b888130b3a) (w 0x684247841f0afa 0x77c00d819b017e 0x534006832d0d62 0x65c08681fb03da)) (q (w 0x5c41d3888e817f 0x21344058d3103b2 0x2fc19686b1038a 0x65c086814103be) (w 0x10a053c0a71092 0xd41f288491292 0x65c29080a707da 0x139c32d8a6c806b))) (q (q (w 0x2fe30381a104ae 0x13bc1ac80950ab9 0x10c1f287df017e 0x5040fd83ed108a) (w 0x168c39482250e82 0x7b401a814d001a 0x6c0cd8521014e 0x11d441340bf832e)) (q (w 0x43419686b1017e 0x29c1f68845006a 0x7b45d58320806b 0x29e0cb8035035e) (w 0x10e421f80390321 0x7cc10f80d511ca 0x106c4ac82830532 0x65c0d781ed0012)))) (q (q (q (w 0x2fe6de88848073 0x2fc2f98d3d110d 0x4ac4a985db0072 0x29c4ac83e50f62) (w 0x98c0f681970036 0x1f2201cc035035e 0x209c40888730bde 0xf9442289490086)) (q (w 0xa1c04a895907da 0x6bc0f980390352 0xd60cb81ed006a 0xbac01cc0a91091) (w 0x9cc0e181e50282 0x59c18e40958a46 0xbbc18a80c10406 0x8416940a78572))) (q (q (w 0x1cfc11284450e82 0x204450587c88043 0x18b419680210d62 0xd6412b80290532) (w 0x124c00682830566 0x5040a681b104f2 0x15ec04a80a7021a 0x66c2918273078a)) (q (w 0x202a010c0350036 0x25635888210dea 0x211404a874b0105 0xd6412b82e907da) (w 0x794086814105d6 0x179c14a40838386 0x6d417d8d1b04d2 0xe540d082410616)))))) (q (q (q (q (q (w 0x84041816103de 0x8601a801b0336 0x2a4041c1690341 0x95c0a0819b1092) (w 0xd4010811f04f2 0x111407940a98036 0x8943a086f7118a 0x1d14472862d0942)) (q (w 0x212400b82990336 0x70c15a8263001a 0xd6412b80a90566 0x47c0a7814d04f2) (w 0x8601080350036 0x43442280950659 0x81a054c1e507da 0x6d400680590bd6))) (q (q (w 0xe540d082410662 0x84054816103de 0x8600d819b006a 0xd60cb80a7057d) (w 0x201c054cba10869 0x1cac325844508e6 0xc7404a81ff04b2 0xefa06ac197108a)) (q (w 0x192c2228473100e 0x35415981c3122a 0xd40868141029a 0x3254262827307e2) (w 0x1874422819b032e 0x8400d8d7d1346 0x2c8c1cd87d6806b 0x95c2ac8c9f0b8e)))) (q (q (q (w 0x35f430e82710342 0xe8419440d58392 0xac41f1855701ee 0x100406a800915d2) (w 0x82420d89590182 0x3ce0cd8d7d0c3a 0x95c688833b0071 0x30420080d501e6)) (q (w 0x82408f89590836 0x6c6be861d0336 0x12e207bc0350042 0x20ac006833302ca) (w 0x1e5422586f508d2 0x534405832d0d62 0x211407b810d029e 0x8400d8d7d0c3a))) (q (q (w 0x148c1954021806a 0x65c15f80c505da 0xa40dd82bc806b 0xba418e8259001a) (w 0x9e423d82670386 0xb3c01a814f029a 0x106a01ac1970766 0x7b403a838304da)) (q (w 0xadc12040f789a6 0xc1c31580f70223 0xaf20a2c0350c3e 0x5962ae81dd0366) (w 0x18ac20d81f10596 0x187c01a81e903da 0x11fc43e416d828a 0x9040de82630aaa))))) (q (q (q (q (w 0x5140b6885303ca 0xd430f87b112a6 0x1d40b58038806b 0x99c0f281c91a22) (w 0x11b401a847b04ae 0x8400d80358c3e 0x33540348930828b 0x43418583210376)) (q (w 0x5140a6832d0d62 0xc9406c416d8042 0x4340fd8d1111ca 0x1ecc4da832d0d62) (w 0x187c0b68257028a 0x11ec1a780210036 0x6c010816d04ae 0x5140a0816d0072))) (q (q (w 0x6e010846d0036 0x86326889b0245 0x228a01cc7b3136a 0x77c01c40d982ba) (w 0x6c1048523049e 0x71c0e581128073 0x1934104824f0072 0x20c201cc5230036)) (q (w 0x3c2089c829047e 0xc0c078c7b3136a 0xe600d85230072 0x1d040e58d0f1339) (w 0x240c1ba4145844a 0x202c42588cd009e 0xcb43588821108e 0x168c38b82250e82)))) (q (q (q (w 0x646326816d8426 0x26b442288af0085 0xfb4267890301c2 0x64440b886d105a) (w 0xcb435880390036 0x168c39482250e82 0x2674308844a8087 0xa24437804d009e)) (q (w 0x10c449881b105e 0x48c35887410e2e 0x6c19682250b46 0x10e42481970c9a) (w 0x6c0a2c145109d 0x10e4248043038e 0xe40abc1570d59 0x6c02182250e82))) (q (q (w 0x10e2f483028073 0x211201cc0391091 0x205c41683ed0dea 0x65c01080f08327) (w 0x6c3d989b503be 0x6a64c5824e8043 0x51405e80710385 0x148c0d4802105ee)) (q (w 0x6a4078801b0072 0x8601c801b0a46 0x206c417834d10c1 0x213a05ec32d0d62) (w 0x2f40ab864d02da 0x8400d82250e82 0x1ac40c88192817b 0x13430840f1865a)))))))) (q (q (q (q (q (q (w 0xa24437844b133a 0x64c078881b105e 0x48c35887410e2e 0x193419682250b46) (w 0xe408680bd0042 0x8943a081570036 0x86424801b0042 0xe622a80e31041)) (q (w 0x1360d48209049d 0x21a205ecd7d1346 0x20b2078c86d06ee 0x3c402788810f6a) (w 0x94c1a3844d088e 0x1ca439b861d108a 0x168c35887410e2e 0x35f405e832d044a))) (q (q (w 0x11c04581e6809f 0x26d409e86c10f3a 0x1ecc6be84db0e2e 0x203c402888f0b46) (w 0x205c4098d2f102a 0x6c01080bd009e 0x22e2de8352809f 0x2f600d80bd0041)) (q (w 0x4344a382630009 0x187442286f51976 0x3c643388271afa 0x16f41a985551af9) (w 0x26d463a84cf01c2 0x21d419687b30d62 0x20444138021017a 0x8600d804f10ce)))) (q (q (q (w 0xd32026c5230099 0x1341f6884507ce 0x13e00d880b1042 0x85a05ec01b108d) (w 0x133c07085bd042a 0x7141b987bf027a 0x2f4410884b109a 0x1ecc4da832d0d62)) (q (w 0x42205ec04f0036 0x1cb410a876f00ca 0x26b41b989030ace 0x20544078941027a) (w 0x26d405e88131036 0x6c11287b30e82 0x193402780210b56 0x2084082884a80cb))) (q (q (w 0x168c39480bd90a6 0x19440583ed108a 0x133c137868880cb 0x211c00b870501c2) (w 0x1ac442a88531042 0x5e1128741065a 0x202a082c3f506a5 0x13c00d8065002e)) (q (w 0x3842678284802f 0x213405e87050196 0x21544298821108e 0x8943a0832d0d62) (w 0x297a05ec5a30e52 0x1bdc33584f11206 0x203c5fb88ff0266 0x1cdc00b80bd1036))))) (q (q (q (q (w 0x19411285a30e82 0x5e424804f0036 0x25c4fe810f0ebd 0x38419985191182) (w 0x21a44358cfd15a6 0x1ecc45b8729104a 0xcb43588845068e 0x285a032c5a30e6e)) (q (w 0x1dac1b1868900f6 0xfbc09081251206 0x1ca4112874100ca 0xcb43588845068e) (w 0x21d204bc5a30e6e 0x187404b887301e2 0x1ac431785ab1016 0x35f43d88953065a))) (q (q (w 0x16ac30e8064812f 0x193a032cd7d0c5e 0x213426780e1020a 0xcb43588855038a) (w 0x1946be87b3136a 0x19604b880b1042 0x133c0708c750115 0x204443388750aaa)) (q (w 0x1ac44da8065104e 0x5c6be832d0f66 0x5e02780210036 0x93c0d489910691) (w 0x5c236801b0a46 0x13e093885c8043 0x16e3e3805b10ad 0x1c0c25283eb0c45)))) (q (q (q (w 0x26b42de868912f6 0x16c1b98903099e 0x1d0419686b1009e 0x304c2e9405b844a) (w 0x41c007862b00b6 0x6c32a885301d2 0x22a202dc021002e 0x133c1a9807b066e)) (q (w 0x21d42aa8c750b7a 0x16c408887310ce 0xcb43d986b1136a 0x5c236801b0042) (w 0x6840fa82768037 0x146414e83528043 0x196267805b86e6 0x5e00b861f0035))) (q (q (w 0x6e00b81750c59 0xd2203dc4a91209 0x22e1d882fb011a 0x80413e808d0019) (w 0xf6c4ba85990192 0x22c0ba88450296 0x212400d80170296 0x32e441f8668812f)) (q (w 0x5842f181a10b36 0x221205ec2e90386 0x113c21588b70a6a 0x215439886d30f66) (w 0x2f44a78849108e 0x23404c82db0346 0xc2c0d48517001a 0x22c08681350286)))))) (q (q (q (w 0x5d442281970762 0x2f604b801b002e 0x5e460280c90151 0x1ca4422808d08ba) (w 0x19aa054c1750b46 0xc6c42980cb9a1e 0x25c00d88450152 0x5c0ba82250e82)) (q (w 0x8943a080ca8037 0x223417288028153 0x43409a80a910de 0x21142d187370036) (w 0x5c05e809702ea 0x113c5bd401b9092 0x5d400d884510a6 0x6e4248017012e))) (q (q (w 0x5c0a5803500d9 0x2340bc40358036 0x25e030806d81f2 0x217442b82e50fe9) (w 0x65412b83048153 0xc4425c844119aa 0x2a42ec83c7109e 0x6ec04c85a30e6e)) (w 0x50c00680f9011a 0x25c0868135028e 0x9782ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74961924031618763497300014),(1,950359589014364275),(2,139100167577754),(9,517972787932028935),(10,4464621029224144429063),(11,126458870874158),(13,1117019166458953774),(16,1139509673046728750),(17,1058469619772219438),(20,129202750808110),(21,8523359626942741372974),(22,58829979648070),(24,1288129554824814606),(25,481939038278918155),(26,1117019166459256878),(27,827013465085720634896358244366),(28,100061396852750),(29,9187428918740993122419),(30,100953940049995807582715918),(32,846820508149292975717028659222),(33,9298240006264812617774),(34,4464630036425815547935),(37,32040334496790677406572567),(38,8671005662416766656558),(39,9150639020530151014497),(40,139103321907373),(41,104576695600647841765367834),(42,1053968771273375758),(45,60154341418833614508570154457943392266),(46,8486484121852985401366),(48,1117019163707097185),(49,8892154901226530627630),(50,60154341842211525943437458257016512530),(51,1139543212648317146),(53,559615092755095888628296859694),(54,824246153319079982),(55,9335137998014946975859),(56,5132043911671826842771677682745459),(57,3579064711052293169169),(58,42041866001032964692669203665075986478),(59,626469296813802820954270023795),(60,2332742040212813377453618920415254),(61,4243188036150669582362),(62,113652235457531251960594505),(65,139100905898152),(66,716157013214765191),(67,79724190687278),(68,87420906364974),(69,71032878224375924099268654),(70,87420772081710),(72,824246153520504879),(73,916146359717950851494646571027),(74,1950158704813465626),(75,614087780985299687884142157870),(76,129203757498414),(78,8634112174271495274543),(79,5801383237447677571958417849049114),(80,1053968764427460658),(83,41875448775754458075517667028899881006),(85,9298140883638408863804),(86,136355549806679),(89,108207716346633456483983430),(91,846764151456030862),(92,12322888959833321889823),(95,9150639029324633497699),(97,132506252378321),(98,100616723710066),(99,31608697295080418924138855075098418329493780447238),(102,8265123215510271090714),(103,136355549864160),(104,83566574952471),(105,68725987041297),(106,344407132433998667146428208979143178739758),(108,5132063720527541265754398873772147),(112,157233854013447),(115,56630687907854),(119,47834259308566),(121,41377110008945446297382632053714141230),(123,344406966280499194032017855957407961604142),(126,1761327),(128,70730240945603495507083379),(129,626472622171603135658353942643),(136,824255500241813550),(137,623991299749592318643716669482),(139,103669853607938883508887577),(140,623996742056120814831286444074),(141,281379258510763385941133587263205122780148179197894710),(142,704559),(143,70730240941108692509417518),(148,1892466),(149,63779392602162),(150,8892339547161918406702),(151,563012083009675306),(152,307043890308155370335036063782),(154,10671595675),(155,623969536612966538943433883678),(156,10537361555),(157,76473708666594335116320883),(159,4612203991214515216415),(160,14698127515),(161,10671579283),(163,10671579275),(164,8670956120620299018355),(165,14698143899),(166,14698111123),(167,14698111115),(168,138554573062362),(169,981871590655615111),(170,1117019166458962054),(172,9298194909241348546659),(173,12282405043),(174,12148170899),(175,9298276037814301646908),(176,12148170866),(177,59380809293866),(178,343045836812815443501566690359688878538798),(180,16980091061),(181,12685058205),(183,563012083009683516),(184,157232243359758),(185,111834825846870677289590834),(186,14429708334),(187,1085494517749325969),(190,15772000427),(196,454634856566628982002297133503377056088078),(197,15771984011),(201,86447051359343367827619866),(203,15771983918),(204,222104838832168),(205,1085493966248714286),(211,13208413748962376736809),(212,1058470171877007406),(215,12013887643),(217,100616656707630),(219,127004935774254),(223,127004801294382),(224,57128497300358411217584175),(225,12617924778),(226,128658296430691),(227,12617859226),(228,12617924762),(229,16980091037),(233,8892371099301103083566),(235,3154370586),(236,58830449360938),(240,136892888899607),(242,11946770586),(244,11611234350),(246,11476754478),(248,12282388627),(249,12685041835),(250,16980091053),(251,12684992669),(252,1085496718316118062),(253,12684976283),(254,12416622746),(256,120407194779790),(258,93468824330354),(260,819739803905843246),(261,1053936882281431087),(262,9335106441476708581423),(263,981870490338205784),(267,1697298636805591089158),(268,87421443268750),(269,916177787546131378791088799762),(273,1139539913039519790),(274,413),(276,131951059410991),(277,5132063720829809807805934358913071),(278,6493501639416145502230),(279,139104060088490),(280,1892438),(284,97318256042030),(285,97318255845422),(286,9150269673679834505239),(287,4612203994514123972650),(288,96768433111086),(289,76473450479681262699864120),(290,12323506031598225203214),(291,37783396492998536334155867),(292,1139543210299138205),(294,594280740356571452454466150447),(296,95118091730990),(298,97318121644078),(299,132503030800430),(300,12416622762),(301,517967839459205205),(303,797231703320035375),(307,100617327837352),(308,129207314825355),(309,61057469068393686743040046),(312,139100369076378),(314,1072090531616979522691889545222),(316,986385086827159598),(317,846777345595457582),(318,87421241876526),(319,1139544861244612796),(320,846777345595490438),(321,819754100241612915),(323,846769099258085422),(326,1135006074090520730),(327,8486322026355018293290),(328,1053940179675463727),(329,1058465771481718830),(331,6510190606),(333,123709756686493),(335,9298276025714439249980),(340,5111781306087595994025131221123159),(346,846776797584769139),(348,129205233991726),(349,129204562944139),(351,129204562903086),(352,120960977617055),(354,1058470168857100334),(356,544998782669348889),(357,128657558528147),(358,100616723710103),(359,986388935117963421),(360,66194370739048437453832234),(363,9298276029016866521177),(364,129758144512046),(366,128657558495279),(367,8670789457197181001843),(368,129205234032779),(369,120960977658003),(371,120410617757855),(375,819748601005752435),(376,139100167594141),(377,132506923581613),(378,120409141166239),(379,1139510772894089331),(380,1058470171877122094),(381,8670663344861400154158),(383,1992482575180009390086),(384,1040428282355720238),(385,1135039063265132590),(388,886401642377635721902182293551),(389,792727003308638254),(390,9298217453630516314158),(391,139104395952301),(393,1058472915756965934),(394,12148097178),(395,120408470012063),(396,47832447049754),(397,1139497026381037614),(399,101716235460654),(400,94018043166766),(403,819742552684912686),(406,432),(407,100617327558790),(408,96768432914478),(410,183632065593358),(412,34759827421229969580310534),(415,8560329705973458714759),(416,1062963870932803631),(417,1053962173934362650),(418,856725237389422654143160631322),(419,7018421895296153251793295267586074),(420,129202952192046),(421,1085460978416599086),(428,132503030603822),(429,132506990485703),(430,1139534415481421978),(431,100065759387671),(432,132506990485680),(437,916151799441142539984130727986),(444,8486322008206633984042),(447,792726452680319022),(453,1116992773346967583),(456,626472622171607629907098492975),(458,132503232192558),(460,1053969871657287846),(465,10603585558),(469,123709890977992),(473,1085468126920122414),(482,1058470171943985198),(491,9335065931621728469106),(495,8597218666330316947502),(502,1761394),(511,120410819158130),(516,72543851175597248313688179),(520,8486322025807008301102),(524,8117553800061971415155),(525,70730241085215083955568755),(528,9335169526510873321587),(529,1085494515199189038),(531,75263749811297729922900116),(534,12323506031602990973015),(536,1053962169974939735),(544,93469629595694),(548,8486511197880870289497),(549,2080587798),(554,2080555022),(558,716157013416009774),(560,58830448975883),(561,1585333595798167632),(563,416),(566,1499250),(571,130307833176253),(573,132503030833198),(578,69521499733040088539127879),(583,9335169523759611019379),(587,716157013214765102),(590,1040424983082360878),(597,1085496714423746606),(598,131953543487632),(600,1139543212648169641),(604,1085458779393286190),(610,136905037275306),(615,157236269932555),(618,8670987648570161209459),(622,66526963753040),(623,74962292894414048764092431),(631,106394770402078996147478615),(638,2080587793),(642,76170591763467142023053466),(645,626472622171607635956560248947),(647,75264192573692292235722867),(653,7261870236191087639692204715663382),(657,15436898419),(658,15705333875),(660,111230030891126848917733406),(661,69521278227975674916429849),(679,1010267275345448851108805279782),(682,8634112177563386011744),(686,623996742093032377854448730280),(690,126458199097358),(716,8080367511959618904086),(718,517973337956999210),(719,103371422700243762840789017),(720,12618554848791562485782),(721,428),(727,12987070844371909402653),(728,131956428898385),(730,13577348635934797389872),(734,50032745373715),(736,1121528812326428718),(743,9150593986733705986141),(748,74961665939322517894914128),(751,16443400306),(755,15235440754),(756,15235178610),(757,14161436786),(758,124808731189362),(759,3800421137435416846353),(772,819734300642762767),(775,12618117929805699014681),(785,58830046847058),(786,9335137998014544150709),(790,1117019165787865203),(795,10589548074587539562552),(796,111834272426527470155358258),(798,1693419988130267192),(804,8892344070006086434985),(809,1711436585663037500),(811,1711436585126035516),(814,1049465718582886446),(821,1585333595798208599),(823,347),(832,86446682424454196249681951),(835,222652312666118),(836,224851335921670),(838,1914056233065988110),(841,3514655),(843,851248505401106459),(846,109412398879118454434881627),(851,3383583),(853,623992510004023387682637668382),(855,213310893555784),(856,3547423),(858,8634058079942031892511),(863,579421831557904821954267234335),(868,563016481593032760),(871,463901001343385614),(872,2744623),(876,9335115471219240435867),(879,309521584070549423609117614102),(882,37783396492990289057349692),(883,3547447),(885,8633895941007986835498),(888,13208332681418425950255),(890,1288077325875011610),(891,6510313560),(892,1053963273782313164),(894,1053968764359983142),(900,47832447180831),(904,871585959133844652189983449175),(905,47832447049742),(906,6936868843000473018281953585455155),(907,3514703),(909,3187027),(912,3579064714900986707990),(913,12618036865013211652127),(916,3514711),(923,3514715),(925,8634112174271494750222),(927,1134992877668802648),(930,1139531664017686696),(931,3514721),(936,86871284777103),(937,9335169523761758765171),(944,1135037413930541228),(945,3449191),(947,8080637785666051260531),(949,103371643899066700337438802),(956,1103499570611110003),(959,126997284249623),(960,15100747792),(969,13577920662914649423920),(970,819734302857355290),(979,563016481593065532),(984,420),(985,424),(1007,1099002567986659442),(1019,517970588104065111),(1023,8855419025868774957083),(1024,9335169523761758806131),(1026,6510280784),(1027,963870386419859479),(1030,68009604453651418717520008),(1041,2951812344557387202574),(1054,517972787932479526),(1055,121510666264714),(1089,76171219020328988810018988),(1093,63779392733266),(1095,6510313552),(1101,13356478657134496407594),(1114,136901614207129),(1115,3481959),(1116,463901001410535438),(1119,3154370582),(1123,1504255606821888014),(1130,121504357154906),(1132,1139543212648317130),(1137,3449143),(1140,106394770402113081545195617),(1142,139103322218696),(1143,3481903),(1144,9298244509318241820880),(1150,3209985700644520189978),(1152,3547439),(1156,139103053766856),(1157,9150593984536427307062),(1167,2892111),(1169,8523377664426363838487),(1170,13356496678136987934762),(1171,1053968771272564778),(1173,1053968771273023603),(1175,104580126879701933228777498),(1178,108207494967663784778072111),(1184,8633787858466026315806),(1188,343),(1193,3449203),(1195,9298244509318241452204),(1196,1053962723422060682),(1198,8486484158686758821927),(1204,1918659564040838266886),(1205,32340684347767820887670790),(1206,9298275992726473170974),(1207,3416435),(1208,8634062633022300250250),(1212,66526963794007),(1213,213856219643910),(1214,13651153631026661179442),(1222,2039894),(1223,8892393616199057277072),(1224,129207784038539),(1226,1139543212648317098),(1233,2040035),(1235,1859767),(1238,193522167455817),(1242,3481963),(1243,139104060407989),(1250,3416427),(1252,8080642289266014240910),(1258,8855491084563197567006),(1270,10551947485560401289245),(1279,11437373169657520209951),(1280,12617969311018801094687),(1283,4169446095848346984465),(1288,9298244509318241714380),(1303,129207784521837),(1306,12618009843415447429145),(1318,9335174027361318961352),(1337,15906463915),(1340,1085496717980950733),(1342,1630361895557636173),(1346,132506990739537),(1358,9298244509318174744777),(1385,1288077325875011598),(1397,12618090910408166268998),(1406,648596970684858415),(1413,1824007878944710662),(1425,120960977551507),(1430,1058470171877130378),(1443,1135011021960085660),(1444,1135011021960126620),(1445,98416425255046),(1448,1135039063399309484),(1457,986404327542382734),(1460,963870386017198219),(1464,129207784546474),(1466,1504258906229702670),(1475,10603585551),(1477,711653962940539014),(1488,15436791879),(1490,123159598211216),(1524,1085491220020134100),(1527,1053962170175938590),(1534,12322888965331752443921),(1538,1117015867252736089),(1540,136345415245849),(1547,968361341395034254),(1554,1134986279256858705),(1562,100615985488010),(1565,9298240006267967209642),(1575,8634089657373004750986),(1576,9150404784419448447030),(1610,1085496717511073962),(1623,111225787635561995961163824),(1629,111829881547431942942285874),(1631,1085497268072161425),(1642,96768164479022),(1648,9150233632238566301712),(1650,12322934004626560786446),(1655,16106922065),(1656,9664061455),(1664,134702188298408),(1667,64684246680382504472526987),(1668,9298244509318241558704),(1671,119857237205085),(1682,9298244509318174343337),(1688,138548934877277),(1702,136351656902713),(1706,8486322008206566809616),(1717,1139543212648112304),(1722,1121528814205796521),(1725,96766553079847),(1726,2039922),(1735,28110587807869520008265734),(1745,12618608891985211834390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fdc29786331115 0x11b428c88b707de 0xccc43388750f66 0xa4c054c85910e6) (w 0x5d401a809710f6 0x170200dc01b002e 0x59c2758c3b174a 0xb6424c81a10cbe)) (q (w 0x13540448003058a 0xafc15c83150a46 0x5d40cb808b0692 0xe00b814b0036) (w 0xec48483351645 0x5a406a80210b62 0xb2c24b84010036 0x1a406082f50296))) (q (q (w 0x141201ac01716c6 0x42c01f83230706 0xa3439f819d088a 0xdc0bd88b5006a) (w 0x125c0348821146a 0xf9406080b516c6 0x7a419089590596 0x211400d811f064e)) (q (w 0x168c39487170296 0x35f4001801702ea 0x12142cc40358036 0x32401bc84501de) (w 0x11744ac820107ca 0xc01a8007011a 0xd600b814b02ea 0xb444ac83e50e29)))) (q (q (q (w 0x47c2aa832703be 0xccc43a88270296 0x168c3948873108a 0xc00d8d7d02ea) (w 0x22a001c035002e 0x11442954035809a 0xfe03480548077 0x5d4001803502f2)) (q (w 0xc841774055802e 0x154064804101d6 0x168c39488450076 0x35f400b800302ea) (w 0xec02040558036 0x5e40648d7d0077 0x154394808d08ba 0x5d4422801b0b46))) (q (q (w 0x35f2020c003002e 0x156001801b009a 0xee06480ed0075 0xc02080550861) (w 0x35f400b8175108a 0x96c06340418036 0x39406b80dd06a2 0xb431187170e6e)) (q (w 0x21d42d1855501de 0x209c02683ef0fee 0x35f4439833310ce 0x5d442280030082) (w 0x187c00d862f002e 0x25c419040038036 0x9543244017832e 0x23c1ae84c716a2))))) (q (q (q (q (w 0xb1420282e30342 0xc541a48b7105b2 0x82400b811f05de 0x5e29180030c5a) (w 0x6e265813b0935 0x98c168897d02b1 0x4640af82fd0392 0xff400d81df109a)) (q (w 0x1ec44a983e50006 0xbbc0cb841b12b2 0xb600b80090412 0xda411d8239005d) (w 0xeac3b088f106c2 0x10f401680c317d2 0x6c0f4843f0872 0x65c20d895907fa))) (q (q (w 0x5c00482ef0412 0xffc24c40178006 0x179c1e2402d898e 0x17b414d404184d2) (w 0x8841ca830d0606 0x10417d80250482 0xafc15c831507ae 0x9600181970692)) (q (w 0x682020c1ed00d5 0x944198844103a2 0xe44054055862a 0x2262f581e480d7) (w 0x5c01285210082 0x23602c80548117 0x814006808b093e 0x5c01285210082)))) (q (q (q (w 0x1114394876a8117 0xe0c1cb85150b46 0x25641f284cb0936 0x2d6627849a812f) (w 0x2134427816f11a9 0x3246d140bd8942 0xd6c11c8369005e 0x11dc2ae80c31422)) (q (w 0xeac146819d017a 0x111405a84cd0992 0xbf42d187290ed6 0xb423e84ff0392) (w 0x1c04b895907ca 0xc1f68845004a 0x17ac00b808b03d2 0x94045800712b2))) (q (q (w 0x220c5f4402d802e 0x1a4035402f8186 0x5c1f68845005a 0x22c00389590112) (w 0x249200bc017004a 0x134495402583be 0x2052035c017005b 0x3352044c813026e)) (q (w 0x22e4ab855d03aa 0x212c40580651099 0x1ac17780a3108e 0x26d42d187170d26) (w 0x19600b804d0f66 0x1fca035c26b0dd5 0x2114423882113da 0x168c349831b07da)))))) (q (q (q (q (q (w 0x28e0b08270812f 0xc204bc0971015 0xfb41bf884500d2 0x2112018c5a30d26) (w 0x1c5c21640398072 0x25a05ec8450b46 0x28c0d080170062 0x2f2018c1e900ca)) (q (w 0x202c018825507da 0x7a403280a30342 0x38c07082748063 0x25c0348d7a812f) (w 0x1ac418409795a6 0x1941f6406b904a 0x168c3498096817b 0x213c0358845065a))) (q (q (w 0xc40ef8065017a 0x7b40cb8017070a 0x203c4ea816280d7 0x215205ec815103a) (w 0x213c429884b195e 0x92c42682250eee 0x5c01880bd00d6 0x2082018c19703be)) (q (w 0x168c1968693012e 0x202c12b83ed108a 0xc40f480a30342 0x2fbc073406b80ca) (w 0x22c03480391026 0x17bc3e14039908a 0xf94425880b1042 0xa1c0b082a30fbe)))) (q (q (q (w 0xe41ac82570342 0xc41f6884500d6 0x5c0cb81e90a42 0x17a417c403180ca) (w 0x79418a81f50342 0x79400b8043038e 0x1e0201cc0650062 0x21343f9838b140e)) (q (w 0x1ffc0c94043908e 0x1a4c0e5880b0086 0x84410b40438b46 0xdcc0b185b50b7a) (w 0x213426780150afe 0x1ddc423884b10aa 0x213c2d18693044a 0xe4021880b1042))) (q (q (w 0x98c42980170006 0x19401881c703ca 0x172c1dc873a802b 0x17a41ef806905f2) (w 0xe5402a841107da 0xc418a81e5002a 0x20b200ac01700ca 0x205a00bc82b0226)) (q (w 0x13f43e140318112 0x112c068818d0073 0x43400188211016 0xbf40af4015802a) (w 0x2134023805a8087 0x1c5c49288471096 0x1343d989b50b46 0x1a4c22581710126))))) (q (q (q (q (w 0x1343d889530b46 0x12b418e40479016 0x112c0c6880680cb 0x226422806b8f2a) (w 0x22e0b886f50c11 0x7600e801f0131 0x7e422810d00d5 0x204a035cba10165)) (q (w 0x1dc18140978d56 0x65c15f857b05b2 0x211439186808147 0x2d426580170c3a) (w 0x1ca43498479031a 0x8244ac83e50b46 0x148c051811f03be 0x1dac42240b38006))) (q (q (w 0x2112061c44508d6 0x2cc068861d1b46 0x47c0ef84cb002e 0x25641f280c3016a) (w 0x28c10485a30e52 0xc400180150a46 0x77c06180b50996 0x1ca44ac811f07ca)) (q (w 0xc00a80a30b46 0x29a00bc2090a46 0x148c0cb82bf132a 0x155c1d540318336) (w 0x7240fe8be90a1e 0x3040d087290186 0x95c2d183e50802 0xc407989590836)))) (q (q (q (w 0x82400b819b0c3a 0x7a00bc003002a 0xc00a80170c3a 0x7e01680179016) (w 0x7c0f2826302e5 0x134233896f002a 0x5c023401f802e 0x15200bc01f021a)) (q (w 0x7e23389c5004a 0x5600a80171af9 0x1f744298ba10c1d 0x168c3948845002f) (w 0xc41081750306 0x60c001402d802a 0x1dc5a34031802a 0xb1415f82b902fe))) (q (q (w 0x15ec2628d7d006a 0xb400a80031346 0x52c0d44035832e 0x544d18035008f) (w 0x33943e14035805a 0x2d8c42780691096 0x61410489590836 0x5d442285a30e2e)) (q (w 0x5d45b4827c809b 0xb40268d7c80ab 0x13600a80350006 0x8ec4ab8647005d) (w 0x3045b1840101aa 0x66c6be811f0836 0x2564001802d02ea 0xd400a803100aa))))))) (q (q (q (q (q (q (w 0x94177402f809a 0x5d401f801e804b 0xb401a8d7d005e 0x4341a1401f802a) (w 0xd400f814b005f 0xb46be801502ea 0xcbc2918990802b 0x8c1a482bf018a)) (q (w 0x7e0cb80150006 0xb60a6814f0019 0x7c00a80030046 0x6a4291846c8047) (w 0x7e00f80150046 0x177a011c62b0029 0x2d453986611002 0x256400184cb0936))) (q (q (w 0x10c13d403183da 0x14840208031002a 0x106c2364035803e 0x540f680350012) (w 0x106a01ac01f0046 0x7940f88767011a 0x7c0118035018a 0x249c2364035802a)) (q (w 0x77c01a801f002a 0x98c3158638807f 0x1ec44a9803503ca 0x7c00a803f018a) (w 0xfe30f8014806b 0x106028826703c9 0xd600a861f0069 0x1ecc4da80311249)))) (q (q (q (w 0x77c00f801508da 0x6840fe82bc8063 0x7c40b2823904ae 0x8c4ac841b0176) (w 0x7b40f4801508da 0x6cc11c855c8047 0x8c492404d83d2 0x1ecc4da81df0062)) (q (w 0x7c00a803508da 0x7945a481108047 0x16a018c2cf038e 0x211c1b984cf0b7a) (w 0x1c5c349884b109a 0x202c3d989b50b46 0xecc020803100ab 0xd4236801f0046))) (q (q (w 0x5430f80150006 0x5c4008844a8063 0x214a008c5a30d26 0x1ecc45b862b00d6) (w 0x11b400f8015006b 0x1de437c4041802a 0xc0a684cb04fe 0x15401881fb003e)) (q (w 0x18ac236801f0842 0x15600a80030082 0xc8425c80391015 0x134018810d029a) (w 0x5400f804100aa 0x3241ac8164809b 0x13404b844b0072 0x104236862b00aa))))) (q (q (q (q (w 0x5400f81e9035e 0x110201cc031021a 0x168c349817100d2 0x14404181c2809b) (w 0xce401987c280a3 0x1a42ea8a7d0696 0x17cc3d3807d108a 0x714315801102e2)) (q (w 0x212c426885310aa 0x1a4c08682fd1016 0x22dc11287970b46 0x1ec44a987b3136a) (w 0x14401881c308da 0x7c01c80410766 0xc2a001c003002a 0xc0ad81f1072a))) (q (q (w 0xc400a80390082 0x8c0f24003807e 0x56c031832e8023 0xc00a806d0022) (w 0x11c01740118082 0x440a581750a46 0x187c00a846d0006 0x27b44234003802a)) (q (w 0x1fcc40580119042 0x7e0678002802b 0x168c34980050029 0x7b420d884502be) (w 0xafc0e482fd0c4e 0x100400d40238006 0x1fcc422801112b2 0x7b400180050c4e)))) (q (q (q (w 0x57c15f85a30d26 0x7c15f82fd1016 0x4bc42340058046 0x722008c84d10aa) (w 0x7940018129000a 0x7cc0f48070800b 0x7cc0f480d9032e 0x61c256401b832e)) (q (w 0x38c4ff822d1a9a 0x106c05e80151042 0x1a4c1418627108a 0x6c19686e70b46) (w 0x98c0ef819703da 0x4200ac003000a 0x54060884f12b2 0x140f681df0036))) (q (q (w 0x4a40014011832e 0x9543a840118022 0xc0108301002b 0x4417783150692) (w 0x7e29d82408037 0xae40d080218442 0x4400d8303062a 0x954180401b8006)) (q (w 0xbbc004808f0036 0x4400183490412 0xbdc18a81a08037 0xbe02181c68047) (w 0x6e00d80110046 0xc0414180150881 0xc00d819d036e 0xc0948011000a)))))) (q (q (q (q (q (w 0x21243a085ae800b 0x2b4c35388550fe6 0x335403488531016 0x1b92008cd090a72) (w 0x21544248d31089e 0x209c25e86e4802b 0x20bc41887ef1216 0xc612b8d248037)) (q (w 0x7b400186270835 0x4b40084033832e 0x6840b582fd0036 0x21140f481970062) (w 0x20844a48a008023 0x2a741d58be9088a 0x100420288450022 0x256403a83e50066))) (q (q (w 0x7b40f480050006 0x682008c1971016 0x7a4138862703a6 0xe635f88308037) (w 0x2264446813f10dd 0x5ac31388450156 0x72417e880b0022 0x149400d80310342)) (q (w 0x7a40018005032e 0x6e35a880a8023 0xd0a01fc553067d 0x1063f98847022a) (w 0x2092021c9791021 0x10402140478dd6 0x206c26f87128083 0x23b412480470082)))) (q (q (q (w 0xc842be81bf007e 0x1d140ae86630942 0x74c07b81a11a02 0x140018627108a) (w 0x65c29281e903be 0x2152020c01103e6 0xcc31388450036 0x1401881a102ba)) (q (w 0x10400881e90006 0x7e40d04011832e 0xc0028423062a 0x1974684401b8022) (w 0x8c0e38315072a 0x6c00180110846 0x160018129000a 0x168c3498089013d))) (q (q (w 0x189c4058011908a 0x6e002810d0006 0x202a011c6270005 0x12e4018c8450f2a) (w 0x53419081bf0c4e 0x6c002810d0006 0x1fbc03d88268067 0x211422580e31246)) (q (w 0xc840df803e8083 0xfe00181390492 0xfc08680890081 0xc31381d30342) (w 0x65c292801b03d2 0xd1200dc033000a 0x189c422801b0cde 0x65c002810d0006))))) (q (q (q (q (w 0xc6401c401b8066 0x6c01188451016 0x65c002810d0066 0x211a00dc0030252) (w 0x12011c85500a6 0x118c424402d805a 0x109440640338b62 0x15bc0c786610ea6)) (q (w 0xcc2658409092a 0x189c42280950e96 0x98418f81db0a7e 0x50408682f70446) (w 0xc4c0028279029a 0x9c429801d0052 0xc00d81bf0882 0x8840324033805a))) (q (q (w 0xe425682b48073 0x9e401683130066 0x6c00280030282 0xce29d8098805b) (w 0x434405853b0099 0x1400d802d0352 0x14a41cc402d8006 0x110401380870022)) (q (w 0x1ddc00681bf0c4e 0x53c13c824b044a 0x140868003029a 0x8c2008c02d0036) (w 0x140868003068e 0x168c39b86930022 0xd141184027805a 0x442d18737004e)))) (q (q (q (w 0x140868003005a 0x164c11781a08023 0x20346a68636804f 0xa8442a80150be6) (w 0x353447e401585fa 0xa644248821101a 0x13bc00a81c304c6 0x96404586a70e82)) (q (w 0x214c31388451016 0x34014801d0342 0x9e41ac847b004e 0x5040a6814f192a) (w 0x442118005021a 0x9a00ac0030036 0x7c0d4401d85ee 0xc002801b002a))) (q (q (w 0xd645c58032803f 0x1400a81a9003e 0x202a00fc0110006 0xdac3c486b10116) (w 0x21140b581c304c6 0x12ac42986270342 0x7c18981bf02a6 0x540d48517003a)) (q (w 0x442118005021a 0xc200ac0030036 0x43413c83590c4e 0xc00d8011000a) (w 0x4431383428023 0x140868003002a 0xc31480030252 0x4630d8002800b)))))))) (q (q (q (q (q (q (q (w 0x16001861b0009 0x7a4000c0010251 0xad200ac0050006 0xac17b83030042) (w 0xc002801502ea 0x5d401582f7005e 0x4a40018005002a 0x67c00040158006)) (q (w 0x560028003002a 0xc0f4849d0019 0x6e0028143028e 0x1400180150002) (w 0xaa000c0030c36 0x2aa00ac17503f2 0xbdc0e382fd03ee 0x7a44298015023e))) (q (q (w 0x6c00881750056 0x140ba80030056 0x18a400181290002 0x12c0b840018006) (w 0x2e1c42588210007 0x1a4c405855f0746 0x4600080058b46 0x2132001c00308a9)) (q (w 0x212c42988210612 0x4442787b3116e 0x78403c40158002 0x24d437e85470262) (w 0x20840d58011109a 0x193400a880b1096 0x213c00087b3116e 0x99438f821a802b)))) (q (q (q (w 0x38c4b586890d3a 0x7ac03c809301be 0x7140d5823f0a8e 0x212c42a884d126a) (w 0x271441087b3116e 0x14405846712de 0x160008015109e 0x25ac13285f70141)) (q (w 0x4c403c809301be 0x24d40d5854b107a 0x212c4298821109a 0x254c3d988b71016) (w 0x1fc00040158f62 0x168c34980028037 0x99416182ae8007 0x1a1c0d38198803b))) (q (q (w 0x37c0f581e30a32 0x115436780030126 0x744a987b3116e 0x1fc3d888e30356) (w 0x1a242a7401f8002 0x24c06f81cd03d6 0x254c22a88b90d9e 0x22dc0d585310f62)) (q (w 0x223403f80218f66 0x42d5801f017e 0x1c6c58583f6803f 0xd542a687570eba) (w 0x1b2431e812b081e 0x1e5c0d282ab055a 0x9e06f85f3044a 0x25ac16381cd0c79))))) (q (q (q (q (w 0x9c00e8235046e 0x2b4c0b8809301be 0x1e5c2d1869308aa 0x238c3d988ef044a) (w 0x17cc43f87b112a6 0x7c442888700fe 0x25a200fc5ab0002 0x76400985870092)) (q (w 0x25aa009c6cf0b3a 0x741378013066e 0x6ac0d386f10bae 0x206c40a881d1282) (w 0x22dc00f881312da 0x1ec44a988e30f66 0xe4c6c740138002 0xbfc14587a70ca6))) (q (q (w 0x6441e401d815e 0x5c4230801d035a 0x1e942d1869308aa 0x1f43d889530bae) (w 0x8943cb87b3116e 0xc28c80208033 0x762d5800380fe 0x35ac1dc824b1045)) (q (w 0x77c0d08d7506da 0x26542c988d9149a 0x1eca00fc2f30002 0x7440540218d1a) (w 0x4400280130c5e 0x202a009c0011096 0x16ac000862f0006 0x212c009864d002a)))) (q (q (q (w 0x20840008011000a 0x23640fd86d88007 0x1603389950b26 0x1dfc22a40118a46) (w 0x208440580030036 0x137408d866a8007 0x20bc42288271216 0x18a4001401398a2)) (q (w 0x6e3158002802b 0x145200ec61f0005 0x2dd41b683b90832 0x36c0c440278172) (w 0xe8c5d081d7008a 0x212c5c38853108a 0x74014c5a30e2e 0x542af80010036))) (q (q (w 0x5401a401b9016 0x6e00d8003003a 0x8ca00cc0191115 0x211412580b90da2) (w 0x18ac1b681df0a16 0x23644ca800500ce 0x17d405040058002 0x8344bd82630d5e)) (q (w 0xa5c4d68007001e 0x168c3a3885300c2 0x132c0138844801f 0x1a5c0e340278206) (w 0x9c44d884703be 0x2944e2800f1092 0x119c2308717021a 0x7142d188bf03ae)))))) (q (q (q (q (q (w 0x148c42a8005109a 0xa2002c84b0002 0x62007c55f0c56 0x17cc007884d038a) (w 0x2e1c4258853000a 0x400d8003054e 0x402001c01d002a 0xc4054005800e)) (q (w 0x3e0e5822a8007 0x560c080811a0d 0x77c00cccf10041 0x5e200dc22905de) (w 0x760008afd1696 0x6c005820d0012 0x1c8200dc0030002 0x1f741af8cef08a2))) (q (q (w 0x60421488491742 0x86001861b131a 0x3417882190329 0x4001801d15fa) (w 0xbbc0ef8378804f 0xb7c01380090053 0x186c00d80030002 0x6e00080210452)) (q (w 0x52c09a8d0f111d 0x842d8824d0036 0x186c4c680030002 0x67c105401b8c3e) (w 0x9e14882ef0506 0x457e8c170019 0xa42015c00305be 0x72016c001003a)))) (q (q (q (w 0x77c17781e50016 0x8a430d800306f2 0xa2017c0010042 0x8401780090452) (w 0x542010c0010c36 0x6c00180210296 0x16642cf401b8c3e 0x1ca41af87dd08a2)) (q (w 0x8641088490b46 0x86200dc01b0159 0xa6005818115fa 0x6e000801b0239) (w 0x17c02b89c90ecd 0xbe00182ef001a 0xb7c00a861b0139 0x4017861d001a))) (q (q (w 0x8442240318006 0xc018861d0052 0xb7c00640218002 0x271401280318006) (w 0x96313802f08ce 0x176410783c919c1 0x540bc80ff02f6 0xc177800d00ae)) (q (w 0x944228021005e 0xd7c2cc40159092 0x8407e8c05108a 0x400180150052) (w 0x90c00785ce804b 0x353401282a90dee 0x6c07e8c05108a 0xc00a80290042))))) (q (q (q (q (w 0x5dc3a240258002 0xb41dc84a1061e 0x201437b82a90522 0x2114005802505ba) (w 0x8400d80fd180a 0x400180150052 0x401080fd0c5a 0x209c16487e2804b)) (q (w 0x3f4422802510f6 0x401080150052 0x146c3ec40158006 0xdc2cc844908a2) (w 0x1d8c19686e7108a 0xa3c4c740218f62 0x401080c9010a 0x268c53c861b03be))) (q (q (w 0x6c30e87670ae2 0xc00a800905de 0x7c141828c8043 0x5e412f8069033a) (w 0x604076817b131e 0x1d9c53c85710042 0x24177817d0002 0x6c4d1861d002a)) (q (w 0x34c6aa401f8006 0x1a442a823712ba 0x240401d8179010a 0x19c2d1832d0e52) (w 0x18744d18845003e 0x77c00d80010c36 0xc00a800905de 0x86367884a803f)))) (q (q (q (w 0x5e403486271042 0xbbc0ef800101f6 0x682012c0030012 0xbe12e8cbf0c4a) (w 0x170c1f081b9067d 0x18b4017839104be 0x5f400d80010a16 0x1d9c2b8857306fa)) (q (w 0x1662017c00905de 0x2140c080c9180a 0x30940394033908a 0x8f201ac2d70fa6) (w 0x353460285990d92 0x1e5c277801302f6 0xd42d182250e8e 0x1d9c1b688450066))) (q (q (w 0x149c31640138012 0x4012802f0026 0x6c00a85ab0006 0x2a142ec4013803e) (w 0x19c2c9800f0a6e 0xaa2007c01b0002 0x1c42017c845180a 0xbe422802f0302)) (q (w 0xbc033800f0a45 0x168c3a380fd108a 0xc000801f0026 0x1c00080270036) (w 0x3e42480150012 0x26c25840138c56 0x5e40ca81a1051a 0xa418b81c1043a))))))) (q (q (q (q (q (q (w 0xcbc14080f50122 0x1f2a00ac001001a 0x18a446387c501ce 0xdb403485a30e2e) (w 0x3e4042876702f2 0x4c0a480150012 0x4e007801b0006 0x18200ac71111d1)) (q (w 0x7e007861f0c52 0x2192014c9a700cd 0x5442b8863048e 0x18ac2d187470052) (w 0x4c00f80f9010a 0xc30f855f0b56 0x4e424800f0036 0x14314861f02a9))) (q (q (w 0x400982dd001e 0x56054887a800b 0x18a4315861f00c2 0x1f1c65d87c4803f) (w 0x254c02783c90f96 0xf430f80150f62 0x1a431585a30e2e 0x214148817904c6)) (q (w 0x18a400f800701f2 0x4c00280030002 0x91c42a4005801e 0x444248853108e) (w 0x52c2d5861d0c4e 0x157c001801b000a 0x1c0668844800f 0x140a58135021a)))) (q (q (q (w 0x24bc42640078006 0x168c39b8849108e 0x52c09a810d000e 0xbba002c003000a) (w 0xaa003c02700ae 0x18ac0028003030a 0x460c28afc801f 0x614002401396c6)) (q (w 0xd0400c40158006 0x79428881df0ae2 0xb9c1608015003a 0x1400080310026) (w 0x4e001800f0292 0x30d4008c01102f1 0x400781490026 0x1682009c0050006))) (q (q (w 0x1ca406487dd1812 0x8a200cc8450b46 0x6e291837900ce 0x400d861b0031) (w 0x6e2138be88033 0x128441f8a2f0cad 0xde422282290036 0x1e9430d852300ba)) (q (w 0x3240028225053e 0x442a80b10176 0xbf40ef8019051a 0x740bc80b703ca) (w 0xb7c422801515fa 0x3c00180010062 0x33c412240198026 0x168c38b88450f86))))) (q (q (q (q (w 0x6e00080290c52 0x15e402c82cd02f1 0xaec1708b47044e 0xc00d800d0316) (w 0x5e2006c015001e 0x3400580f515fa 0x40098019002a 0xb24429400d8006)) (q (w 0xc0bf800c801f 0x1b7c429400d800a 0x1f7442a835f108e 0x3f400040139a9a) (w 0x3fc00381788033 0x400680030032 0x2c00a802c800f 0x1e0068003000e))) (q (q (w 0x159404e836d0ecd 0x18ac0c28cf10c52 0xc002800d000e 0x3d4008400d8002) (w 0x4003800d0016 0x1f72003c0050006 0x1a005c821001e 0x33c42b2400d804a)) (q (w 0x20846788020801f 0x186c0c280010023 0x2417781df000a 0x211200dc003000e) (w 0x3600d800d0016 0x2bac1b68767108d 0x115c3948ba1001e 0x211442985a30c52)))) (q (q (q (w 0x614004862b0fba 0x14003800d0c3e 0x12003c0010006 0x1e00380030306) (w 0x148c59681df0021 0x51c000861f0c36 0x5400180070296 0x2114313884a8013)) (q (w 0x20840058cf11172 0x7ec2bc400b8452 0x1bc1c089b7091e 0x400584210b26) (w 0xc003814b028e 0x2e0028009002a 0x8a411287770f25 0x400586290052))) (q (q (w 0x5400180070296 0x4c08e400b8012 0x8c3f9400d8296 0x18ac42285a30e6e) (w 0x4004800b001a 0x1c0a58135021a 0x3f41a140098006 0x4004814b021a)) (q (w 0x140c18003000e 0x166be80038006 0x5a003c0030251 0x21143ee884b022e) (w 0xc000812907da 0x11b400288531042 0x1c2442240098006 0x202c41080010032)))))) (q (q (w 0x22001c00308da 0x118a005c0030302 0x214c1e48bfd123e 0x2114424884b0f86) (w 0x14000800b0032 0x240018183000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h80 h95 h96 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567254 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3958,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1064,Z2097,(R Z2991 u50 50)⟩,⟨⟨Z328,Z4154,Z328,Z328⟩,Z1280,Z2285,Z3319⟩,⟨Z565,Z1507,Z2446,Z3639⟩,⟨(R u80 Z808 80),(R (R Z1900 u97 97) u103 103),Z2756,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4035 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),(R u98 Z2157 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z402,(R u82 Z1331 82),Z2329,Z3445⟩,⟨Z631,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1948 98),Z2795,Z3866⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4063,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2216 123),(R Z3096 u59 59)⟩,⟨(R u65 Z452 65),Z1397,Z2351,Z3517⟩,⟨Z654,(R (R Z1793 u97 97) u103 103),Z2647,Z3758⟩,⟨(R Z966 u81 81),(R u39 Z2016 39),Z2901,Z3902⟩⟩,⟨⟨⟨Z261,Z4121,Z261,Z261⟩,(R Z1234 u96 96),Z2243,(R (R Z3224 u125 125) u128 128)⟩,⟨Z530,Z1464,Z2371,Z3575⟩,⟨(R u80 Z699 80),(R u98 Z1837 98),Z2706,Z3801⟩,⟨Z1025,(R Z2059 u103 103),(R u123 Z2942 123),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1071 u81 81),(R Z2114 u97 97),Z3003⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,(R u18 Z1290 18),(R Z2300 u61 61),Z3327⟩,⟨(R Z590 u16 16),(R Z1522 u32 32),(R Z2458 u16 16),Z3665⟩,⟨(R u80 Z816 80),(R u34 Z1906 34),Z2767,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z2170,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u1 Z421 1),Z1344,Z2333,Z3462⟩,⟨Z637,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2597,Z3722⟩,⟨Z934,(R u39 Z1965 39),(R Z2805 u114 114),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4070 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),Z2226,Z3111⟩,⟨Z512,Z1404,Z2357,Z3536⟩,⟨Z659,Z1799,Z2655,Z3763⟩,⟨(R u18 Z972 18),(R u39 Z2020 39),(R (R Z2909 u119 119) u128 128),Z3909⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,Z1245,Z2254,(R Z3228 u125 125)⟩,⟨Z536,(R (R Z1473 u31 31) u61 61),Z2380,Z3582⟩,⟨Z724,(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3808⟩,⟨Z1038,Z2067,(R u123 Z2953 123),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3972,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u34 Z2122 34),(R Z3013 u114 114)⟩,⟨⟨(R Z349 u103 103),Z4162,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z1303 18),Z2311,Z3335⟩,⟨Z620,Z1534,(R u80 Z2476 80),Z3682⟩,⟨(R (R u80 Z826 80) u96 96),(R u34 Z1917 34),(R Z2779 u50 50),Z3848⟩⟩,⟨⟨⟨Z146,Z4049,Z146,Z146⟩,(R (R Z1151 u31 31) u55 55),(R Z2191 u59 59),Z3083⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2338,Z3467⟩,⟨Z645,Z1754,(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨(R Z940 u17 17),(R (R u39 Z1981 39) u55 55),Z2877,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4076 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1204 u32 32),Z2230,(R Z3198 u61 61)⟩,⟨Z518,Z1423,Z2362,Z3542⟩,⟨Z665,(R u34 Z1810 34),Z2678,Z3787⟩,⟨(R u82 Z997 82),Z2031,Z2922,Z3916⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4132,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1254,Z2262,(R u63 Z3265 63)⟩,⟨Z546,Z1490,(R u63 (R u39 Z2390 39) 63),Z3596⟩,⟨(R (R Z748 u16 16) u31 31),(R u39 Z1855 39),Z2736,Z3816⟩,⟨(R Z1046 u17 17),Z2077,Z2965,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R u98 Z2145 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u80 Z387 80),Z4167,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3392⟩,⟨Z626,Z1546,Z2499,Z3688⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1936 98),Z2787,Z3859⟩⟩,⟨⟨⟨Z176,Z4056,Z176,Z176⟩,Z1156,(R u123 Z2199 123),Z3090⟩,⟨(R u65 Z446 65),(R u123 Z1383 123),Z2343,Z3493⟩,⟨Z650,Z1766,(R u123 Z2629 123),Z3741⟩,⟨Z953,Z2011,(R Z2883 u55 55),Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4115,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,Z2235,(R Z3202 u61 61)⟩,⟨Z524,Z1447,Z2367,Z3560⟩,⟨Z671,(R u98 Z1827 98),Z2691,Z3794⟩,⟨(R u82 Z1008 82),Z2054,(R (R Z2935 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨Z317,Z4138,Z317,Z317⟩,Z1267,Z2268,(R u63 Z3270 63)⟩,⟨Z555,(R (R Z1497 u95 95) u125 125),(R u63 (R u39 Z2399 39) 63),Z3632⟩,⟨(R (R Z776 u95 95) u111 111),Z1872,(R (R Z2750 u119 119) u125 125),Z3829⟩,⟨Z1053,(R Z2088 u33 33),Z2971,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3959,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1065,Z2102,Z2992⟩,⟨⟨Z329,Z4155,Z329,Z329⟩,(R Z1285 u81 81),Z2294,Z3321⟩,⟨Z567,Z1508,Z2449,Z3641⟩,⟨(R u80 Z810 80),(R (R Z1901 u97 97) u103 103),Z2757,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),(R u98 Z2160 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z406,(R u82 Z1332 82),Z2330,Z3451⟩,⟨Z632,(R u98 Z1735 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3718⟩,⟨Z917,(R u98 Z1950 98),Z2799,Z3868⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,(R Z1178 u119 119),(R Z2218 u111 111),(R u123 Z3099 123)⟩,⟨Z460,Z1398,Z2354,Z3521⟩,⟨Z656,(R (R Z1794 u97 97) u103 103),Z2652,Z3759⟩,⟨(R Z967 u81 81),(R u39 Z2017 39),Z2904,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z262,Z4122,Z262,Z262⟩,Z1235,Z2249,(R (R Z3225 u125 125) u128 128)⟩,⟨Z531,(R (R Z1469 u31 31) u61 61),Z2374,Z3577⟩,⟨(R u80 Z700 80),(R u98 Z1838 98),Z2710,Z3803⟩,⟨Z1027,(R Z2060 u103 103),Z2947,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3966 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u81 81),(R Z2115 u97 97),Z3004⟩,⟨⟨Z340,Z4159,Z340,Z340⟩,(R u18 Z1293 18),(R Z2302 u61 61),Z3328⟩,⟨Z615,(R Z1526 u32 32),(R Z2459 u16 16),Z3670⟩,⟨(R u80 Z818 80),(R u34 Z1910 34),Z2768,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2172,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u1 Z423 1),Z1349,Z2335,Z3463⟩,⟨Z638,Z1746,Z2598,Z3724⟩,⟨Z935,(R u39 Z1969 39),Z2859,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4073 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2227,(R Z3123 u128 128)⟩,⟨Z513,Z1410,Z2358,Z3538⟩,⟨Z660,(R u34 Z1800 34),Z2656,Z3764⟩,⟨(R u18 Z974 18),(R u39 Z2021 39),(R (R Z2910 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨Z302,Z4128,Z302,Z302⟩,Z1247,Z2255,(R Z3229 u128 128)⟩,⟨Z539,Z1478,Z2381,Z3589⟩,⟨Z735,Z1850,(R (R Z2724 u55 55) u61 61),Z3809⟩,⟨Z1039,Z2070,(R u123 Z2954 123),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u34 Z2125 34),(R Z3015 u114 114)⟩,⟨⟨Z363,Z4163,Z363,Z363⟩,(R u18 Z1306 18),Z2320,Z3337⟩,⟨Z621,Z1535,(R u80 Z2479 80),Z3683⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1922 34),Z2781,Z3849⟩⟩,⟨⟨⟨Z158,(R (R Z4050 u32 32) u96 96),Z158,Z158⟩,(R (R Z1153 u31 31) u55 55),(R Z2193 u59 59),Z3085⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),Z2339,Z3488⟩,⟨Z646,(R u39 Z1763 39),(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨Z948,(R (R u39 Z1982 39) u55 55),(R Z2880 u55 55),Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4077 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,Z2231,(R Z3199 u61 61)⟩,⟨Z519,Z1424,Z2363,Z3543⟩,⟨Z666,(R u34 Z1811 34),Z2679,Z3789⟩,⟨(R u82 Z998 82),Z2051,Z2932,Z3917⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4135,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1256 u17 17),Z2265,(R u63 Z3266 63)⟩,⟨Z547,(R Z1494 u95 95),(R u63 Z2394 63),Z3598⟩,⟨(R (R Z749 u16 16) u31 31),(R u39 Z1866 39),Z2745,Z3817⟩,⟨(R Z1048 u17 17),Z2080,Z2966,(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u98 Z2148 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u80 Z388 80),(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3422⟩,⟨Z627,(R Z1547 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3697⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2788,Z3860⟩⟩,⟨⟨⟨Z187,Z4059,Z187,Z187⟩,Z1158,(R u123 Z2204 123),(R Z3092 u59 59)⟩,⟨(R u65 Z447 65),(R u123 Z1387 123),Z2344,Z3495⟩,⟨Z651,(R Z1770 u33 33),(R u123 Z2635 123),Z3745⟩,⟨Z960,(R u39 Z2013 39),(R Z2884 u55 55),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2239,Z3220⟩,⟨Z525,Z1452,Z2368,Z3561⟩,⟨Z691,(R u98 Z1828 98),Z2692,Z3797⟩,⟨(R u82 Z1009 82),Z2056,(R (R Z2938 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4139,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1268,Z2269,(R u63 Z3272 63)⟩,⟨Z556,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3633⟩,⟨(R u80 Z804 80),(R Z1877 u33 33),(R (R Z2752 u119 119) u125 125),Z3830⟩,⟨Z1057,(R Z2089 u33 33),Z2972,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3960,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1069,Z2103,Z2997⟩,⟨⟨Z331,Z4156,Z331,Z331⟩,(R Z1286 u81 81),(R Z2297 u61 61),Z3323⟩,⟨Z575,Z1509,Z2452,Z3651⟩,⟨(R u80 Z812 80),(R (R Z1904 u97 97) u103 103),Z2761,Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R u98 Z2163 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),Z2331,Z3458⟩,⟨Z633,(R u98 Z1736 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3719⟩,⟨Z922,Z1955,(R Z2802 u114 114),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4068 u32 32) u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1179 u95 95) u119 119),Z2223,(R u123 Z3100 123)⟩,⟨Z472,Z1402,Z2355,Z3524⟩,⟨Z657,(R (R Z1795 u97 97) u103 103),Z2653,Z3760⟩,⟨(R Z969 u81 81),(R u39 Z2018 39),(R (R Z2906 u119 119) u128 128),Z3907⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4123,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1239,Z2250,(R (R Z3226 u125 125) u128 128)⟩,⟨Z532,(R (R Z1470 u31 31) u61 61),Z2375,Z3578⟩,⟨(R u80 Z701 80),(R u98 Z1839 98),Z2719,Z3805⟩,⟨Z1032,Z2064,Z2948,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3970,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1074 u81 81),Z2117,Z3007⟩,⟨⟨Z343,Z4160,Z343,Z343⟩,(R u18 Z1297 18),Z2307,Z3331⟩,⟨Z618,Z1532,(R Z2460 u16 16),Z3675⟩,⟨(R u80 Z821 80),(R u34 Z1911 34),(R Z2776 u50 50),Z3845⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,Z2174,(R u123 Z3068 123)⟩,⟨(R u1 Z424 1),Z1355,Z2336,Z3464⟩,⟨Z639,(R u39 Z1751 39),Z2604,Z3725⟩,⟨Z936,(R u39 Z1971 39),Z2872,Z3881⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4074 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,Z2228,Z3177⟩,⟨Z515,Z1414,Z2359,Z3539⟩,⟨Z663,(R u34 Z1801 34),(R Z2670 u50 50),Z3765⟩,⟨(R u18 Z983 18),Z2025,(R Z2911 u128 128),Z3913⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4129,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1248,Z2257,(R u63 Z3235 63)⟩,⟨Z543,Z1479,(R u63 Z2385 63),Z3591⟩,⟨(R Z746 u16 16),Z1852,(R (R Z2726 u55 55) u61 61),Z3810⟩,⟨Z1043,Z2074,Z2958,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u34 Z2128 34),(R Z3016 u114 114)⟩,⟨⟨(R Z374 u16 16),Z4164,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3339⟩,⟨Z622,Z1536,(R (R Z2482 u111 111) u128 128),Z3684⟩,⟨(R (R u80 Z829 80) u96 96),Z1929,Z2782,Z3854⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,(R (R Z1154 u31 31) u55 55),(R Z2195 u59 59),Z3087⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),Z2341,Z3489⟩,⟨Z647,(R u39 Z1764 39),(R (R Z2620 u55 55) u59 59),Z3738⟩,⟨Z949,(R (R u39 Z1983 39) u55 55),(R Z2881 u55 55),Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4078 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,Z2232,(R Z3200 u61 61)⟩,⟨Z521,Z1436,Z2364,Z3546⟩,⟨Z669,(R u34 Z1813 34),Z2680,Z3791⟩,⟨(R u82 Z1000 82),Z2052,(R (R Z2933 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4136,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1260 u17 17),Z2266,(R u63 Z3267 63)⟩,⟨Z550,(R (R Z1495 u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3613⟩,⟨(R u80 Z751 80),(R u39 Z1867 39),(R (R Z2747 u119 119) u125 125),Z3823⟩,⟨Z1051,Z2083,Z2968,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3980,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),(R u98 Z2151 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨(R u80 Z393 80),(R u82 Z1325 82),(R Z2327 u125 125),Z3428⟩,⟨Z628,(R Z1552 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3703⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2793,Z3861⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4060,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1161,(R u123 Z2210 123),(R Z3093 u59 59)⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),Z2345,Z3496⟩,⟨Z652,Z1781,(R u123 Z2640 123),Z3747⟩,⟨Z961,(R u39 Z2014 39),Z2897,Z3897⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4119,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2240,Z3222⟩,⟨Z528,Z1453,Z2369,Z3572⟩,⟨(R Z692 u16 16),(R u98 Z1829 98),(R Z2697 u114 114),Z3799⟩,⟨(R u82 Z1011 82),Z2057,(R u123 Z2940 123),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4140,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1273,Z2276,Z3317⟩,⟨Z557,Z1500,(R u63 (R u39 Z2402 39) 63),Z3635⟩,⟨(R u80 Z805 80),Z1886,Z2753,Z3832⟩,⟨Z1058,Z2091,Z2978,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3964,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1070 u81 81),Z2109,Z2998⟩,⟨⟨Z332,Z4157,Z332,Z332⟩,Z1288,(R Z2299 u61 61),Z3325⟩,⟨(R Z588 u16 16),Z1510,Z2456,Z3661⟩,⟨(R u80 Z814 80),Z1905,Z2762,Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),Z2166,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u1 Z420 1),Z1341,Z2332,Z3460⟩,⟨Z634,(R u98 Z1739 98),Z2594,Z3721⟩,⟨Z926,(R u39 Z1962 39),(R Z2804 u114 114),Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4069 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1180 u95 95) u119 119),Z2224,(R u123 Z3105 123)⟩,⟨(R Z506 u66 66),Z1403,Z2356,Z3525⟩,⟨Z658,(R (R Z1798 u97 97) u103 103),Z2654,Z3762⟩,⟨Z970,(R u39 Z2019 39),(R (R Z2907 u119 119) u128 128),Z3908⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4124,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1242,Z2252,(R (R Z3227 u125 125) u128 128)⟩,⟨Z534,(R (R Z1471 u31 31) u61 61),Z2377,Z3579⟩,⟨(R u80 Z713 80),(R u98 Z1840 98),(R (R Z2721 u55 55) u61 61),Z3806⟩,⟨Z1037,Z2065,(R u123 Z2952 123),Z3936⟩⟩⟩,⟨⟨⟨⟨Z88,Z3971,Z88,Z88⟩,Z1076,(R u34 Z2119 34),Z3010⟩,⟨⟨(R Z348 u103 103),Z4161,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1299 18),Z2309,Z3333⟩,⟨Z619,Z1533,(R u80 Z2474 80),Z3680⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z1916 34),(R Z2778 u50 50),Z3847⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,Z1141,Z2179,Z3071⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2337,Z3465⟩,⟨Z643,(R u39 Z1752 39),(R (R Z2615 u55 55) u59 59),Z3726⟩,⟨Z937,(R (R u39 Z1979 39) u55 55),Z2873,Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4075 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1201,Z2229,Z3194⟩,⟨Z517,(R Z1415 u32 32),Z2361,Z3540⟩,⟨Z664,(R u34 Z1802 34),(R Z2673 u50 50),Z3786⟩,⟨(R u18 Z985 18),Z2028,Z2912,Z3914⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4131,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1251,Z2261,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z545,Z1481,(R u63 Z2388 63),Z3593⟩,⟨(R (R Z747 u16 16) u31 31),(R u39 Z1854 39),Z2732,Z3813⟩,⟨(R Z1044 u17 17),Z2076,(R Z2963 u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),(R u34 Z2134 34),(R Z3017 u114 114)⟩,⟨⟨(R Z379 u16 16),Z4165,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3341⟩,⟨Z624,Z1545,Z2488,Z3686⟩,⟨(R u18 Z891 18),(R u98 Z1932 98),Z2783,Z3858⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,(R (R Z1155 u31 31) u55 55),(R Z2196 u59 59),Z3088⟩,⟨(R u65 Z443 65),(R u123 Z1382 123),Z2342,Z3491⟩,⟨Z648,(R u39 Z1765 39),(R u123 Z2622 123),Z3739⟩,⟨Z950,(R (R u39 Z1984 39) u55 55),(R Z2882 u55 55),Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,Z2233,(R Z3201 u61 61)⟩,⟨Z522,Z1440,Z2365,Z3559⟩,⟨Z670,(R u98 Z1826 98),Z2690,Z3793⟩,⟨(R u82 Z1007 82),Z2053,(R (R Z2934 u59 59) u61 61),Z3919⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4137,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1262,Z2267,(R u63 Z3269 63)⟩,⟨Z551,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3620⟩,⟨(R u80 Z752 80),(R u39 Z1868 39),(R (R Z2748 u119 119) u125 125),Z3826⟩,⟨Z1052,(R Z2086 u33 33),Z2969,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4019 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),(R u98 Z2154 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u80 Z396 80),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3439⟩,⟨Z630,(R u34 Z1719 34),Z2525,Z3706⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z2794,Z3864⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1167,(R u123 Z2212 123),(R Z3094 u59 59)⟩,⟨(R u65 Z450 65),Z1394,Z2349,Z3500⟩,⟨Z653,Z1782,(R Z2643 u119 119),Z3756⟩,⟨Z962,(R u39 Z2015 39),Z2898,Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),Z2242,Z3223⟩,⟨Z529,Z1455,Z2370,Z3574⟩,⟨(R Z695 u16 16),(R u98 Z1836 98),Z2700,Z3800⟩,⟨Z1023,(R Z2058 u103 103),(R u123 Z2941 123),Z3929⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4153,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1274,Z2283,Z3318⟩,⟨Z562,Z1506,Z2435,Z3637⟩,⟨(R u80 Z807 80),Z1898,Z2755,Z3833⟩,⟨Z1063,Z2096,(R Z2990 u50 50),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
