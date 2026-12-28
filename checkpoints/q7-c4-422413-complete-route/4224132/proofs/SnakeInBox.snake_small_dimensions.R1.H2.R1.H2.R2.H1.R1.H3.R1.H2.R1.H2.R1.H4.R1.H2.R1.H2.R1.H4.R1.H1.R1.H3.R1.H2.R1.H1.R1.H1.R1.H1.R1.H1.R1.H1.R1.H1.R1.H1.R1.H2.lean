import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1360112928808026126) (lf 103972048106303450790821912) (lf 3391773)) (node (lf 3154239495) (lf 170427993702438) (lf 1585337443753328720) (lf 3318163)) (node (lf 10805780617) (lf 696397) (lf 139104396091597) (lf 117657945423896)) (node (lf 10847144912192706764806) (lf 114912656949392) (lf 16712114409) (lf 133055537627226))) (node (node (lf 10134610055) (lf 62126769446929) (lf 67626072694811) (lf 3408175)) (node (lf 1543675923) (lf 16711606425) (lf 1908841) (lf 3309929)) (node (lf 102814874558611) (lf 5436416071) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 3288670247) (lf 981902380739747986) (lf 68727731888189) (lf 3288670247))) (node (node (lf 900812294652559497) (lf 132504104607889) (lf 999920078253801626) (lf 3277117)) (node (lf 7748434236364146507923) (lf 67624059232283) (lf 132506789159081) (lf 3424633)) (node (lf 121506840682651) (lf 181424519471114) (lf 134706483716275) (lf 105565599039546)) (node (lf 102816082665643) (lf 16443449557) (lf 8658067577) (lf 102816082665643))) (node (node (lf 13624369291) (lf 133603213631667) (lf 121510733455517) (lf 3342663)) (node (lf 5838659591) (lf 35738222026797) (lf 130857723248842) (lf 3539327)) (node (lf 88521156264080) (lf 13758980237) (lf 139104664576213) (lf 138551351017536)) (node (lf 7315365933) (lf 118211661586583) (lf 3293443) (lf 7315365933)))) (node (node (node (lf 9799024774) (lf 1071953480082833550) (lf 119311441666201) (lf 3408159)) (node (lf 79174434898054) (lf 12282388647) (lf 16242229475) (lf 3473761)) (node (lf 1946378259) (lf 1745101) (lf 1135039063399170220) (lf 133051108442136)) (node (lf 100616656707719) (lf 63228026200147) (lf 8389615731) (lf 133056342933606))) (node (node (lf 13355901063) (lf 106114751783081) (lf 122610379350227) (lf 3522863)) (node (lf 5570224147) (lf 12953395353) (lf 66528037642313) (lf 3375473)) (node (lf 120409073885339) (lf 14027399367) (lf 1085498367919390896) (lf 1425454)) (node (lf 1384615) (lf 5973385299) (lf 114852675792889672658288700) (lf 1384615))) (node (node (lf 1812062219) (lf 1466419) (lf 6241869909) (lf 3440961)) (node (lf 99516339658901) (lf 67623924883483) (lf 1117020816129196200) (lf 3219847)) (node (lf 990879889489084556) (lf 119860459298954) (lf 134156727894194) (lf 126456320278586)) (node (lf 11611234443) (lf 9003002018649834406036) (lf 8658034801) (lf 11611234443))) (node (node (lf 95117487743115) (lf 1089971177462849682) (lf 139103053717661) (lf 3162451)) (node (lf 100615582834823) (lf 68723570860061) (lf 130857051963562) (lf 102264245534736)) (node (lf 160532187676712) (lf 14832738445) (lf 139104933028021) (lf 1966192)) (node (lf 15906218155) (lf 972895731106496662) (lf 3482023) (lf 15906218155)))) (node (node (node (lf 1543626759) (lf 62125695688749) (lf 977398781112287384) (lf 3522847)) (node (lf 1187857) (lf 12953510069) (lf 1612345848116068390) (lf 3228003)) (node (lf 50031738724379) (lf 1468229558448218118) (lf 1958119) (lf 102265050841116)) (node (lf 127005875364007) (lf 12470512453668838203410) (lf 8255332411) (lf 136355548954736))) (node (node (lf 40133852274697) (lf 132504104607919) (lf 121510733439131) (lf 3424567)) (node (lf 10403094675) (lf 864791196094234776) (lf 136905372803303) (lf 3506545)) (node (lf 981870491076804746) (lf 14564335817) (lf 67627817787475) (lf 1490998)) (node (lf 15637815465) (lf 5973385237) (lf 16980541676) (lf 15637815465))) (node (node (lf 5033517067) (lf 32439284424723) (lf 68725718605853) (lf 3547567)) (node (lf 1677910035) (lf 11585104749883086422042) (lf 16040960171) (lf 3391869)) (node (lf 19193348118) (lf 6241787981) (lf 68727597867123) (lf 138550948364346)) (node (lf 12550758539) (lf 1540279456911474710) (lf 8657969217) (lf 12550758539))) (node (node (lf 112711552966797) (lf 7852171315) (lf 1135028616763703452) (lf 3424599)) (node (lf 118209782145159) (lf 95509714816837451367415836) (lf 1639371844329504812) (lf 126453501706256)) (node (lf 12081004712) (lf 5436448785) (lf 1135043461982617780) (lf 119861129461846)) (node (lf 1062946280693907596) (lf 8120901719) (lf 3244301) (lf 1062946280693907596)))) (node (node (node (lf 9597689991) (lf 62126769446959) (lf 1794139) (lf 3326245)) (node (lf 7674638247921714299016) (lf 12953510041) (lf 1071984270166999206) (lf 3424615)) (node (lf 6107127819) (lf 117661167575174) (lf 62129454063665) (lf 119857237147676)) (node (lf 1035927981531660455) (lf 133605361377491) (lf 68727732084829) (lf 138555109113976))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 122610245001371) (lf 3359035)) (node (lf 14161207443) (lf 1531963) (lf 136904835915945) (lf 3309941)) (node (lf 51131384569883) (lf 14564270217) (lf 67627683307571) (lf 131953610063926)) (node (lf 1400875) (lf 14564368595) (lf 1056891) (lf 1400875))) (node (node (lf 10403045515) (lf 102816619602099) (lf 6241755165) (lf 3293509)) (node (lf 47832447000599) (lf 12550750362) (lf 16040878283) (lf 3408255)) (node (lf 88521223381137) (lf 7315496973) (lf 13724936101522781667380) (lf 126456722931776)) (node (lf 4094009387) (lf 122610110881991) (lf 3195139) (lf 4094009387))) (node (node (lf 1140973579) (lf 12148170901) (lf 193520221225040) (lf 3359067)) (node (lf 1261056275853262868) (lf 1441222253865304112) (lf 16175177901) (lf 100065759117336)) (node (lf 56628540153895) (lf 12396716465226405969936) (lf 1693423836756607080) (lf 136353804124246)) (node (lf 25841409253391) (lf 5973385241) (lf 3490073) (lf 25841409253391))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 136903762043093) (lf 3490077)) (node (lf 9961448974183116652550) (lf 170427993702422) (lf 1859683) (lf 3375457)) (node (lf 14563942553) (lf 178126521466952) (lf 139104396091565) (lf 119856968712216)) (node (lf 100617059377319) (lf 131955422757008) (lf 16712114393) (lf 136354072559706))) (node (node (lf 11208351879) (lf 106114751783085) (lf 12765696388745191374922) (lf 3440943)) (node (lf 1812111379) (lf 12953493657) (lf 66528037642343) (lf 3244397)) (node (lf 120407060603027) (lf 5973286983) (lf 132507057856721) (lf 138548935098396)) (node (lf 7046766631) (lf 1089988771796639890) (lf 68727329235005) (lf 7046766631))) (node (node (lf 1138699) (lf 7084346957107568115856) (lf 990912328639266970) (lf 3350935)) (node (lf 10182981059645284720658) (lf 32439015923739) (lf 136904835670185) (lf 3449251)) (node (lf 121506572230797) (lf 14698520779) (lf 134706483585203) (lf 1523770)) (node (lf 11745468587) (lf 16443482325) (lf 8658067569) (lf 11745468587))) (node (node (lf 13624500363) (lf 133602945163411) (lf 139103053766861) (lf 3162443)) (node (lf 5838921751) (lf 35738222026781) (lf 130857723248810) (lf 83572547584016)) (node (lf 105563922071704) (lf 14832771277) (lf 139104664576181) (lf 1753174)) (node (lf 7315234829) (lf 122609976533143) (lf 3326211) (lf 7315234829)))) (node (node (node (lf 1105927) (lf 1071952929991475342) (lf 136903762043033) (lf 3440927)) (node (lf 95667176464522) (lf 12282388631) (lf 1892455) (lf 3490145)) (node (lf 1946378251) (lf 14228750536) (lf 1974511) (lf 136349643374616)) (node (lf 127005875314855) (lf 63228026216531) (lf 8389615707) (lf 136354877866086))) (node (node (lf 13356032135) (lf 97318524493969) (lf 122610379350219) (lf 3277107)) (node (lf 3422773267) (lf 16711688361) (lf 66528037642281) (lf 3441009)) (node (lf 120409073868947) (lf 14564270279) (lf 1085498367650955440) (lf 131953073193006)) (node (lf 15637749927) (lf 6241820755) (lf 114852675792889672121417788) (lf 15637749927))) (node (node (lf 2885804043) (lf 32439284441139) (lf 6241869901) (lf 3473729)) (node (lf 117108525703317) (lf 11585104750433446281258) (lf 1117024664621220008) (lf 3244411)) (node (lf 990878240020267148) (lf 1679437) (lf 134156727763122) (lf 131953878499386)) (node (lf 102816082649227) (lf 1761367) (lf 1056889) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 1089973376486105234) (lf 139103053652125) (lf 3277139)) (node (lf 118207768879239) (lf 68723839311925) (lf 1941613) (lf 105562780467216)) (node (lf 1417385) (lf 15906480269) (lf 1135043461982863540) (lf 1982578)) (node (lf 11879686285) (lf 999917878962077846) (lf 3514795) (lf 11879686285)))) (node (node (node (lf 4764852231) (lf 35737416622121) (lf 1117012018962530456) (lf 3178789)) (node (lf 44533509398543) (lf 12282405017) (lf 1612345298024710182) (lf 3260771)) (node (lf 3959644179) (lf 127008023060679) (lf 1958063) (lf 105563585773596)) (node (lf 127005338427527) (lf 120410953392339) (lf 8255135803) (lf 138554572243056))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 121510733373595) (lf 3473719)) (node (lf 12013707411) (lf 1116998272919437480) (lf 132506789404873) (lf 3539313)) (node (lf 981886983751221386) (lf 15638077641) (lf 67627817787443) (lf 117659958689846)) (node (lf 1384585) (lf 7852499029) (lf 16980541660) (lf 1384585))) (node (node (lf 10403029131) (lf 63225878470707) (lf 8389369941) (lf 3178821)) (node (lf 1677910023) (lf 102816351084699) (lf 15906660555) (lf 3416479)) (node (lf 19193348110) (lf 7315529805) (lf 68727597867093) (lf 1572928)) (node (lf 837765199746654346) (lf 1540279456911376406) (lf 1056833) (lf 837765199746654346))) (node (node (lf 918828891648401546) (lf 4094074901) (lf 1135028616763637916) (lf 3490135)) (node (lf 819738705199775878) (lf 1581121) (lf 1639378441399271468) (lf 131951059927056)) (node (lf 1368103) (lf 7583965257) (lf 2039929) (lf 126458199326806)) (node (lf 1433647) (lf 5973401625) (lf 3244303) (lf 1433647)))) (node (node (node (lf 10134560903) (lf 62125695688721) (lf 67626206978131) (lf 3211559)) (node (lf 7674638256168252850316) (lf 16711688375) (lf 8781695141208057757862) (lf 3457383)) (node (lf 6107389979) (lf 126457260597382) (lf 13577380161132188991568) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 120410953375891) (lf 68727732084797) (lf 1035923583082487942))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 120410684874907) (lf 3391803)) (node (lf 12013756563) (lf 33539064487963) (lf 128108608430249) (lf 3342709)) (node (lf 10478164980977407000588) (lf 15638012041) (lf 13651140117479000129586) (lf 133053121708086)) (node (lf 32438747504683) (lf 14832804051) (lf 25636634746) (lf 32438747504683))) (node (node (lf 11476787339) (lf 133602945179827) (lf 8389369885) (lf 3342661)) (node (lf 3691175955) (lf 102816283967642) (lf 16040878251) (lf 3441023)) (node (lf 106113677893785) (lf 14027432139) (lf 139104933028083) (lf 131954281152576)) (node (lf 7315234859) (lf 122610110881943) (lf 3227907) (lf 7315234859))) (node (node (lf 1140973575) (lf 16443154611) (lf 193522637176920) (lf 3391835)) (node (lf 1261056275853262856) (lf 175930450911280) (lf 16980484301) (lf 102264782405656)) (node (lf 30239724199943) (lf 132505178579089) (lf 1693423836756607064) (lf 138552827412566)) (node (lf 1360113478899417126) (lf 8120901705) (lf 3522841) (lf 1360113478899417126))))) (node (node (node (node (lf 1204359) (lf 1071953480082866342) (lf 119311441764505) (lf 3522845)) (node (lf 96216999387275) (lf 170427993604118) (lf 23757471843) (lf 3408225)) (node (lf 7969714099905612644488) (lf 1679561) (lf 132507057627309) (lf 126454038577176)) (node (lf 96218610196615) (lf 131955422724240) (lf 16712016089) (lf 138553095848026))) (node (node (lf 13355835527) (lf 97318524526737) (lf 12765696388745191374874) (lf 3457327)) (node (lf 3422724115) (lf 16711688373) (lf 66527500755017) (lf 3309933)) (node (lf 102814874558603) (lf 5973352521) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 3288670217) (lf 1089990970819895442) (lf 68726792364093) (lf 3288670217))) (node (node (lf 1006739467) (lf 8855301943827497320616) (lf 999919527894007962) (lf 3375425)) (node (lf 10182981059645553156114) (lf 67623924949035) (lf 1117024664621465768) (lf 3539321)) (node (lf 720662262378037388) (lf 13758980235) (lf 133605898215603) (lf 117660227125306)) (node (lf 102815948431499) (lf 14832803989) (lf 1056893) (lf 102815948431499))) (node (node (lf 9887797121270329483274) (lf 133603213598867) (lf 121510733389981) (lf 3342667)) (node (lf 100615582834835) (lf 68723839311931) (lf 130857723052202) (lf 95667175669776)) (node (lf 105563922071696) (lf 15906513101) (lf 134706483601589) (lf 1785946)) (node (lf 11879686315) (lf 999917878962176198) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 136903762026649) (lf 3473695)) (node (lf 95667176464518) (lf 12282290327) (lf 1612345848116297798) (lf 3514795)) (node (lf 3959660571) (lf 1630279) (lf 16175194343) (lf 138548666662936)) (node (lf 127004935774343) (lf 63228026183699) (lf 8389615675) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 122610379350171) (lf 3326259)) (node (lf 5570256915) (lf 16711688345) (lf 13282160193960348811304) (lf 3457393)) (node (lf 120409073868939) (lf 15638012103) (lf 1990771) (lf 102266795671606)) (node (lf 1450153) (lf 5704933397) (lf 139104664527069) (lf 1450153))) (node (node (lf 5033287691) (lf 63225610018867) (lf 8389369947) (lf 3506497)) (node (lf 954862087250813074) (lf 11585104750433446281242) (lf 16040960227) (lf 3277179)) (node (lf 990879889489035404) (lf 5436448843) (lf 133605831098546) (lf 133053390143546)) (node (lf 12550791339) (lf 48934106587159) (lf 8658034753) (lf 12550791339))) (node (node (lf 95118293082253) (lf 4094074931) (lf 1135028616763703500) (lf 3342675)) (node (lf 118209782161559) (lf 68723839311917) (lf 68727060930637) (lf 1179664)) (node (lf 1482921) (lf 1712209) (lf 1117027414004367540) (lf 2031736)) (node (lf 15906250925) (lf 999917328870719638) (lf 3547567) (lf 15906250925)))) (node (node (node (lf 2617434119) (lf 62125695688745) (lf 1117012018962432152) (lf 3260709)) (node (lf 6493974569610265067656) (lf 16711606453) (lf 128108608643271) (lf 3342691)) (node (lf 6107127827) (lf 118210990497927) (lf 16040911023) (lf 1277980)) (node (lf 127005875298439) (lf 133605092925651) (lf 13946297033705831219258) (lf 136355683172466))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 122610245066955) (lf 3506487)) (node (lf 10403111059) (lf 1116992775226982552) (lf 132506789404841) (lf 3391859)) (node (lf 1286173) (lf 14027399305) (lf 64329148555347) (lf 119858981978166)) (node (lf 1908905) (lf 6241820693) (lf 16980476124) (lf 1908905))) (node (node (lf 11476770955) (lf 63225610002451) (lf 6241820701) (lf 3195205)) (node (lf 3691192343) (lf 12550815914) (lf 15906660523) (lf 3359103)) (node (lf 19193315342) (lf 5436448781) (lf 68727597867061) (lf 117660629778496)) (node (lf 1417261) (lf 122610110882003) (lf 3162371) (lf 1417261))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 14967070935) (lf 3539287)) (node (lf 963853893275631750) (lf 1441222253865304112) (lf 16980517101) (lf 136349106503696)) (node (lf 30239724216359) (lf 5436416017) (lf 66528306077785) (lf 131955757547606)) (node (lf 26941189349391) (lf 66526426882073) (lf 3178773) (lf 26941189349391)))) (node (node (node (lf 11208302727) (lf 62126769446957) (lf 51133398278171) (lf 3309867)) (node (lf 7674638256168252850312) (lf 12282306713) (lf 1071984270166769830) (lf 3506535)) (node (lf 50031738707987) (lf 126458200121478) (lf 13577380161132188991536) (lf 131951865233436)) (node (lf 1035927981128999046) (lf 133605092909203) (lf 68727732019293) (lf 1035927981128999046))) (node (node (lf 756688309946753158) (lf 132504104607913) (lf 999920078253867210) (lf 3506491)) (node (lf 14161240211) (lf 67624059232307) (lf 136905372803273) (lf 3252619)) (node (lf 10478164998020038606868) (lf 8560262142083443769480) (lf 13651140117478999998514) (lf 136351656640566)) (node (lf 32438747488267) (lf 16443416787) (lf 1958111) (lf 32438747488267))) (node (node (lf 13624270987) (lf 133603213615283) (lf 105181121517887267174711324) (lf 3162439)) (node (lf 5838659603) (lf 102816283967642) (lf 16040681643) (lf 3473791)) (node (lf 106113677893777) (lf 14832738507) (lf 136905641320661) (lf 133053792796736)) (node (lf 4094042157) (lf 122609976631495) (lf 3260675) (lf 4094042157))) (node (node (lf 3154255887) (lf 2007221) (lf 193522637176912) (lf 3490139)) (node (lf 10805780631) (lf 12953460897) (lf 16980484269) (lf 105563317338136)) (node (lf 56628540203047) (lf 132505178546321) (lf 1693423836756508760) (lf 126458467762266)) (node (lf 1360113478899417102) (lf 5973286937) (lf 3244315) (lf 1360113478899417102))))) (node (node (node (node (lf 1204363) (lf 1071953480082866318) (lf 136903762043081) (lf 3359007)) (node (lf 96216999387271) (lf 1396146124410372118) (lf 16309346531) (lf 3440993)) (node (lf 1269787) (lf 1745097) (lf 139104127393965) (lf 131951596797976)) (node (lf 127005338443943) (lf 1728595) (lf 136905574121688) (lf 131956831289446))) (node (node (lf 11208417415) (lf 132503030849709) (lf 12765696388745191309338) (lf 3506479)) (node (lf 3422740499) (lf 16711590041) (lf 66527500754985) (lf 3285391)) (node (lf 120407060603019) (lf 5436416009) (lf 1085498367919587504) (lf 105564793733166)) (node (lf 11879653543) (lf 1744981) (lf 114852675792889672658419804) (lf 11879653543))) (node (node (lf 2885787659) (lf 8855234388183685070992) (lf 1810525) (lf 3408193)) (node (lf 86321931657363) (lf 67623924949019) (lf 1080992019110232232) (lf 3187075)) (node (lf 990879889489084564) (lf 14698504331) (lf 134156727894226) (lf 119859250413626)) (node (lf 12550774955) (lf 16443416725) (lf 8658067521) (lf 12550774955))) (node (node (lf 86321394720907) (lf 837769598330101906) (lf 139103053766813) (lf 3342673)) (node (lf 118207768879251) (lf 68723570860077) (lf 129757540335786) (lf 100065222246416)) (node (lf 105563922038928) (lf 15906611405) (lf 139104933028053) (lf 1884262)) (node (lf 11611234445) (lf 999917878962176150) (lf 3449251) (lf 11611234445)))) (node (node (node (lf 4764803079) (lf 35737416622125) (lf 136903761928345) (lf 3490079)) (node (lf 95667109314694) (lf 100617260679318) (lf 1612345848116297766) (lf 3539297)) (node (lf 6107144219) (lf 1468220762355195910) (lf 16175194287) (lf 100066027552796)) (node (lf 100617059360903) (lf 12470512451469814947858) (lf 8255332443) (lf 133057014022256))) (node (node (lf 1122313) (lf 106114751783057) (lf 121510733439179) (lf 3359031)) (node (lf 5570453523) (lf 16711491737) (lf 13282196226605859799080) (lf 3482023)) (node (lf 837755303000948874) (lf 13490512009) (lf 67627817787491) (lf 105565330604086)) (node (lf 11879653513) (lf 7852466261) (lf 139104597410012) (lf 11879653513))) (node (node (lf 2885902347) (lf 63225878454323) (lf 6241869853) (lf 3522881)) (node (lf 1237015) (lf 11585104750433446215706) (lf 16040960203) (lf 3375485)) (node (lf 1812127759) (lf 7315497035) (lf 2007157) (lf 136351925076026)) (node (lf 11745452171) (lf 1540279456911474758) (lf 1056881) (lf 11745452171))) (node (node (lf 112710479126669) (lf 3557187605) (lf 995415378645057692) (lf 3359063)) (node (lf 118209782145171) (lf 68723839311901) (lf 68727060930605) (lf 119856431841296)) (node (lf 1482925) (lf 7583965261) (lf 1135041812513849524) (lf 2064508)) (node (lf 15906218125) (lf 1777753) (lf 3383707) (lf 15906218125)))) (node (node (node (lf 4765048839) (lf 35737416622097) (lf 1117012018828214424) (lf 3309861)) (node (lf 7674566190327676371080) (lf 12953510057) (lf 1071984270166999238) (lf 3359079)) (node (lf 3959644171) (lf 127008023044231) (lf 1974385) (lf 117658213859356)) (node (lf 819750800968704134) (lf 133605361361107) (lf 2072701) (lf 138554706460786))) (node (node (lf 110512261111943) (lf 132504104607917) (lf 122610245066907) (lf 3522871)) (node (lf 12013723795) (lf 1116998272785121432) (lf 136904835915977) (lf 3424627)) (node (lf 33537051025429) (lf 15638143177) (lf 64329148424243) (lf 126456051843126)) (node (lf 15637749897) (lf 7852433429) (lf 139104597410012) (lf 15637749897))) (node (node (lf 13624254603) (lf 11289920815357093109778) (lf 8389369933) (lf 3227973)) (node (lf 5838675991) (lf 12550815898) (lf 15906463915) (lf 3383707)) (node (lf 157231907782670) (lf 7315628109) (lf 13724918087124272185396) (lf 119859653066816)) (node (lf 3288703019) (lf 119311441748119) (lf 3187075) (lf 3288703019))) (node (node (lf 1171471) (lf 1482931) (lf 14967062742) (lf 3342681)) (node (lf 1253401) (lf 175930450911292) (lf 16175177933) (lf 138548129792016)) (node (lf 56628003282983) (lf 7583965201) (lf 13872528070710125199448) (lf 133055269191766)) (node (lf 26941189316623) (lf 8120901717) (lf 3424537) (lf 26941189316623)))) (node (node (node (lf 13355786375) (lf 62126769446953) (lf 67626206978075) (lf 3359023)) (node (lf 7674638256168252833928) (lf 16711606441) (lf 1071983720075411622) (lf 3539303)) (node (lf 85232590957988797898440714) (lf 1646665) (lf 13577380161132188794928) (lf 133051376877596)) (node (lf 1384489) (lf 133605361344659) (lf 68727732019261) (lf 1384489))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 999920078253867162) (lf 3522875)) (node (lf 14161436819) (lf 67624059232299) (lf 136905372803241) (lf 3375481)) (node (lf 10478164998020038606860) (lf 1663051) (lf 134706483716307) (lf 138550679928886)) (node (lf 1342104577746755594) (lf 14832836821) (lf 1949918) (lf 1342104577746755594))) (node (node (lf 11476885643) (lf 102816619585683) (lf 139103053766869) (lf 3211591)) (node (lf 3691175943) (lf 35738222026805) (lf 15235375275) (lf 3506559)) (node (lf 106113677861009) (lf 15906480331) (lf 136905641320629) (lf 136352327729216)) (node (lf 7315267629) (lf 122609976631447) (lf 3285391) (lf 7315267629))) (node (node (lf 3154239499) (lf 1499191) (lf 193522637144144) (lf 3244381)) (node (lf 10805780629) (lf 12953452704) (lf 15906480301) (lf 1245208)) (node (lf 56628003266567) (lf 131955422757064) (lf 136905641238745) (lf 131956025983066)) (node (lf 1360113478899384334) (lf 8120901657) (lf 3326235) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9e10d82210e4d 0x1c9c37282190dd5 0x1c9e198830a8dcb 0x1a5a3cdc07d03f9) (w 0x1b5c30346978dae 0x188a3cfc6450f3b 0x1e8e34c87a18d86 0x128c382c3ff0e09)) (q (w 0x1e9e36b86448f4b 0x1ea63c883ff0e0d 0x193a3d5c11b02a1 0x1eb617d864f8bda) (w 0x1932382c7050f15 0x1ebe30782fb0bd6 0x1b023d8c10705ad 0x1ed632487b38d86))) (q (q (w 0x1aae36086c30d55 0xc2a3dbc487092d 0x1b5c30f47b98812 0x1ef636186868f77) (w 0x1efe23f86c18d82 0x128c2bb47c18af6 0x1df408d87488f87 0x1f1e3ce86828f8b)) (q (w 0x1f262f786d50b75 0x1a0a3e5c6d70d7d 0x1b5c36a47cd8dae 0x1f462dd86830f9f) (w 0x1b5c31c47d388fe 0x1f562f4869a8c73 0x16ec3e7c7cf0d7d 0x1f663d3861e8faf)))) (q (q (q (w 0x132a3e5c7cb0c5d 0x17b430847db8356 0x195c35e86a28fbb 0x82a279c30309e6) (w 0x5f40fd46a3839a 0x1f860dc82d88fbf 0x54c0fe87e3820e 0x187e2f786070c3e)) (q (w 0xbea3f2c53f09c1 0x113c38e47e78432 0x1b7c2dd47e98efe 0x16ec2f686e08fd7) (w 0x1abc30646118c22 0x3ac1f547ed8c4a 0x1fc608d81528fdf 0x223f9c64505f5))) (q (q (w 0xb9417a47f584ca 0x1fde13e857085eb 0x1fe6194833107d5 0x13923fdc3290635) (w 0x13e43fec20700ba 0x54a3ffc1c3044e 0x1ec40a948018fda 0x200e31285e90c1a)) (q (w 0x99a402c0d502a9 0x7a42d8480784ee 0x202e27a85249013 0x1382406c55b0a95) (w 0x1e7c0aa480f89ea 0xa8c0b8481185f2 0x205625e85869027 0x1a2a2f7c5ef0d9d))))) (q (q (q (q (w 0x206632688178d1a 0x179c318481b88fa 0x17be2f786068bcf 0x191a303c7c708f9) (w 0x19e240ec6d10da6 0x207e34186798dae 0x20863a3858b0ea1 0x182431dc6d30c75)) (q (w 0x209609280089047 0x179432d48278242 0x16ea414c6190606 0x7b417f46db8db6) (w 0xaa4409482b8b6a 0x1ee620287b8905b 0xf92417c1910409 0x206417c48318732))) (q (q (w 0x20d62f486249067 0x18ba41bc64b03fe 0x1ed42bd48398dae 0x20f641c86449077) (w 0x924166483f850a 0x210e2f586349083 0x19c2422c60f050a 0x212630588478d86)) (q (w 0x1b5c337484b87a6 0x182a426c6bf0cdf 0x17b4359484f8bce 0x210c14348518a42) (w 0x1abc36e48538c1e 0x7fc312c5bb0c4a 0x21562f686288d5f 0xc2a42bc191051d)))) (q (q (q (w 0xfc439e485988c6 0x19bc341485b8e66 0x217e36986d090bb 0x5c22f5c5eb0c1d) (w 0x88c0b848618452 0x21962c485a890c7 0x185412b85df0c55 0x18ae32983028bbf)) (q (w 0x17960b485e50c31 0x218a30cc0590415 0x17c16a48638452 0x1eec341486785ae) (w 0x21ae1cd83e690d3 0x1392436c1cd0409 0x121c271486f839a 0x21ce369867a90e3))) (q (q (w 0x1dca43ac55b0b0d 0x1d7a43bc7750962 0x18c243cc5d30b96 0x8dc17f46318f42) (w 0x21ee42581548f43 0x1c8a43ec1910415 0x1b5243fc2e505c6 0x1e9e2dd82f90f4e)) (q (w 0x22063a482e30e35 0x552441c4a30921 0x186416c48858f5e 0x14aa30cc5bd0396) (w 0xccc26447fb8ff6 0x1b7a443c5290a4e 0x183e30786df8d1a 0x1e42444c61102a9)))))) (q (q (q (q (q (w 0x14aa445c5cf0b96 0x1ab2446c331066e 0x184272488f8bd2 0x224e1b285089123) (w 0x1ada44ac21705f5 0x5bc15946b78d86 0x207417b489782d6 0x1cd40be877c903b)) (q (w 0x226e12482d49133 0xb5a44ec6bf0af9 0x191417b489f84ee 0x18c631882009143) (w 0x184c451c6c70ba9 0x1ad2452c1690002 0x1f6417c46b58da6 0x175400047d983fa))) (q (q (w 0x1f2c2be45d58bae 0x17b431f45d7850a 0x18fe0be84928bdb 0x13a2319c5e90c65) (w 0x13a23e5c05f00c2 0x15f2453c05b00ba 0x138a240c4810d82 0x17a432548a989ea)) (q (w 0x22ae0dc820a8bd3 0xf0c23748ad82e6 0x22c60e68206915f 0xbec2f4c5e90d59) (w 0x22ce2a785b28d5b 0x216245ac4f50b5d 0x22de21e885988be 0x22e6095839b0889)))) (q (q (q (w 0xa0a45dc3c10ad9 0x16ca45ec2f7107a 0x10c416c48bf84f6 0x230e22388b29183) (w 0xb32319c6330d35 0xef41d1469b84a6 0x231627585b48747 0xa02165c5ed0595)) (q (w 0x83429548c782fa 0x232e1e185b49193 0x19a632986c70cd1 0x12061bb84a30901) (w 0x1dba331c6c70cc5 0x85c37948cd8aa2 0x7cc10c872b8e56 0x1cae372872a919f))) (q (q (w 0x1a62468c3990889 0xba438946998d86 0x23561df830a91a7 0x149429481b10991) (w 0x161c13e856e8993 0x235e1fa857a8adf 0x131e2c381b5098d 0x66a314c8510c51)) (q (w 0x2146147819b8352 0xc0c00088a30ca5 0x228e2a5876a8ca7 0x92e12582511149) (w 0x94617f81ad0569 0xa3a46cc4830a91 0x98416e48db84c2 0x20a6414816891bb))))) (q (q (q (q (w 0x161a46fc3c10b5d 0xec18548e18986 0x17142e987608077 0x2396195831891c7) (w 0x11ca419c83308f5 0x11fa238c4710612 0x1a34358447386ee 0x239e1cc83e68d63)) (q (w 0x23a623183430881 0x151a3f7c7b90fdd 0x16e445e48eb8786 0x16e41f9847a917b) (w 0x130c203858691db 0x23be0da85868987 0x23c61f6832b07cd 0x1c96392807d0dcd))) (q (q (w 0x2622efc5df02d1 0x21c2479c36306d2 0x21241e848718a22 0x3c400448f582a2) (w 0x1f1c23d48f781de 0xd7421f48f982a2 0x35c0a848fb888a 0x23fe130854c91fb)) (q (w 0x15ea480c6d30c11 0x15443e7c5bb0f9e 0x24163e8847a9207 0x108c483c8730db1) (w 0x24262e2844d0b76 0xb3a485c4870a8d 0x213c0aa48239046 0xbda487c283121b)))) (q (q (q (w 0x15b2488c5c705de 0xbda489c27b0a86 0x149a41dc5cd1076 0xcbc01f4915847a) (w 0x12c4295401f803e 0x19ea48bc5bd065f 0x1284295467b9202 0x246613d82d49203)) (q (w 0x54248dc7c708fd 0x1efc2be491d821a 0x212a3dfc4a307fe 0x247e47e80d707e6) (w 0x27c04d8019007d 0x162c22684268033 0x109440f847a813f 0x16ec3078152903f))) (q (q (w 0x178c32186648c1f 0x1a2a332c0010682 0x9842a4468b8d62 0xa0c42186728d63) (w 0x9f413b854a9087 0x213e42782829243 0x1ef423d492382a2 0x1f7447e46718ce2)) (q (w 0x21240aa47bd8d1e 0x542492c3d11093 0x212c0a8491b9236 0x74446e484b81c6) (w 0x1b6636c85ba91bb 0x19ca368c6d10da6 0x1b7e1e985bb0dbe 0x249e2c986110f55))))))) (q (q (q (q (q (q (w 0xfa2494c1e903a5 0x116c482492b8636 0x24be2268904925b 0xc0a368c6d10b4d) (w 0x162c497465b8cb6 0x18be3e6862e925f 0x19ca3e6c4cd0b7d 0x7443fa46738d1a)) (q (w 0x24ce2f686e09263 0xf9249ac5bb05a2 0x193c48849378636 0x194431b49398d1e) (w 0x16ec14186e10c6f 0xf9401483e69277 0x24e649c847a8053 0x24da49ec0e30505))) (q (q (w 0x1f1c0a949378052 0x1b7636e85ba927f 0x24224a0c7d70f85 0x38c0a849098b16) (w 0x2516251848c9287 0x251e343884707a1 0x12e44a4c1a90931 0x157c12d85489297)) (q (w 0x195e32b8302929b 0xc624a7c5110b7d 0x125c4a8c4990056 0x125c3ed849e92a7) (w 0x255625885868fb7 0x16ba4abc34509cd 0x1a0c23e49598ab6 0x16ec36ac6d50dae)))) (q (q (q (w 0x256e08d84268daf 0x10f232cc6590605 0x162c2dd495d8686 0x153413d857092bf) (w 0xd0c45b49618a8e 0x13ce0ef84f292c7 0x12ba2bbc6c10aed 0x68e24684930346)) (q (w 0x5c2246c50b0b7d 0x19a41814493897e 0x19a6346867c895f 0x111233ec3bf0879) (w 0x24cc2dd4965825a 0x132628584c89267 0x16ba065c0cb0791 0x18c1a443c988be))) (q (q (w 0xb3222fc4e309c2 0xf0449b49339266 0x113436a895e92cf 0x16ec48384248dab) (w 0x257e2588524920f 0x23424b4c0610691 0xbcc39548d188ea 0x1f0e2e487c28e57)) (q (w 0x1ffa4b5c5d308fd 0x173c23947ff8a1e 0x20ce2e9883288e7 0x1fca3dfc5cb0f7d) (w 0x173c240496d8b9a 0x17862f080008903 0x22f1c5e30001 0x176c00045d98bb2))))) (q (q (q (q (w 0x62ee80008bb7 0x5a22eec61302d1 0x185c0b446138c2a 0xc0e32a830282d3) (w 0x165230ac6cb0b29 0x1b842dd45958d9a 0x180636986008b77 0x17e22fbc6c30bed)) (q (w 0x1a3430145f98d1a 0x17ee32885fa8c07 0x1972302c6510c09 0x1b242ec46178d8e) (w 0xc0e36483028bb3 0x176a328c6bd0d21 0x1af432b45db8d7a 0x195e35386928cab))) (q (q (w 0x184a000c6a70001 0x1a042f046138d4e 0x196634086588bc3 0x18b22ffc6430bfd) (w 0x190c2f1462d8c86 0x190e1de89128bc7 0x224232ec5c705e9 0x1714497468180be)) (q (w 0x1a462e286d48d1b 0x14a2349c2e305ed 0x129c41446a786ce 0x2e442844a7894a) (w 0x1f2432246bd800a 0xbe42f4851e8d87 0x15ec42683d08d8f 0x182c3d9857c8d93)))) (q (q (q (w 0x1b361dd88ea8d97 0x1b4e2a483bd0a99 0x178a36ac50d0b7d 0x1b860aa80e101ba) (w 0x2552176c2ed0bc9 0x21cc36c484d8aba 0x23ae05f83a09123 0xbea34ac5e30d29)) (q (w 0x1ed42be49138d86 0x12844b7c2fb125f 0x25c62948525041a 0x23624b9c3870a95) (w 0xe1c21f48d98492 0x23d24bac3d1020e 0x17ac0a8497781ae 0x193c17b49798fd6))) (q (q (w 0x17be2f785a692f7 0x1b224bec6cf0b51 0xaac0b846c981b2 0xbda4c0c2a512ff) (w 0x13e429449838d86 0x261e29b85a8930b 0x262627481e90a11 0x224c5c0d907a1)) (q (w 0x35c492498d8046 0x13d422f498f87ea 0x13c432c86a49323 0x20a20f0c1e109e3) (w 0x16ba277c4ef09da 0xe1c1f346a58ace 0x265627c85269327 0x17a617d85e90a41)))))) (q (q (q (q (q (w 0x114608784510849 0xb5a35ec0bf0d79 0x266608389978492 0xe3a4cdc35d09c1) (w 0x11ac18544af895e 0xe54065499d88d2 0x163c3f540cb8ac2 0x268605685e2933f)) (q (w 0xbfa46fc3bf11bd 0xc4c24b49a38482 0xcb41948524934b 0x14a41998526934f) (w 0x1ede28887b69353 0x13824d5c48712c1 0x26be28889ad890e 0x26c62b083950a8d))) (q (q (w 0x26ce12d85630a91 0xf3c1e980a90721 0x195433f845c936b 0x13dc1a184e088bb) (w 0x19fe285880a8cab 0x146c290835709e5 0x11d424643578946 0x202e40c847a89e7)) (q (w 0x25ec34749b785ee 0x127c196849892f7 0x251e4a3847a9373 0x11ea4ddc2e31065) (w 0xdb429249bd88b6 0x13d43f288b4937f 0xd7422f47e58a16 0x16c24e0c487135a)))) (q (q (q (w 0xc5c1f549c38a82 0x271e18a83ea938b 0x5424d3c9a707c9 0xcdc33f49c98c0e) (w 0x13d44d389cb8662 0x9742a449a78a16 0x14fc2d849cd8ac6 0x74409282d8939f)) (q (w 0x274e06380c093a3 0x1e9a4e7c9cf08bd 0x71c16c49d585ca 0x13b6276851a93af) (w 0x14f228dc0cf1325 0x1f224ecc249070e 0x22cc3e749db8b22 0x1194230830a9167))) (q (q (w 0x125c015819688c3 0x9dc13549dd8932 0x12f418549df851e 0x101c201830a93c3) (w 0x269625b89a493c7 0x254e24b832b12a5 0x1036207840d0615 0x1c9e1df83630e4d)) (q (w 0x15be18384bd0add 0xc2a4f2c4fd0b69 0xb9417b49e789f6 0x27ae091843e93d3) (w 0x16d24f6c5690b65 0x11d42df49ef89f6 0xb6405d826893e3 0x27d626889f385aa))))) (q (q (q (q (w 0xa3a4fbc5110911 0xe1c1f449f984be 0x27f612c82d693f7 0x142c25f81ad0a4d) (w 0x15a40b849ff89ea 0x160e2c185489403 0xb5240ec81d0b51 0x28161308a03838e)) (q (w 0x542503c85912b1 0xd7c21e4a0981aa 0x118c4ac4a0b86ce 0x11d450589e2941b) (w 0x98416b4a0b8732 0x157c12e854a941f 0x278c5058a0c9423 0x283603680949417))) (q (q (w 0x16c2509c55b0b61 0x23ac2a44a158a06 0x14444d248eb8a8e 0x53c2124a17890e) (w 0xc1c2b384c69433 0x18ac33183409437 0x198e27e85b08683 0xc2a4c5c3f31315)) (q (w 0x1b82352c8590d4a 0x1102370c1530216 0x15444324a1d88c2 0x1b06360847a90cb) (w 0x11ba181c3030cbd 0x87c2f24a1f860e 0x41c0a945e5843a 0x288e29b82829443)))) (q (q (q (w 0x155a512c0e302a9 0x5422abc6590d72 0x2352210c3d10842 0x8d441646b986ba) (w 0xebc2ab4a2785fe 0x3bc1f343af84ea 0x15742a34557873a 0x169a515c3951453)) (q (w 0xc2a1d7c5ab075e 0x28b627a89cb11be 0x2452517c7ad0d1d 0x99416e4915896a) (w 0x28ce1f8847e9463 0x11fa4f5c39f13d5 0x146417d45778aee 0x191428cc47f0afa))) (q (q (w 0x1b6c3e488170f66 0x1a2c2904a358fd6 0xf42345c37708e6 0xe2c4924a378716) (w 0x3544874a3981ae 0x28f62b185b29477 0xa1251fc5ed059d 0x154c2774a418c6e)) (q (w 0xd8403944ef8aaa 0x44608884249487 0x223edc4870fb5 0xb6205cc0270172) (w 0x116c49c4a4583a2 0x291e0e682dc9273 0xbd2524c2210e71 0x13a217ac44d1036)))))))) (q (q (q (q (q (q (q (w 0x17d4061481b890e 0x163439640c38baa 0x29360e782069497 0x8cc5264a4f810a) (w 0xffc4db4a4d810a 0x294617582f6936f 0x294e10782130bb9 0x17824adc59312b5)) (q (w 0xbda52ac1150232 0x84c0b44a5785be 0x4a416c4a59841e 0xf041dc854694b7) (w 0x297e043820894bb 0x81a530c1cd05b1 0x21744b54a63844e 0x21ee06b887a90bb))) (q (q (w 0xb52532c1870931 0xd7c1a44a6784ba 0x1052534c4e909c6 0x2752209c413060e) (w 0x8d417f44158b1a 0x29ae13282d693ab 0x25ba536c5d30fd5 0x5324b7c2190946)) (q (w 0x672058c1490162 0x1ecc3e14a6f8356 0x26b4243898894e3 0x9742af85489313) (w 0x29ce0c38204935b 0x29d616c80bb05a9 0x10fa53bc10f02a5 0x9ec1344a7990b2)))) (q (q (q (w 0xf9405c83ea94f7 0x12840b985d68173 0x221a53ec497093e 0x7fa53fc16b044e) (w 0xd6c1c046298c52 0x20fe41f82fa9503 0x99a541c0b70011 0x2a162a6854704f6)) (q (w 0xf9c543c32b0635 0xe642a64a8987da 0x151c13d854c9517 0x7644524a8d8732) (w 0x2a34133854c951f 0xffc2404a8d8732 0x127c0d581968903 0x2a4e1898a91892e))) (q (q (w 0x24a6274892909c1 0x11ba54ac19b13bd 0x16cc2d88a9786ce 0xc0e181830e9533) (w 0xa0254dc85503f5 0xcb41f54a9d84a6 0x136433e4a9f866e 0x176c2f880648cfb)) (q (w 0xf9c0128a869543 0x9424f4a8787da 0x15442bc4aa38046 0x2a9e1fa87c2954b) (w 0x29e6185839714f1 0x6062ec861b0301 0x16c230dc4bd0a49 0x10d42df4aa989f6))))) (q (q (q (q (w 0x23042d94aab899e 0x2ab621485b29183 0x16c446084d10b7e 0x2aa44f188eb100e) (w 0x156c2a48547017e 0x198c0b848c194ba 0x230447782771553 0x13a2460c55b0a92)) (q (w 0x1bb21afc4e306be 0x1a343b24aaf80fa 0x3544444ab18ede 0x2ad610c87529567) (w 0x238c29083770dd9 0x2ae607188f4956f 0x139a55dc0e307a1 0xabc0b884ff038e))) (q (q (w 0x9dc18283430822 0x2af605f88070616 0x1bfc06c88431315 0x1ca255fc7310ec6) (w 0x103c55f48c7918e 0xe1c1248399157a 0x2af62a4854714ba 0x1dbc2c585cf0db5)) (q (w 0x231c2f387650ed2 0x16fc28987310ece 0x230455e88eb07aa 0x29742a485470492) (w 0xc4728a90918f 0x223c28e48e583a6 0x43438a46898d12 0x26f2560c743157b)))) (q (q (q (w 0x173c3b787150d12 0x1a2455c88768d13 0x83439884a11582 0x2455181930412) (w 0x9e40a588e5039e 0x13fc25c817104ba 0x13a44a984eb06d6 0x10dc21489af1312)) (q (w 0x14441ea88eb086a 0xe1c460848b129e 0xfbc2a48547017e 0x2232344c8c714ba) (w 0x71c0b8830b035a 0x10d440384e9135a 0x142c1ea88eb0caa 0x2fc52e8689091a))) (q (q (w 0x138a344c5490a8e 0xb6243bc50b09f2 0xe5c27488c792d2 0x5c40e3835f0616) (w 0x2fc40388ef04ee 0x23962a386890a92 0x147439c8a250ee9 0x1914325879d111e)) (q (w 0x38c487495385f6 0x151c55588ea92d3 0x1d6c3728ab69313 0x171c2e887929557) (w 0x223c555872b110a 0x1cae55781550c1a 0xc1c4c48399118d 0xd7c27484e311ca)))))) (q (q (q (q (q (w 0x9dc0b88807038e 0x151c05f868911de 0x26439548e58a92 0x240798059055a) (w 0x1cc2395c729019e 0x8404c8aaf121e 0x92406787290e56 0x1284460880705b2)) (q (w 0x2a7c199833b0a26 0x71c43b8511098e 0x23bc13b8171100e 0x161c2a48547017e) (w 0x1cae47285bd0d12 0x71c0f688c709cd 0x139c02b8348918f 0xe64463872b03de))) (q (q (w 0x239428884c7060a 0x5c440381c710ee 0x151c05f88ef04ee 0xb62395c6890a92) (w 0x7bc273843b8876 0x71c21d48c7838e 0x2fc403827702e2 0x26264b487388877)) (q (w 0x54a555cab50a39 0x2aac3598ab78fba 0x254a4c4c8e31312 0x26243ba87550432) (w 0xab455f495391c6 0x2aba4a9c72912a6 0x254c4c4c0770132 0x7b416c81070e52)))) (q (q (q (w 0x231c21d84e709d6 0xcec199872b11d6 0x144c28884c7060e 0x5c40e3887711ca) (w 0x161c40382770942 0x924460868911de 0x15242a380bf070e 0xb9416585ba8877)) (q (w 0x111c2da42cb8b1a 0x14540ce468989d6 0x2632101c2070406 0x1cae103820500b2) (w 0x704463c2d914ea 0x10c41dd83a491cb 0x16c41e1856c92a7 0x138a555c5b5131b))) (q (q (w 0x89c3954ab983da 0x3a41474abf8a1e 0x1b4c3fb4ac3831e 0x143c1024ac58a92) (w 0x1b06360857a958f 0x6a413b82890565 0x2b2e05f84449593 0x127a566c9b90631)) (q (w 0x121c24c4acf890e 0x6b40d4820495a3 0x13f44c689e495a7 0x2b5634b848e931b) (w 0x15b256bc3bb0741 0x70c10548cb9196 0x29fe2878a7e95b3 0x70c56dc4fd09c5))))) (q (q (q (q (w 0x70416c4add8a26 0x2b8613b82d495bf 0x1da22b5c8cb0ad5 0x113c39148cb86ee) (w 0xffc3814ae3889a 0xddc3df4ae58f06 0x2ba6227871095cf 0x2a22575c4f50a4d)) (q (w 0x63c1474aed873a 0x2bc62898a6895df 0x2b8c38c845b0f09 0x2336466876a95c7) (w 0x822579c1cd15c1 0x7345784af58352 0x2bde28986a295e3 0x25ca57cc1cd09d1))) (q (q (w 0x2b4c0b84afb8a9e 0x2bfe0e68ad295fb 0x3ca580c1cd158d 0x822581c3e70052) (w 0x297a582caa30326 0x148c1bf4a5f830a 0x822291c3650666 0x2c1e2de8021004e)) (q (w 0x26741b1885908dd 0x16d44048b098786 0x70c43b4b0b83d2 0xe0c182838490ef) (w 0xe1618483808707 0x16f40f481ed0409 0x2c3e251851c961b 0x13d42da4b118432)))) (q (q (q (w 0x16c458485b49627 0x12c428685269613 0x2c5e2858528962b 0x4ba58cc50b1351) (w 0x164c0884b1b80c2 0x2c762b485b08223 0x16c258fc5d31209 0xdf41854b2189ea)) (q (w 0x6d419b84ca9647 0xcac3db45858b0a 0x163436e4b25866e 0x1b261fa86c8964f) (w 0x12ce27b84b30615 0x1e62594c4b70615 0x244a595c5c50b96 0xccc2654b2d8ba6))) (q (q (w 0xfc41f9870a965f 0x2cce1ff87009663 0x9ec2a180bf04d5 0x2cc4599877884d7) (w 0x1bfc1f987629663 0xf941968936966b 0x2ce628985be966f 0x1ff202dc05b0409)) (q (w 0x16c10447fd839e 0x6c40d5820880b7 0x2cf60e689189677 0x231622388c50a3d) (w 0x8f459fc23702e1 0x8d411d81709683 0x196c03f85e29687 0xc141848410968b))))))) (q (q (q (q (q (q (w 0x254e05e89528823 0x20c2521c0571485 0x142c32a483188ea 0x21be289886e8cab) (w 0x2cca4afc50d12bd 0x143448a4b3387e2 0xf262b083c8922b 0x29ca432c5c110c9)) (q (w 0x142c5754a738a2a 0x2bbe0788aee95d7 0x2942065c4050195 0x5bc4c64a518b82) (w 0x2c462e48b10968f 0xbda3fec5130ff9 0x17244a04b498ba6 0x240e2e089029283))) (q (q (w 0x26da40ec5c71039 0x172c2bb49b78b96 0x25c62e689708aef 0x22e04580030119) (w 0x1142046c4690195 0x118c4f740cb8b16 0x2d2e2e887e688a3 0x2702481c5891205)) (q (w 0x174c17a49c18a22 0x1f6e28887da85eb 0xb2a20ac5c70829 0x17444b742cb8b8e) (w 0xd5e2e4835692df 0x20e2ed85f30105 0x17ce36985710a91 0x4ba5a6c18f13bd)))) (q (q (q (w 0x21f2097c003000a 0x111c21f487d8a2a 0x1edc2438950969f 0x2d461ad834892a3) (w 0xa5c5a9c29102e1 0xc6e18d83ea96ab 0x143c0c88183110d 0x2d6602f872a96af)) (q (w 0x2d6e24c89b90995 0x1e625aec1c30409 0x74a5afc78d0946 0x2d8627184e100c6) (w 0x26bc03181e503a5 0xd7c2844b6390e2 0x128c3ca4b6589c6 0x2b3424f4b678f12))) (q (q (w 0x2da613e8b20959b 0x3ca5b5c3bd07cd 0xcec01f4b6d816a 0x29fe27c8a7e96df) (w 0x149a5b8c0b505ad 0x140c2da4b7389aa 0x140c2b58a1496eb 0x2de60f482d496ef)) (q (w 0x1e3a5bdc25902e1 0x19025bec7930aa2 0x18409846138c26 0x15e2320ca7505b2) (w 0x2b2c16b4b7f8946 0x144c4634acb8256 0xe642a34b81839a 0x2e161cc80289707))))) (q (q (q (q (w 0x42608581090bc5 0x1102085c0d30bc5 0xddc23e4b878252 0x2e2e43381309713) (w 0x139a4b2c34712c9 0xb524fbc4e513ee 0x179432d4b8d84c2 0x2e4613e8548971f)) (q (w 0xf9c1f6832b11a9 0x71c5c68b4691ab 0x2e5619584169727 0x19025cbc4310741) (w 0x2ae45b24b998866 0x2d3e1c38b4e9573 0x2bee2128afb0b51 0x1fac3e486690d9e))) (q (q (w 0x4ac3954b9b8b16 0x162c3e4897c973b 0xfd406c85d692fb 0x2e7e12982828baf) (w 0x5c415882371329 0x127413e81a9051a 0x14341ed83e312aa 0x2b8457e428d8962)) (q (w 0x265614f817087c7 0x16f45824ba1852a 0x2e8e14b8170960b 0x1cc25d2c4750ec9) (w 0x2baa5d3c76702fa 0x1c625d4c23d097e 0x54c3f88bab821a 0x2ea45008b20975b)))) (q (q (q (w 0x22a628588a89403 0x2eaa5d4c37b0615 0x16045754bab8236 0x38c06a8700975f) (w 0x8dc5d785b08e03 0x1b5a500c4f51402 0xffc4824baf8b96 0x14c0394bb18b96)) (q (w 0x1f4a5d9c14d028e 0x35c3a24bb58b96 0x35c3994bb78df6 0x7f237cc7010df2) (w 0x2a6c2dd473390d2 0x1cf40be878a90d3 0x23ec46a843e9537 0x20c25dcc4750732))) (q (q (w 0x2c9a19bc32d066e 0x38c14248318b86 0x7ec0258a8e964f 0x1ab45884a8f83fe) (w 0x14bc24746ad8432 0x153c46c452f8af2 0x1a642bc8281091e 0x2b6a46cc7b30bce)) (q (w 0x18cc2474adb838e 0x2eee10c82f88c67 0x32a5dec36b0a11 0x1bc236467b8cf6) (w 0x22125dfc147028a 0x1aea5e0c21700fa 0x1b943ad462d8c5a 0x6b412246bb919e)))))) (q (q (q (q (q (w 0x25c0d782448dcb 0xa2410242458136 0xabc0b848cf85aa 0x152a5e2c2a71787) (w 0x2dc1f34bc784c2 0x164c0e6874e9793 0x2f363ce81509797 0x46c5e7c07d02a5)) (q (w 0x2f4e2c487c897a3 0xbb25eac4530cb1 0xdbc27642ed85d6 0xfdc1fd865889db) (w 0x115c229865a8cb3 0x2f661a384e897af 0x2d6a5eac45717a9 0x225edc4991676))) (q (q (w 0x4840044bdd868e 0xe5e1cb830a97bf 0x26e424f8aa30631 0x12b60be84ac8633) (w 0x260a5f0c1170ba9 0xb945f1c5c70b1a 0x28fe51f85ba97cb 0x6725f3c34d0cb5)) (q (w 0x21cc57d4be9834e 0x1dc1044afb90be 0x2fb628785be97d7 0xd025f7c15b05fd) (w 0xa8c4314341864a 0x37c2ea4bf197de 0x1034426830a97e7 0x213648b837b06fa)))) (q (q (q (w 0x5c248bc3250ca5 0x26a44ce4bf584ee 0x11f25fbc5030b6a 0x223c40b851f0d12) (w 0x2e3a344c64b0c9a 0x111c5894b8f86de 0x2fee4d4885897f3 0x54a537c02314dd)) (q (w 0x1e745044bfd8f3a 0xb1c3e44bff8c8a 0x442600c79d02a2 0x31c0a34c03889e) (w 0x1a6e2c8869a980b 0x2dfa603c55b0b65 0x13f45094c098b92 0x13ac1b6895e9817))) (q (q (w 0x303e10c8414981b 0x14a444683670615 0x8040a782869823 0x2f860898be09827) (w 0x36c5f94c158bba 0x5ec0ba824a97e7 0x260a0bdc1bb037a 0x121c46041bb8ba6)) (q (w 0x2ea61e48ba8837b 0x178260bc5291352 0x5a460cc08100fe 0x307605f82669837) (w 0x304260fc4f5162d 0x1fb40fe4c11877e 0x113408d8afa9843 0x121c5664afb8b1a))))) (q (q (q (q (w 0x30965ea8a589847 0x163408d884115f5 0x7940f684e49083 0x14ac28289e095f7) (w 0xdec59145058a52 0x16c2591c50513c3 0x26a45844c2784fa 0x1a9632a86a49853)) (q (w 0x22d2615c0e50011 0x6d42934c2d888e 0x11c0f18aa0985f 0x16ac06880d306b2) (w 0x217c48e813f059e 0x1a143ee86050bda 0x434174858d0d1e 0x78e2c48780808f))) (q (q (w 0x1afc17b85a30af5 0x2a861e5847686b3 0x1f74618ca250e61 0x12843654c338d1e) (w 0x232c398852b144a 0x238c619847f06da 0x1db2365c76d00ee 0x22c43658c3387e2)) (q (w 0x22c63f081fc8d97 0x30d6322879d1449 0x2abc61a88950ea5 0x1ca461bc8e30e62) (w 0x268455d46cb8d96 0x196c03c807b1286 0x11fc1d9845706ea 0x1ecc40b857b08f6)))) (q (q (q (w 0x193461a879d0cde 0x1d4c17d86450c92 0x1db43b7820d0e62 0x1ee47186cb1866) (w 0x1b2e12181e505b1 0x15ec17b85a308f5 0x1ecc32286831343 0x268261ac60b0f3a)) (q (w 0x20e440b86450d7e 0x266414149a18c6a 0x268407189999286 0x1bdc47186e7186a) (w 0x1ec37a83f10dd6 0x30e60e0817080f7 0x30ee16c81e70295 0x2a8261ecc3308f5))) (q (q (w 0x5c40b28c3b0252 0x3fc03d829d0526 0x11ec09c82f680f7 0x17ac40b86451286) (w 0x47a61dc6351072 0x222fec5db0bfa 0x1fb41004c3f83a2 0xb62620c1550fdb)) (q (w 0x24e438a4c4383d2 0x1dbc3a983f111c6 0x1e565e98794988b 0x5645e9cc450ed9) (w 0x114061407b80f6 0x4fc09e85550aa6 0x191c30082ef103a 0x17fc33640459222))))))))) (q (q (q (q (q (q (q (q (w 0x30e0568391023e 0x1ca208fc0ab0bf9 0x8243944391839a 0x83403b817303ee) (w 0xe4655783908aa7 0x17fe071884f1285 0x70432288950e51 0x1cd44a181710f3a)) (q (w 0x1cd404986908c03 0x38c17d81530dce 0x16ec4bc86450fba 0x226a049c1070f92) (w 0x1cd437785ff0c02 0x41c09480930b16 0x52c0f381708127 0xabc07f809305b2))) (q (q (w 0x56403d88e3054e 0x3fe30982f08127 0x1dba178c41b11e9 0xa8403d40938126) (w 0xe2c48340938126 0x180603e88108837 0x13a2309c4ff09c9 0x162c0f148118a82)) (q (w 0x2076177871483c7 0x213e0e082190e51 0x19e40a883cd0195 0x24e448886450f3a) (w 0x1faa44dc70f0e6a 0x191448887190b16 0x226c4a1879d0bd6 0xb54427871c9137)))) (q (q (q (w 0x5c42ae820d1646 0x19142a5891105f6 0x250c2ff879d0492 0x41c44d84370e62) (w 0x9a45018170909f 0x41c427889b0256 0x1e4c58a878c909f 0x7a4394821902fa)) (q (w 0xbec10682d50382 0x9242f38645164e 0x250c2ff860b0f3a 0xabc427873f02e2) (w 0x41c03d88e3054e 0xc2a049c09302ca 0x275c0b8434b8696 0x226e15382af109f))) (q (q (w 0x2e32049c09300f6 0x275c5bd4c4780be 0x2c8e11c8b229893 0x1ee03d82a10125) (w 0x2892049c1c70c25 0x1ec3a946138f8e 0x180610b860080f7 0x1cc2625c61d037d)) (q (w 0x17143b74c4d81c6 0x1a0c22d8c3c989f 0x28943ce87150ede 0x2ebe22d8bae98a3) (w 0x31465578c510e61 0x1dba629c3f10de9 0x30f422dc71508b6 0x2cac0ad87d118ab))))) (q (q (q (q (w 0x31443944c57855a 0x232c3764c519656 0xe4408382d89197 0x1f743988a251286) (w 0xab42dc8c550d1e 0xe460af815b18ae 0x78c3c2858f0f2d 0x315e08788f883c7)) (q (w 0x1ec1c8c2990721 0x31661f8879080f7 0x289262dc25d0ed5 0xdc43294c5d8aa6) (w 0x18be317828286e3 0xb5a62fc14105ad 0x317c2388c61885a 0x5940a0884e98c7))) (q (q (w 0x319615782a700f6 0x564238842d109d 0xabc153807b18ca 0x11ec03e8c5298cb) (w 0x18d410488170e52 0x38c4b4828300ee 0x2c0452482fa98a7 0x30dc34787290c9e)) (q (w 0x1cbc373885b08f6 0x111c1e5815918a6 0x2b24124807b11c6 0x319413b82b3035a) (w 0x1ec6318c6517a6 0x1ec0a08c488e5f 0x1912524c72f053a 0x1e6439089110f2a)))) (q (q (q (w 0x9844718c450ebe 0x318c6328a490e5e 0x1d9203dc39100f6 0x25f21c8c47b089a) (w 0x894103472f889a 0x8ac0c182088ebf 0x60c0d682088f2b 0x292610c87a692fb)) (q (w 0x31c0a584fb00e5 0x16d413481e9000e 0x2a5c5094ac9980e 0xf342124a97980e) (w 0x23bc0b843cd8cd2 0x16d25e9c55b1603 0x14064ce830b0a02 0x1aba61bc3770d21))) (q (q (w 0x2fcc31546af82fa 0xea41a6807f1893 0x1f74212842714ee 0x16ec4828873064a) (w 0x113c4bc86d90dae 0x2045a24c53821e 0x29dc1c683a9069a 0xc943ee8425084e)) (q (w 0x1b5c2dd890510e6 0x163c087844f0db2 0x15ec461847a968b 0x192432687b3102e) (w 0x3196327889498c7 0x1bca633c4f50f21 0x154c4444c6989ea 0xbea2a9c5bd1226)))))) (q (q (q (q (q (w 0x16f432787dd18ba 0x31ae149817098bb 0xf344bc4c6d853a 0x315a1e6c9050fd6) (w 0x10741e84c57889e 0x1fac48289790ce6 0xfdc1fd8370883b 0x54c23d847d0232)) (q (w 0x37c06d879d102e 0x22545e086450c9a 0xdbc329437180fa 0x1fc06d83f707f6) (w 0x29dc0a8847b08fa 0x1914326879d102e 0x31be087844f0fce 0x31bc32280df1799))) (q (q (w 0xb5a5e6c10f0fce 0x119c09489ed1592 0x2f12564c16514b6 0x31be2de807b09fa) (w 0x284c134812b1135 0xf2c23b8c6f163a 0x2f0a44dc5bd00f6 0x11dc16b842d13da)) (q (w 0x1ec5e1cb790796 0x16d2637c89b0b7a 0x8fc2934c6198c2 0x3182638c5bd097e) (w 0xf2c23b889b18de 0x11f244dc5bd00f6 0x30a428247338e66 0xb6450a81e50ace)))) (q (q (q (w 0x2dd2282c5bd1886 0x5c2282c505085a 0x1d6c1578505054e 0x110a282c5d30b9e) (w 0x16d43218c2989ae 0x119c09485b305ae 0x153c4514c6194b6 0x2aec2bd83870a72)) (q (w 0x317412486750d8a 0x30ec14282830aa6 0x1db438a80e307e2 0x230c4824c3b8e62) (w 0x318461d48c38f9e 0x226c43c8aa10ea6 0x30a244dc5bd00f6 0x16cc60385b50746))) (q (q (w 0xe8e52d84670252 0x2aaa614c2a11135 0xb5c0b882611886 0x5c421689e498df) (w 0xa741498c6f98de 0x1ec44d8c291542 0x1a443b7489b8b7a 0x1c52614cba51543)) (q (w 0x31ce5d2873118a6 0x29d4320881104d1 0x1d8a408c5bd05aa 0x303423e4c7588ea) (w 0x217c40b854f0b4e 0x191c326876712aa 0x30dc44a86af0ed2 0x1bb42c5844d042e))))) (q (q (q (q (w 0x2e943b787310ea6 0x1aec3994c0d955e 0x11da399c7291196 0x31d439488e3181a) (w 0x31ca081c1031136 0x30365d2876f0b16 0x30de38e82ef0f25 0x238c3948c0d0ec5)) (q (w 0x40e44d810302b2 0x1db4376844d06e1 0x2e943b787310ea6 0xb643ee8a20981b) (w 0x1ccc23e81b90d1e 0x303423b47339196 0x112606cc7511c6 0x54c0a8808101b6))) (q (q (w 0x43c48886450f3a 0x1d4c3b687150b16 0x1165d2876f0e62 0x24462c582ef1305) (w 0x1d8c23a8ae30089 0x3dc0818c0d02b2 0x11da022c7291136 0x284a081c0451592)) (q (w 0x163c3b58ac989ea 0x23143994c0d8b76 0x1acc60688cb0ed2 0x1d4c376821718ca) (w 0x40c3948aaf174a 0x107c2dd4103808a 0x1914327879d02a6 0x1db43768371112a)))) (q (q (q (w 0x2abc5d287310ea6 0x1ca40b28c6108ee 0x1d4a081c0450206 0x40e08183718ba6) (w 0x31ca30fc61f0c89 0x1ace5d2876b0b1e 0xfa450a8495098d 0x301c18386cd072a)) (q (w 0x156c2c38475152e 0x56435980fd178a 0x20442d840fd8816 0x11ba399c4fd038e) (w 0x159c408c52906f6 0x2dd450a85030472 0x3f43b148c58b7a 0xa9c462817081fb))) (q (q (w 0x173c282875b055e 0x3f60ac80fd0ba6 0x16d2282c61f05f5 0x13d4462c5bd17f6) (w 0x116422a865a97f7 0x8fc1bd8c1e88b3 0xf0c399817108de 0x13d42da85b10ac6)) (q (w 0x1da40ac84750d66 0x1d4c3b68715179a 0x21e40ac8ba50e62 0x2dd41e1881086f7) (w 0x8e42de8a150a06 0x3f41bd87628d67 0x226c39480450206 0x3f6223847c808b))))))) (q (q (q (q (q (q (w 0x112081c89b0ec5 0x5cc100437b8542 0x236c40181b91023 0x1412401c261171a) (w 0x1ca455786ed042e 0x200e07688029137 0x226e1bd88791135 0x31b25e6c6910ead)) (q (w 0x226c3a94b7996f2 0x1c54488876e9137 0x22ba488c879174a 0x16c403b81e511e6) (w 0x4044018b8d0b6a 0x1dac1308b7918da 0x1ca45d28715168a 0x31b2080c47502b2))) (q (q (w 0x4044884803940a 0x114081837b10f2 0x1163a9889b02b2 0x40608d85930799) (w 0x85c30082bf03f9 0x222430688350dda 0x1cc455780e3144a 0x1d8c3a185d30207)) (q (w 0x22821bdc0450e52 0xb8c48e83cd8f3a 0x1d0c39880e30e2a 0xdec2e981590c03) (w 0xdee3a980450ec6 0x1dba44dc2491265 0x85c37648a185ca 0x2446603876a91e7)))) (q (q (q (w 0xdea307cac10c1d 0x6c41214b798542 0x30362c687848487 0x1f6432282c917f9) (w 0x26d2639c7a705f2 0x178c33684590642 0x2abc4508c72936b 0x31d64f281709143)) (q (w 0x2284233829d0526 0x1d0c23b816511e6 0x596022872906f6 0x1dba1bdc2e30e29) (w 0x16444da48a1882a 0x1e9c4b5845501ba 0x1c541f889bb123a 0x31cc040807f0eda))) (q (q (w 0x19343ce866f102e 0x11561bd82f90c8a 0x1dbc3b584f5182d 0x1da451f858d0b22) (w 0x8342de81f51582 0x4341e6815291e7 0x307c3b443cd8e42 0x305e60f871c936b)) (q (w 0x25ac639c36d1369 0x864106879d0d06 0x25ec4b54c7787e2 0x54c0868c1706da) (w 0x183c2c6876f18ee 0xdec47983cd07e2 0x56422a820d0432 0x1d8c394874302ca))))) (q (q (q (q (w 0x11dc20c8b79008a 0x13d41be8ba882cb 0x1d4c2e9816486f7 0x307c4d48a8082cb) (w 0xf362de84f509ca 0x1bb463285930b75 0x1ca43a185d3174a 0xb3a22ac165008a)) (q (w 0x193431e82f903ea 0x2841aa8916859f 0x1eac23e847b0762 0x17ac40b813d027e) (w 0xb8c22782cf0c06 0x2e945d587150b26 0x174c23a808100fe 0x2e942c98a6c8143))) (q (q (w 0x1d0c0508bad0bd6 0x59423a80450e52 0x1163a9845502b2 0x2f02050c1150ca5) (w 0x174c09ec73101c6 0x1b2c480413f8dda 0xa743b4836d0afa 0x1db41f8847312d6)) (q (w 0x319434786c50542 0x1d8c3768129027e 0x174c39485bd08ee 0x1d8c09e86ec827f) (w 0x1b8209ec7290ba6 0x25ac1ba84590f5e 0xa843b68c3d07e2 0x1c5410b8c650d1e)))) (q (q (q (w 0x4f43b18aaf0dda 0x4f62e98729027e 0x169c2d4835303c1 0x25e43f18868827f) (w 0x20f459341658ba6 0x2ac0fa8c1283c3 0x59442a86370bfa 0xae42e985bb12f2)) (q (w 0xbc20b2c07f0102 0xcc04a42f1883e 0x29ac0e281e50012 0xbea1a9c06d05b2) (w 0x20ea1aac5d303c2 0x10821d8c5a10b32 0x1a3c34187dd0cde 0x107c178847a883f))) (q (q (w 0x294c5f9828485e3 0x244c175863703ee 0x174c2c589830b76 0x154c520441f80fe) (w 0x542210c5d30b76 0x1a243ce836f0142 0x174c10c87e70c8a 0x21cc1a684268143)) (q (w 0x115622586d90dae 0x8643f3836f0d11 0x29540a945538ba6 0x16ec62e81648b43) (w 0x2f120b2c0e30ba6 0x5942c4876b06a6 0x4a409a841900ee 0x5f43b341658ede)))))) (q (q (q (q (q (w 0x8643b4884d164e 0x20d43b588b1041a 0x182c30685890bce 0x1dbc0b28a251112) (w 0x4a43b180e30ba6 0x119c60283a282cb 0x250a0b2c12902ca 0x1914124879d0f62)) (q (w 0xbbc4c182f7117a 0x1cc407185d30ede 0x9a45e143538e2a 0x10b40958c070b6a) (w 0xd4c5e289d7054e 0x114394873102ca 0x4f609e84770ec6 0xa0c040807f023d))) (q (q (w 0x30d44d081551286 0xfc409a8c610ede 0x38c09e876d1876 0x11dc3b187310832) (w 0x47e15c85d30e52 0x4c209ec06d0291 0x1dda0b2c003000a 0xd4e3b88717168a)) (q (w 0xe8e17b87e7186d 0x27f416c81c502e1 0x27f414e884e838b 0x31bc62245a98252) (w 0xa7415082930eda 0x4b409580088c07 0x18f60048a450c1f 0x11dc3b185a90c05)))) (q (q (q (w 0x79c0a2411f823e 0x9ec0b845a985b2 0xc002813284f7 0x1b2e08d872c8c07) (w 0x1dbc2c682e51305 0x1b8608f85d30e86 0x99c40685910ed5 0x41c091843712f2)) (q (w 0x4f45e247178e86 0x40c15380e30e2e 0x11dc3a1873108ce 0x174c39480450dc2) (w 0x1492022c11f0ec6 0x40e2de85290486 0x90e23585070b69 0x112283c1230011))) (q (q (w 0x174c30040458542 0xa84022811f0ec6 0x18062c98c0c808b 0xbea370c58d0edd) (w 0xfc438bc5d318c6 0x1dde3db87668ee3 0x1dba3b8c7711141 0x1f8e10682e517f6)) (q (w 0xfc42e98c730fa5 0x26d23f3c219041a 0x1f9c2c8876b06f6 0x1bb43f18be30ede) (w 0x85c10c820d0ed2 0x11dc3a1876d0ee2 0x1ca408f8763008a 0x109c5f3847c808b))))) (q (q (q (q (w 0x21cc34183fb07ee 0x54c304879d186a 0xbac1768a5914aa 0x47e10985d3089a) (w 0x1dac1bdcc0b1789 0x162c2c7876f0ee3 0x100418083788fc7 0x199c3468691064a)) (q (w 0x174c4c182ed0cee 0xabc5fb81708803 0x1c54200876f054e 0x85c109876918a6) (w 0x1cc4596820d0432 0x174c39480f70b7a 0x1145d287e30796 0x1e8c10044018542))) (q (q (w 0x37c2f585a08cef 0x2dea2d0c42114da 0x1db23d1c5291886 0x9b414044018802) (w 0x260c20f81f701fe 0x244c109820f18a6 0x107e2e985bb0c6e 0x15e414083fb0959)) (q (w 0x1dbc13a826d1186 0x168408f86a114b2 0x37c31b86bf083e 0x16ec3e482190426) (w 0x174c48989830842 0x154c62480a0823f 0x26fa050c07f0102 0x111c2bc847d0942)))) (q (q (q (w 0x13d42d885b50a9e 0xfec1fb80a10ed2 0x162c3b785bd0e2e 0x19243d982b9023e) (w 0x174c17d864d102e 0x2c22050c5d30a0a 0x1bb41be827589ea 0x86410b89b50ed2)) (q (w 0x162c3b780a1041a 0x1daa050c2b9023e 0x47e5d2858f1006 0xfec52a845506f1) (w 0x1a343488a590cce 0x8642e982eb05da 0x1aca175c213042e 0x1dbc63685bd17ee))) (q (q (w 0x834050873105d6 0x85c37682190ed2 0xde62d9876e85d7 0x5408387e10401) (w 0xbac040888902a6 0x16ec42a8a6d0bd6 0x47c59689830ba6 0x174c5d280a10e62)) (q (w 0x189410040a188ea 0x1ca40508400823f 0x164c3a140a1808a 0x196446142eb974a) (w 0x1dbc5968a5908aa 0x1ca45d2811b0ba6 0x10043a182e505be 0xbac0dd80450142)))))))) (q (q (q (q (q (q (q (w 0x244a022c0450142 0x18c414340a18432 0x10062e88a4885d7 0x1b40e384f903e1) (w 0x13f41a484e4883f 0x11d42de8243038e 0x108626a82d48487 0x12b62de81b51291)) (q (w 0x29a218cc5bd0631 0xccc58445058b7a 0xcce5758c1f09ea 0x196a2a9c4670b69) (w 0x30742a445a18892 0xd742da46258a8e 0xb52318c5bd09c2 0x18c422f46599386))) (q (q (w 0x134c32c46318b7a 0x924143466789be 0x110a38bc2d50d67 0x24c41af47e1870e) (w 0x178c22a865a8fc7 0x1f9e03f8081029e 0x1384426c42b0b69 0x98c004484f8b7a)) (q (w 0x18c642786309143 0x16d2022c0450ea5 0x7940b8484f88de 0x1bb2479c1b11163) (w 0x30c43b1490197a2 0x16ec3ee876508ea 0x2dfc3a74917955e 0x5c24a4c7490e96)))) (q (q (q (w 0x25ee15482a30f42 0x2686227860714ed 0x1e4a4daca770ec9 0x1d424dfc5cf0b8a) (w 0x3f42da49c38fe2 0x2926076876281fb 0x1d0a300c6011041 0x2eb457448218dc2)) (q (w 0x1fac36b85eb0eca 0x2eb44da871094d3 0x29ae2c98764936b 0x1da2534c47514d1) (w 0x106448b4a6d8b9e 0x245e5578a6908ee 0xf3460f89a91615 0x25ec0af82fd02e2))) (q (q (w 0xa8c15485bd09ea 0x25ee0af89a2879b 0x1e5e2c8858d0f2d 0x1e5c3a885890e99) (w 0x2b8c3038bac8f2f 0x2cac628876308ea 0x1d445d7874e8c0f 0x14a41b686070e22)) (q (w 0x16f4557882d09f2 0xab44bd82ff02b6 0x181e02283cd0e52 0x221c54089af0f2d) (w 0x5c427c85291352 0xa8c15485bd0c0e 0x1141e682ad12f6 0xf3602282a31682))))) (q (q (q (q (w 0x114303c15f05fd 0x252455e893e92f7 0x232c23e86870f66 0x15ac2438aaf1116) (w 0x16d42d884470a9e 0x56c0b884fd0c62 0x1ca415182a905fe 0x25ec02282ad079a)) (q (w 0x1dbc5d787148c63 0x252646588210eda 0x1f743b78a251495 0x11d43b18c550d1e) (w 0x222c46589170c02 0x18c417f815b155e 0xab41e6872912f6 0xd744574631808a))) (q (q (w 0x1b5a457c82b0b62 0x29ac3a149179196 0x111c233891712f7 0x91c17e888b1056) (w 0xaa415186311686 0x268e1e68045055a 0x12a43b584ef0a75 0x5ec28f852116c6)) (q (w 0x1db43b78ba702ea 0x7fc3a187310ed2 0x215444786b703fa 0x1ca42dd86dd0db6) (w 0x10e40a44175841a 0x232c0ba417b8856 0x268c3008729155e 0x7ac17e888b02f6)))) (q (q (q (w 0x794271848315f6 0xa8c5a1824703da 0x11415483cd055a 0x22ba0bac5bd0c62) (w 0x5d44a4882b0856 0x2d0c12381ed15f6 0xa8c1e6863105fa 0x1142de82ad0552)) (q (w 0x1dbc2c58ba482eb 0x91e2c586ee82f7 0x19041e6c81b110d 0x5c40e384f913e6) (w 0xf344f944a98b7a 0x275c0e384f90872 0xa8c25485bd02e2 0xf365f782ad0552))) (q (q (w 0x1db203dc07b0ec5 0x8dc41644a98b96 0xf360ba8045079a 0x30a2277c58b0ef9) (w 0x11dc333851f9196 0x2bec09489f30a0a 0x20b44eb81c7046a 0xa8c2de89d117de)) (q (w 0x14ee0228175079a 0x2bec17f815f0a3d 0x16f423b87330c82 0xbfa28fc1c70546) (w 0x10e44f28afb00f6 0x275c28f8475085a 0x1142de853b1026 0x1bda03dc3cd02ea)))))) (q (q (q (q (q (w 0xaa403d4175848e 0x1160228299008a 0xb5a03dcc590ee9 0x164c3a642479716) (w 0x16443c043cd8b1e 0x1bea1e6c3cd0e8e 0x1cb228fc7030b26 0x252a29dc7350b26)) (q (w 0xfcc17846318b7a 0xbc61f980d7083a 0xc041d680650275 0x42f8866b071e) (w 0x2452000c07f0bb6 0x128c3bb406589ea 0x1ecc3b5857d0942 0x247c3058591061a))) (q (q (w 0x1db4560891d12f2 0x1da406b87430e2a 0x11fa180c6ff0277 0x114180441d927e) (w 0x140c462430183e6 0x31bc1808171046e 0x7cc0228b3108ee 0x1d8c148829b052e)) (q (w 0x176e1ff876c8603 0x2e4c0b845f18dfe 0x19ae14b86678522 0x181453b8bd10001) (w 0x11ec40f868f0fba 0x113c5a280d101a6 0x2e942c981d518ae 0x1d0c38a8ac102e2)))) (q (q (q (w 0x7cc02286ff0796 0x7cc022866b0be2 0xa6c14b82910602 0x7562338c748003) (w 0x574465430188ee 0xa6c33346059056 0x111c3024667852e 0x2752302c47b08fe)) (q (w 0x8dc5fb466b82ba 0x54c3ce86830c0a 0x2e9408d866b155e 0x18162de81710e86) (w 0x14840ff84ab0301 0x181418041818436 0x12ae1ff874e8603 0xa5c33385f10601))) (q (q (w 0x7cc02282910536 0x17c423d40018002 0x600087528603 0x181640d81e9135d) (w 0x11ec333c44d0edd 0x24043ce86830d6f 0x1cce3a181710cd6 0x1d3638683ff0f31)) (q (w 0x11343bbc7d10601 0x7cc02287330e9a 0x1064300829b0522 0x2b8c30089048e67) (w 0x12ac37d48138832 0x7cc02285f08957 0x1cce14d87331026 0x552409cba50ec5))))) (q (q (q (q (w 0x5c406b866b155e 0x206e34787dd0dfe 0x19ac46582371309 0x206c23f836d02e2) (w 0x7cc02285bd1026 0x2b9240dc7330522 0x23f240fcb3108ea 0x1f74443c6ff1582)) (q (w 0x11440988af8d1e 0x206c4098c5503e6 0x7cc0228733103e 0x116c23d47338536) (w 0x1dba480cb351037 0x11e3a18715008e 0x1cca48ac8cb08fd 0x11343a64733852e))) (q (q (w 0x16f43d1491f8602 0x11dc09482d7167e 0x245440983cb18aa 0x11fc1b6829b0522) (w 0x245633581708f47 0x207c23d87a308b6 0xa4439981f3008a 0x247c35b47a38536)) (q (w 0x7cc02287a30d6f 0x28844eb47a38536 0x1a3c14887dd02e2 0x1daa48fc7330f46) (w 0x2abc48f493f933e 0x247c1488914923f 0x1bfc06b8812922b 0x5c44eb810702a2)))) (q (q (q (w 0xa443ee81f3008a 0x247e39987a30d1e 0x1fda4a4ca770e29 0x267c5e3838f074e) (w 0x178c3368387127e 0x17c462b80cb01a2 0x20438a876f0dfe 0x7cc022894900fe)) (q (w 0x247c20c84770796 0x19e43ee8817122a 0x1e8c347829b0d06 0x1d9a065c2970e66) (w 0x1db4376876915ce 0x32c3a9438f8dfe 0xf1406640018002 0x232a065c1450292))) (q (q (w 0x2222336c235046e 0x19b417f815d155e 0x24040b880d70b1a 0xa4407b83cb0e86) (w 0x16343e4473388fe 0x1cce39986830e86 0x1b6c4bc884712e9 0x1ccc3b747a381ae)) (q (w 0x240626d88fe8e67 0x3d435e80b51462 0x1cce1f9873281eb 0x1e8a48ac5910e85) (w 0x253a3d1c905088e 0x1e8a48fc2f30002 0x75409d47a387e6 0xa6c1f98291091a))))))) (q (q (q (q (q (q (w 0x1d9439982f30002 0x1f451c413b85e2 0x1cce0b78b7683ab 0x24fe28584f516c1) (w 0xa444baca0502e1 0xfcc55849858276 0x1dac2c487a2933f 0x261417980010ede)) (q (w 0xe1c4804985933e 0x2e3416b810712ee 0x24061f982610b7e 0x267e500873316a5) (w 0x25dc305853114e1 0x2dec16b810711fa 0x1da414d8b470eda 0x1dac1f9894f0ece))) (q (q (w 0x1e8c17980011202 0xbcc0008901133e 0x1d9209dc13b130a 0x123209dc13b05e2) (w 0x4ea3d1c2f30002 0x1f1c180413b852e 0x41c22381511203 0x5424bbc445087a)) (q (w 0x29744b049859582 0x259e1838966933f 0x13643fb83c30879 0x10f24d1cac50a96) (w 0x105c2308a5d09b2 0xf9c544812f062a 0x268c1458bb907da 0x268e1cc85bf129e)))) (q (q (q (w 0x268a4b3c9670fed 0xbcc00087630536 0x1d924d1c13b01ee 0x1f744d4c7430f56) (w 0x26be57183010d1e 0x1ac0f882fd0299 0x51408389c89443 0x7c422382fd0cda)) (q (w 0x33c4d7806b1442 0x19b60f988510012 0x19e44da8a190ec9 0xc0434786830fba) (w 0x26be3008ae3135e 0x180c1c7815d177d 0x2e8c26d84cd0cda 0xa44066850b158a))) (q (q (w 0x11fc35b8ae48cdb 0x232c0a9879d0d06 0x534083815d155e 0xd9c4ab4a198296) (w 0x1ac0e48a1908da 0x7bc1a484e680d7 0xe3a038c1e700e2 0x4cc038814502ba)) (q (w 0x19b42a2817100d6 0xe5414880cd135e 0x142c07b8387073a 0x1d8c2df829b129e) (w 0x268c17980010276 0x2b8c023830080d7 0x24411a809900da 0x105c184837f071e))))) (q (q (q (q (w 0xfb41f38315003e 0x5c41458a89150e 0x1ac14889670a96 0x3dc285894f0536) (w 0x16fc09d89a30ec6 0xe4200fc2f30002 0x11e35b878515ca 0x7a035c9c30f09)) (q (w 0x46c3c2401f852e 0x28145aa40718ea2 0x1e3a00fc01f046b 0x1dba1c8c7931206) (w 0x2a52336c76b1206 0x1ade35e89df0056 0x1e42336c66d0ed9 0xa6c33643918722))) (q (q (w 0x16243b7401f803e 0x7c14d85da92af 0x176e3e4889c803f 0x22763a1811b0ec9) (w 0xe6454584d912ed 0x268e26685b492cf 0xf8419e89ef0615 0x268c2a686d307ae)) (q (w 0x11fc017844706da 0x17dc34180fb08f6 0x259c4d4860b0f3a 0x131406780f70ec6) (w 0x4ec14d82970516 0xbcc00085bf0f46 0x1faa017c91f003e 0xf5e4d485eb12f6)))) (q (q (q (w 0xf861f38b9507d9 0x5c4195885913c9 0x259e1cc83e707da 0x5c427e866b109d) (w 0xe3c05c8417060a 0xa3c42880030056 0x7cc179800112ce 0x5c41358662909f)) (q (w 0xbc07b8395109e 0x1d8c00f82970522 0x4ec3d1891f0536 0x13f446f841684d7) (w 0xf9c1f681710656 0x4ec07b876304d6 0xbc00f82f30002 0xbe14b829b0522))) (q (q (w 0x17c209dc4a30bb5 0xbe07b802f0536 0xa6c14b898d02e1 0xbc07bc01f0522) (w 0x1e0462b871e805f 0x22ec5b5856c84d7 0x136c4d98ba28657 0x42df8b8d140a)) (q (w 0x3dc00f802f05e6 0xbe0878746803f 0x1bfa00ac0150301 0x86c290401f803e) (w 0x7f207bc4a306ee 0x44c00a4181955e 0x22240a981ff022e 0x17ac03e821b06ee)))))) (q (q (q (q (q (w 0x1aa442a80f70fd6 0x7a00ac7c90b76 0x24543b5401f8532 0xdde40081fc81ef) (w 0x148638383f30ee9 0x2e141f0867d14b9 0xcd401f456d8732 0x2dba19ac0950136)) (q (w 0x7bc5de467d836e 0x1dd623a8b848e3f 0x181235dc1f30d75 0x16f44be46058a22) (w 0x1e8e28889508f03 0x13b2400c0b716e1 0x144c1f144ed8b86 0x213e2e48b0e87c7))) (q (q (w 0x107a121c9d10485 0x172c3e0441f8472 0x1ab62e886ac8f83 0x1cba345c5cf0d15) (w 0x171449c472f8b8a 0x237e5cc82d89177 0x244a344c5cf0d11 0x1714420491f8b9a)) (q (w 0xe1618383849083 0x1da43b388cd0f85 0x25460f481709273 0x15b61cc856d1511) (w 0x1c244b3c5910df5 0x1ba42c986ee92fb 0x268e06b891c931b 0x209616c8a751049)))) (q (q (q (w 0x240e2ed890316bd 0x1bfa4d4c07d14ed 0x1da43b68767154e 0x213c35587c2935f) (w 0x60c289886c8d57 0x26ce12f800890db 0x2d9a4e1cb390e51 0x138a481c5db1206)) (q (w 0x240c1c849df8a26 0x1dee1f8877a8723 0xf42481c13b0f19 0x270a3a2c745176e) (w 0x70c10349c3803e 0x288600f87289433 0x1ba252ec3990879 0x1ba63a387111352))) (q (q (w 0x26a63a485930ef9 0x29a622c80790bc5 0x25da535c5910e9d 0x16a538c399068e) (w 0x128c5524a778306 0x1ea435f87091503 0x1f241ff87050e9a 0xf041f047058722)) (q (w 0x155c13180ef0a96 0x3bc4354a87873a 0x2a560c88b5c90d7 0x1bf2552cab503f5) (w 0x1c1e383870d181e 0x19b2553c7970721 0x66c46d466d9662 0x16fc28980f51563))))) (q (q (q (q (w 0x303c3ab40f58cda 0x1804481868d0e8e 0x1dbc6078752957b 0x11ec341866f0e8a) (w 0x11142208387088e 0x2cc44e18abd068e 0x2f943a547458e52 0x270c3a2875b0f26)) (q (w 0x1ef437f474581ea 0x2cc455e81271036 0x1ef608387290ec6 0xd442298555094d) (w 0x1f3c2ed820f176a 0x1d2c20a858d163e 0x1ca43ad87930f0e 0x114c3de874488a7))) (q (q (w 0x129e4e18b3101ea 0x11ec34387b3135d 0x152c2a7843f088e 0x206a2edc263073e) (w 0x242ed8123115e 0x1ca42298abd094e 0x19b407a89c30ec6 0x291207acb391662)) (q (w 0x3bc42844a7825a 0x129c0f1425f84be 0xe461c880090bb7 0x1d3438485890e09) (w 0x3d412f839107fe 0x2b8c47c43919672 0x2374083812d024a 0x162c572466d8012)))) (q (q (q (w 0x2374083812d12f2 0x33c336874d0012 0x9842898a8710a2 0xe4607a83910b7e) (w 0x1ca41ff87070955 0x19b64e18b39154e 0x15b41a380cf12ed 0x27c41cc8a870012)) (q (w 0x19b44e18453157a 0x2ce41c8872901ea 0x105452885e481eb 0x223c32284ed0cb6) (w 0x1bf4418858d0f92 0x12ac3a687a90f4a 0x3d41ff83f707f6 0x27e207ac9c30722))) (q (q (w 0x1afc49c419b8336 0x66a1c8c5db0f92 0xe44004419b81ca 0x1e9a1c8c0f50336) (w 0x2f5c5ea82ed14b2 0x2ce41c842ed920a 0xf9c4ec88508723 0x1d542a8845381da)) (q (w 0x25b2255c7610eba 0xfc41f784ab0432 0x1b6435a87c90e52 0x78c0cd863c8957) (w 0x12ae4e184aa83c7 0x2df43c7845300f5 0x78c36c86b50956 0x2ce41c883ef01ea)))))))))) (q (q (q (q (q (w 0x166c2cc883280f7 0xe4662388dc83c7 0x16fc289819b0012 0x2a9c03dc0f500f6) (w 0x1d84540875c88a7 0x1f244b644ab8eb2 0x1afc25585518432 0x3092255c7970f92)) (q (w 0x14f417c8865049e 0x1d2c5be878f05ca 0xe1c255875b0f26 0xfec3b180ed07ce) (w 0x1ad422983ef07e2 0x1f2436c86450d9e 0x1e5c07a89c30e52 0x1d22229cb3900f6))) (q (q (w 0x240c60785a51622 0x1f2420089050d52 0x100639489c30ea6 0x1aac2cf859d1065) (w 0x78e2c681e30e92 0x8640f186e10ea1 0x270c20087290ea6 0x28720f1cb3900f6)) (q (w 0x2418f8347024e 0x1dfc10989eb05da 0x105452884470e3a 0x1914482892d0d1a) (w 0x1ca43a5858d0f92 0x214033809a824f 0x27ac00488cb02b2 0xdb438e877f041a)))) (q (q (q (w 0x24b43468415088e 0x49c2c68905176a 0x78c3ad87930e96 0x114c03d80f51386) (w 0x5fc08e85d4810b 0x13b444184250c56 0x1fac44787d50cd2 0x128c4188043089a)) (q (w 0x1d843a080090eae 0x1ca42a886010eb2 0xe1c2ab83fb07ee 0xe6430083eb061a) (w 0xfc43b180ed07ce 0x1ec229808507de 0x26e59c89c301ea 0x77c1a781771051))) (q (q (w 0x15542d584910cba 0x191436786990aea 0x24243e486db0e5e 0x1e1c1fd83f70e52) (w 0x2ce4226874b05ca 0x26c3ad87930efe 0xe1c1cc830d0c02 0x1d8c07683e707d6)) (q (w 0x114c04283ef07e2 0x1ee4e180f500f6 0x1d9a042c9c30ea5 0x26e042872912de) (w 0x1c6c3be8b450f11 0x4762f8809a81eb 0xb5a093c58f0ec9 0x66c00441779366))))) (q (q (q (w 0x66e08e8a4502ff 0x2e34135812712f1 0x25bc39441df819e 0x77c55880f503c7) (w 0x1ca4092812d00be 0x5fc0cd8107010a 0x49c3b5417f823a 0x5de52281768337)) (q (w 0x190c2db84eb0d59 0xd4c42883e712a6 0x4b45248ab101ea 0xd4a07ac729024a) (w 0x2412f812b0242 0x5dc07a8c2b1562 0x1ec0bf83ef07e2 0x1da408e80850e52))) (w 0x1eb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1004403330808021039),(10,316949526759176601598825979921),(12,515043509127709532471063355532),(15,106115154051119),(20,999917878962176135),(23,981886977240703003),(29,954875282531164297),(34,14966702233),(35,12987642871351694524544),(45,1071953480082833547),(50,1139543212379611305),(53,10552672637127211581454),(56,1135026965348057115),(61,5111781310923742174502445749633145),(65,1697181528371671154694),(66,122058072653888),(69,11678122127),(70,9335146994218279608473),(73,1071969424813547693),(77,569519520206555566062516969560),(79,1558314196654440474),(80,576527830096551983),(88,990879889489027212),(92,8191327264457341853834),(97,282277532887434866873424109578),(101,54407565547911714012545164),(122,41210936217156788815089842547479019641),(123,16241868923),(126,1585406172894068816),(127,37478951172067865624117276),(128,576511335945920571),(129,596758433787095266784433242256),(132,224852074258438),(133,1841985993033531402),(136,12765561280206010277917),(142,5030607101225820820718175445262449),(143,4722915947865526550542),(147,14630740083),(151,102265051635847),(157,4722915988552222040152),(158,8117346603139205382289),(159,63140926257734657715737494368144728136),(178,119857237680263),(180,222104838832168),(186,1135026962529476624),(189,138553432137851),(192,1360166255524700202),(205,16242131067),(209,891425031574052344718489616454),(221,8187813948),(222,1139547611231740086),(226,842273746907775115),(234,34759975017706603029930001),(240,176477455179814),(241,6420011935335155695681),(257,55012618834602977764950150),(282,133603616317623),(289,9335056922223987499165),(290,4868293345967603203088656224075916),(291,981887535050621074),(293,17833685210871661313736710),(296,9150454355355659141272),(303,69521167570066619963170950),(314,139104395862216),(317,134702188298408),(326,75264524642108318028071063),(357,562985691509047338),(359,8681188259887607844023986186043407),(373,16624574905800796888285198),(376,70374851797017),(378,4612095889978306289712),(384,1585403418477854812),(385,3173218324833016274950),(396,8523413698179507732623),(397,69521425955105635021537414),(405,74962440810696296556298390),(407,9187564047074940551344),(409,16980517040),(410,435805674616520401644369838214),(411,1094502817254269129),(416,3283898792024321122314),(421,14228717645),(426,391848905400516646),(427,7464233779847732961745848897241160),(428,1020159311159652016200616706113),(431,130857051988138),(440,1572993),(443,216198623455821838),(444,16376365180),(445,139104933011609),(449,16107839632),(450,14295900304),(455,1117024664419500176),(456,133603213631627),(459,1094495120135913672),(465,96723363809133164656861231),(471,517250467903362317216321232516758247145544),(472,4612240027708249800769),(484,1139544312226996437),(486,133055538217083),(491,119859250724886),(496,74961592138866218084008086),(497,102816082657450),(518,136903761952921),(520,119311374590104),(521,136354006220952),(522,68723839295536),(525,38690127751186659511296026),(526,576509136183967758),(527,1085470326144606353),(528,130307363135666),(541,1121530463943147702),(552,16980336845),(554,576527828620255258),(556,224306613780509),(557,16912711773),(558,37480131907821365445066780),(559,1071986468854644940),(560,121510733349021),(568,138553297944732),(569,193521630511121),(576,4464621029226627407889),(582,1974494),(585,1121528814004240556),(595,14698373259),(596,2031745),(598,127008761438377),(599,34457559077345613054541842),(601,1085497817962438868),(609,1121530462063894697),(611,9187577558973267247304),(612,9150670557827942711496),(631,1035947769452257382),(632,4132561611054912176172),(633,16175030487),(640,1139543211104600221),(642,1017936125963354250),(643,986374640459923590),(652,931037306821224788545969520705),(653,999917878961135639),(655,981886983549706264),(656,1080981568514555993),(657,15906709713),(663,7627072414731321083390044207374374),(669,981886985562972214),(680,4722915988552221728815),(681,139104060399773),(683,8966117537701804040339),(693,1117027414004564148),(695,9298280542513911234761),(699,544999333566283856),(705,1121529913046409394),(706,16108036313),(714,14757953772949051490362),(720,1837519781365383240),(724,6899861494274374975636),(733,28992077946),(746,213856219643910),(747,38690090808156164995727385),(748,216055242899462),(750,213308745809960),(751,34456525915544702910005266),(752,222652312666118),(753,224851335921670),(755,3449143),(756,4722875446807511965744),(757,3514655),(758,3547451),(759,86745150486849544346501212),(760,16644243545),(761,9298276039463032750258),(763,3449113),(764,3514649),(765,3547417),(766,27202970889757340920266758),(767,47832447205402),(768,138553096355963),(769,119859250946183),(770,133606166577325),(771,106114684493969),(775,120409073868934),(776,19261292666),(777,194069641224206),(778,14610379820359375077434),(779,3187015),(780,1004405532986228875),(781,9187564047075276095689),(783,1445758287944736782),(786,9003105606937009897652),(788,316946806048744545341571121166),(789,213310893555784),(790,3055923),(791,194067493699606),(792,1121523315976691881),(793,1400676665629884454),(795,3547447),(796,3383611),(797,3416379),(799,13208332681418425950255),(800,981896331747737756),(807,3547457),(808,3252579),(809,3099395317538511470598),(810,132506319544525),(811,3285347),(812,9335147005764091469994),(813,224306009833544),(814,1441220604597854256),(817,16980541613),(818,342314804574240774),(819,16912195675),(820,3514715),(821,106114483200145),(823,3383639),(824,188574834851928),(825,3514711),(827,1616818107568144398),(828,3383643),(829,1292601818639646749),(830,128103306305670),(831,139104396050640),(832,130857722667147),(836,1445794576190799920),(837,508963938403483665),(838,8389353560),(840,8389353552),(841,1441222253865295901),(842,195164521971718),(843,3383655),(844,3449191),(845,11585073225236054728730),(849,1071959527396786318),(850,76473745654671270393635016),(851,8892402621749313249456),(855,38690127697123120131727374),(856,1099011914909311159),(857,1396214294466838550),(859,599232500034174211926862971030),(860,121510599155912),(861,1080969473349263407),(862,1035943925054292115),(864,576527280542285912),(865,21542994042),(867,38689795678261536532955184),(868,38690090862199362336251929),(869,837769592356388891),(870,133605831188693),(872,4722929499901061333084),(873,133605831123122),(874,16175128798),(875,70376932212816),(876,27918336122),(877,28186771578),(878,28455207034),(879,4722915970408535080982),(882,1080969475564880044),(884,86446239720617425618026543),(892,117659959230487),(896,117657945169943),(907,11437823592292419944470),(911,138554573168781),(914,819750799357165583),(915,14832836817),(917,8781442908838840983698),(921,1139547061408899245),(934,1135043455740772441),(943,8781438404139701903502),(952,139104932274290),(954,1094495120471548039),(955,1116976279062528092),(957,1135024762164027481),(960,1004403333962997902),(970,8781474434036165386382),(971,138554706968699),(973,1360113478899417105),(974,3383583),(975,2629919),(976,132504104575136),(977,1094502268303753416),(980,1117024659184681049),(981,157236270161942),(982,238052857880624),(983,157788509052976),(984,12550815771),(985,3449209),(986,3088705),(987,133606233923782),(988,119311441690777),(989,3383599),(991,544997684231667737),(992,66528238829648),(993,13872496542763753201752),(994,1035947773545725979),(995,2892063),(996,27717009530),(997,130857051578507),(998,15906660574),(999,576527830633840728),(1000,23690477690),(1001,70376932180048),(1002,3481959),(1003,25301090426),(1004,38688024574640084908064782),(1005,9150679567226287751366),(1006,3547423),(1007,11142297321521979711530),(1008,990912328102002771),(1009,73451025209694036388372614),(1010,9335147008512400974026),(1011,2596450514143161220574533717737487),(1012,1080983767806247005),(1013,28723642490),(1014,1292558934397468686),(1015,8191322754810400415879),(1016,157236270161934),(1017,226507985788976),(1018,1094477525801844870),(1019,138555110105300),(1020,999917328803635350),(1021,72846562326922064265871494),(1022,129754184671371),(1023,132502896615563),(1024,12550594707),(1025,133603213631641),(1026,157233853964302),(1027,102266796662930),(1028,139104596893867),(1029,176480206946392),(1030,1139547611231568050),(1031,1139543212849643722),(1032,1360178899841269774),(1033,14966014038),(1034,1121530463808848073),(1035,3514721),(1036,2892097),(1038,85770296107069),(1039,1117015313335664729),(1040,16912957563),(1041,10588980570453130428442),(1042,102815746990214),(1043,102814874558598),(1045,1139531664957218976),(1046,12953419929),(1047,8781690611216795689130),(1049,414379548592275504),(1050,3481903),(1051,1445681871819423758),(1052,3383607),(1053,544999332492353596),(1054,2629943),(1055,4722659247085215596566),(1056,126042102344546816096698427),(1057,188569935560726),(1058,157783609884694),(1059,3449175),(1060,23018520590),(1061,396364600662482970),(1062,1139540463063883979),(1063,13577348635934797389872),(1065,1292563332980850710),(1066,3547439),(1067,1040432131183337622),(1068,139103053766856),(1069,1117010367546597430),(1070,188572150399041),(1071,3416445),(1072,869293696008708268),(1073,106114953126063),(1075,12550815883),(1076,4722915948415617941542),(1077,8191340775807120760979),(1078,842273747444818089),(1079,129755929600175),(1080,133606502359210),(1081,3416411),(1082,1139547611231748312),(1083,132506319184045),(1084,16644571265),(1085,396364600662237198),(1086,1040432130981970062),(1087,1134992872366907451),(1088,8486340029205837258813),(1089,13208413754460270542886),(1090,576496489652731918),(1091,1288131758479573079),(1092,70376931639310),(1093,16644964481),(1094,1085498366644265136),(1095,3481969),(1096,23287824506),(1097,1135039063399211180),(1098,1441222253865197585),(1099,136352328237229),(1100,8486484158686758821927),(1101,6604510906214559211546),(1102,14631256091),(1103,12550840474),(1104,1094475326778589318),(1105,134154512908402),(1106,1918659564040838266886),(1107,130857051480203),(1108,139104396001450),(1109,1071952929722843179),(1110,1071952928111419431),(1111,1589872933513396311),(1112,98967926169768),(1113,9335043363591987077208),(1114,139104597450972),(1115,9335052420824927125704),(1116,8191340775256492564627),(1117,68725382848541),(1118,4538191809097369010198),(1119,139102986346675),(1120,1139547611231699126),(1121,1139481082657185880),(1122,9335137998564568555696),(1123,1071959527463968938),(1124,1085498367650955313),(1125,16107307089),(1126,138554706436213),(1127,8781492452833191387306),(1128,1094495120404332698),(1129,7084252354570109820987),(1130,8191349782456284315798),(1131,13872528070710125060121),(1132,1042418960044743255793500348454),(1133,1094477526070509718),(1134,1094477526070411403),(1135,995407130629849244),(1136,1121530462131003561),(1137,16913006721),(1138,1071959527463968941),(1139,8966117539351138853014),(1140,1139532766213939354),(1141,9003105606939157643476),(1142,1585334694974251033),(1143,136905573990569),(1144,999917328870744214),(1145,128105185681579),(1146,396364601467551766),(1147,118209782145162),(1149,999919527894032538),(1150,157236001456153),(1151,1094498968359362743),(1152,1292669442698772572),(1154,70376932212824),(1155,4722915972607826870298),(1157,134156727935186),(1158,20871036942),(1159,30239925387278),(1160,139104932823154),(1161,70376931991600),(1162,12483256435),(1163,1080943083997053020),(1164,134702725243050),(1165,576509136183967766),(1166,157234122432534),(1167,67078329999408),(1168,16309174453),(1169,30239925420054),(1170,396364601467518990),(1171,70374851567638),(1172,8781668103664690380938),(1173,69521204589670402100478086),(1175,1445725857251131480),(1176,1094477525802115206),(1177,4722915955013493080090),(1178,4722915954463133220890),(1179,8486502191785355919560),(1181,576527826204114966),(1182,170430141227058),(1183,9335137993064527020204),(1184,4501550553319300980824),(1185,157236001693722),(1186,13208413754460270772294),(1187,4722780862419714064406),(1188,157240632500238),(1189,1121527164602957993),(1190,1121529913046130869),(1191,1892574),(1192,130304208887976),(1193,133055739748507),(1194,1121530463808970968),(1195,16912441459),(1196,1139547611231781084),(1197,1558296054712582203),(1198,999920078253867213),(1199,1121528814205984976),(1200,9298276039463033012434),(1201,9335052420824927150280),(1202,999919527893885067),(1203,837753101829955608),(1204,47832447205390),(1205,193519952724033),(1206,226507516026928),(1207,4464621029226359300143),(1208,72846562344924362912235585),(1209,134156727500883),(1210,1094477526070624424),(1212,70376931672086),(1213,14631256187),(1214,1089973374606598168),(1215,136902151143596),(1216,16711688364),(1217,70376931991612),(1218,157242646298646),(1219,7707632599821125204926016757661747),(1220,7674638245172531814415),(1221,1540278906819895321),(1222,981886983012835344),(1223,544983389170769934),(1224,9335137999664281501900),(1225,999917878961684563),(1226,136901480054956),(1227,12550619187),(1228,11438269458003526082582),(1229,1071986468854669517),(1230,139103053611165),(1231,9298276039463033053394),(1232,576510785451433998),(1233,1288077326143430681),(1234,9187550532427432255689),(1235,9335137990867450216649),(1236,1035947773545898086),(1237,9298276039463368556754),(1238,1121529913046163637),(1240,1139544311555875029),(1241,842273747645841542),(1242,1288149352678916110),(1243,544986136809275417),(1244,1071983720075436198),(1245,3394597262067853819933),(1246,1585337445967921181),(1247,16913399937),(1248,1094504467327066330),(1249,122058744193152),(1250,8523395679932774531207),(1251,8191327264457543041159),(1252,576511335207223318),(1253,139104395927753),(1254,1139544311555645621),(1255,76473524280231586459967692),(1256,12550643851),(1257,63475173277808086433841299),(1258,106114483224721),(1259,12550774938),(1261,227057742012475),(1262,71939646596776408078729384),(1263,129757540114602),(1264,132505379938449),(1265,136903762043084),(1266,16980345005),(1267,139104127451336),(1268,1441222257891876923),(1270,139104932823221),(1271,16980345037),(1272,15973703895),(1273,1089973926376145066),(1274,8929300622291043270836),(1275,133056746307754),(1277,972895730300797011),(1278,102816619602074),(1279,139104932995241),(1280,139104932995265),(1281,12550815917),(1282,133603213631661),(1283,9335174031210750632136),(1284,157233853972505),(1285,9335174031209609765079),(1286,53199119357155448965939336),(1287,133603213631642),(1288,1121529911972421813),(1289,139104933011692),(1290,139104597450925),(1291,1121529913381937353),(1292,1071953480082890894),(1293,9335174029561080512725),(1295,995415378108162204),(1296,106115154428032),(1297,11437508310083813433366),(1298,157236001693710),(1299,106113610752145),(1300,1121529913046376658),(1301,1121529913046393045),(1302,139104395927756),(1303,194072392769584),(1304,1094477525197996179),(1305,1585337445699477584),(1306,4722915988552221917249),(1307,12618090910408166268950),(1308,4243161012903637884942),(1309,30239925411854),(1310,139104530170037),(1311,4722915955013493014554),(1312,238047958712342),(1313,111611974123661),(1315,102816284008602),(1317,837769594638655542),(1318,1085498363825234059),(1319,1071953480082661515),(1321,1747432393037717551),(1322,222657211752454),(1323,1441222253865295925),(1325,120409073991837),(1326,8966117539901095993546),(1327,8781442908838773792903),(1328,12550791322),(1329,8892402596458196713614),(1330,8781695141208057569449),(1331,133603213615274),(1332,28110181767801028426719238),(1333,1116994970424639603),(1334,1966209),(1335,1049465169229701263),(1336,5030639287668170590826215370653718),(1337,1040428282691272873),(1338,12550750355),(1339,8781474434586324050059),(1340,76473524208164645633589402),(1341,1103514961828012178),(1342,4827785482278861701993465217736726),(1343,1117025214175502509),(1345,98416425255046),(1346,8966135548799832473746),(1348,8486502191235264069766),(1349,1094498968963571890),(1350,73450582456316567458594962),(1351,6125438744705404038538038238920710),(1352,71939609680754869359984774),(1353,589329282504820461436558229638),(1354,8781690611216795689133),(1355,9335174031209542615196),(1356,1139544860774793372),(1357,9150620988537844391975),(1358,1396179110363324454),(1359,1049460773398061206),(1360,16912179280),(1361,1071983720074961031),(1362,11142698173774585741350),(1364,139104596951208),(1365,1139547061408858292),(1366,1139544861110395091),(1367,9664061455),(1368,73450729886136376067539078),(1369,576527826203910158),(1370,105560699969583),(1371,29058351118),(1372,9298240007917234692266),(1373,1540279456911474743),(1375,8892118868581959295122),(1376,12483526683),(1377,824256600088977543),(1379,1085464278964977830),(1380,139104933011697),(1381,999919527357014163),(1382,8781690634858845749382),(1383,1094505566838505638),(1384,1094505566905884838),(1385,130853629149353),(1386,1860043827621675046),(1387,995415378779332754),(1388,1071952930192801934),(1389,1139541562776576173),(1390,139103388950701),(1391,102816082665626),(1392,12550840490),(1393,138553096110173),(1394,1117012564556595289),(1397,139104396050608),(1398,73450730043779953600913542),(1399,968374537145409671),(1400,1017933375103950986),(1401,12550840495),(1402,1071953480082858126),(1403,102816082608270),(1404,1071980969685639343),(1405,130855441146029),(1406,1071955679106138282),(1407,130854434496681),(1408,1121530462130831532),(1409,67103352950441142543122578),(1410,8523413698176957669511),(1411,1004399485672153223),(1412,139104060317896),(1414,1067475718978773158),(1416,111225640025577860217970735),(1417,16980517084),(1418,1121528814205984944),(1419,132506990543024),(1420,132506990485680),(1421,914332989407846546),(1422,139104932954293),(1424,16980541681),(1425,9187564047073665196177),(1426,133606166700233),(1427,170430141227046),(1428,1121524415823773900),(1429,16913465473),(1430,8187813936),(1431,1117024664621293736),(1432,136353804386393),(1433,117657945710681),(1434,14362542169),(1435,8597218688323234226386),(1436,1818799),(1437,1071984816164249742),(1438,134702725243055),(1441,106114953126033),(1443,139104865894573),(1444,21475369020),(1445,175929444278319),(1446,73146875099735434166681735),(1447,999919524135018579),(1448,119860794843274),(1450,12953510060),(1451,74962293209700666021634215),(1452,8781442908837834277003),(1453,74962256325246109491724454),(1454,1071953480082890918),(1456,8781713152855103619244),(1458,9298240007917234651306),(1460,16980517045),(1462,819740354534367366),(1465,8892402627797902033067),(1466,139104395952301),(1469,842273747646120104),(1471,13872528070710125273191),(1472,12550799535),(1473,1099011914909573335),(1475,8191345281055143190685),(1476,1585337445162647569),(1478,133603213631658),(1479,34155253821948813988233265),(1480,133605830860978),(1483,8154424767462272884882),(1485,601692661014597148005957599258),(1486,71939166783244619765596315),(1487,1396179110363324438),(1488,16711606444),(1489,106115154477228),(1490,14967038042),(1491,126456051392551),(1493,119857236893723),(1494,1288149350664855566),(1496,67078330220569),(1497,66498447125093785481150608),(1498,67078330187856),(1500,1094495120403939478),(1501,11806492730053185994799),(1504,576496489585623057),(1506,16711516313),(1507,1099011913835569335),(1508,8191327264458147258515),(1509,9150373284511226986587),(1510,981890280272298048),(1511,157233317101585),(1513,9335174031209408135340),(1516,1071980970826350731),(1517,614090803816416128956676489358),(1518,120410147537030),(1519,842259452384067718),(1520,213858971246598),(1522,8389140539),(1524,1035927981732978822),(1525,1071953480082833423),(1526,16175055023),(1528,106114617417881),(1529,213858702778378),(1530,12013895848),(1531,9335137999660925690013),(1532,16980516957),(1534,27716173838),(1535,176475307458585),(1536,1860057018808033302),(1537,1558295504352665629),(1539,139104933011676),(1540,1693419988130340967),(1541,139104933011629),(1544,8892402621749917253808),(1545,767614100285683728870908674075),(1546,2176950012070290743302),(1548,222654258888719),(1549,1918673077040220094479),(1551,139104395854000),(1552,1292559484488859662),(1553,8966189603542111928454),(1555,16980476085),(1557,824242854582894726),(1558,139104597450845),(1559,1085498367919128745),(1560,157242377297934),(1561,16643727447),(1564,842272098110234792),(1567,102815814008966),(1568,211692274780913678),(1569,130304678666394),(1573,1819486138248028170),(1574,12214525975),(1575,2064513),(1578,12987642871347533578327),(1579,576510785988304918),(1581,102816485367922),(1583,995398333932773533),(1584,1139547059864952989),(1587,1139547061072363632),(1588,1139541007517220880),(1589,100616858042521),(1590,12282331289),(1592,9187564045974891733137),(1594,139102986338472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11041c38447128d 0xf5c1a38121888a 0x474076876307e2 0x168208ec0f5019e) (w 0x11fc23d85e306e6 0x912092c3ff01a2 0x1c4c0ac8067027a 0x11ec1b68447089e)) (q (w 0x7e449a406788fe 0xc0c3f38883014e 0x19c1f883f707f6 0x1dc04081250dfa) (w 0x17ac34c86eb0fe2 0x1b6c00a84550d06 0x46c49387c90fd6 0x1d643a087570b26))) (q (q (w 0x154200ac0430e52 0x9fc00a804392f6 0x5607a87291386 0x111c23389bb0e29) (w 0x8643a183470882 0xf9c1cc80f680cf 0xfbc1f887630aa2 0x20ca033c72900ce)) (q (w 0x49622384671102 0x47400a80670ea5 0x5607a807b1386 0x19e1e685570011) (w 0x1d8c033886b0011 0x15440f183ef07e2 0x155c3b140678e52 0x10fc09283ef07e2)))) (q (q (q (w 0x16443be8789073e 0x1d2400480a10b26 0x5407a807b00ce 0x5639480850432) (w 0xfbc1f883e70ec5 0x1d4c2a8872880cf 0x29c44be407b9386 0x1ada042c0cf01da)) (q (w 0x2141f383eb0732 0xfbc1f883ff0ec6 0x1ca403d80430136 0x10e4e180f50ea6) (w 0x2d405e806712dd 0x21639480091352 0xbe204dc0b50011 0x1d0c38a82e3125e))) (q (q (w 0x1d9c10c85070946 0x2f400440ed8e52 0x214076809b00ce 0x543a9804300f6) (w 0x563b489c301ea 0x144c021c1cf17b1 0x5659c801480cf 0x1d5a03dc3950a95)) (q (w 0x10fa042c7410b26 0x164c3bf40ed88ce 0x543b640f58e96 0x4762338720802b) (w 0x2252092c513149d 0xee418d413d8d86 0x520bbc3a5060e 0x97c004417f891a))))) (q (q (q (q (w 0x5de0bb8a8883bf 0x24fa0f1c22d14ed 0xd741a441f98e66 0x8b40c1820484bf) (w 0xec19e426b8a1e 0x59c5d9403b8982 0x2ec05e854c84ff 0xc0e1df893685db)) (q (w 0x210218dc6cd08d9 0xbda1a7c63b05ca 0xac1f543538c9a 0xe960e582dc8057) (w 0x153203dc56100f5 0x20da1dcc263073a 0x1d21e6cb4b0432 0x25e04b809d03d6))) (q (q (w 0x10062e085c30f21 0x2e6a229c11b0849 0x2ffc17b44919136 0xc14183846c8957) (w 0x47e0be811e89db 0xc6a283c0871141 0xc6e4e0848706ce 0x111c29ec11b0921)) (q (w 0xb9447182b90c02 0xd8c35345518ea6 0x15b644884528aab 0x15d61b183670991) (w 0x1a4434684550681 0x152c124893500a2 0xe9c1dd83c312b6 0x15d436c846d10e6)))) (q (q (q (w 0x13b415c8601088e 0x1552028c31b0236 0x13c21a0c35d15f6 0xc9422983af0752) (w 0x1154439885f05ce 0x1b6424886910d1a 0x15cc28b811b0a5a 0xae4300844700a2)) (q (w 0x2dc49540518b8a 0x1443b242e7800a 0xb9c40340518ede 0xeec1e1854b0536) (w 0x14f41728752874f 0x111c20082b90c02 0xe1c22943af80a2 0x21cc2768447126e))) (q (q (w 0x144200831b0db2 0x1dda248c2b90c02 0x24840b844f182b6 0x13c417f8afb035a) (w 0x10942138387067e 0x1b644398471088e 0x46c15c86010802 0x1441d784910b7a)) (q (w 0x18ec42043af8eca 0x15b2248c6090803 0x245a278c937070e 0x2bec17f453d82ba) (w 0x16f429e82ab02e2 0xc2c2af835d09e2 0x11c427684c7074e 0xae430084470636)))))) (q (q (q (q (q (w 0x17141d7855100a2 0x2412028c76f0eca 0x180422383ef0b8a 0x1463b782b900a2) (w 0x1c521d3c3150fdd 0x15321d7c7651806 0x13c61f38a85016e 0x1c5425780a91239)) (q (w 0x154642281508a7b 0x41606380e70209 0x11ba2ccc4f51631 0x270424383671362) (w 0x167e1828a1e8b3b 0x14f22d0c0f1138d 0x21cc2f584250752 0x1b643f58455064a))) (q (q (w 0x164c08d89050dae 0x14f629684470796 0x27ec229c59308a5 0x1fac4938669019e) (w 0x2a433245a58b26 0x256c22a804d0022 0x46c49387f108a6 0x21e43f585eb0cd2)) (q (w 0x158c0b845ab8b26 0x1d9422385aa8b83 0x15d41dd846e8b57 0x19a41d745c3926e) (w 0x1d6a1d7c5930fd6 0x131a2edc5cf0ba6 0x156c2cf859d1592 0x176c2d287648bcb)))) (q (q (q (w 0x17944ce84bd065a 0x111c2d5855b0b0e 0x167c2e145a580a2 0x2a422d5c4f51382) (w 0xc4c4dc83eb004e 0xeba1f5c511090e 0x24dc1c387651116 0x1442d5859f0b3a)) (q (w 0x273c4d3830a875f 0x1d9a2d5c4f50a16 0x1a643b68769128a 0x120c3b285930db6) (w 0xae41f284f1061a 0xc2c1f585ab1116 0x2ce41d7846b08d2 0x164c2b643e580a2))) (q (q (w 0xf941c387651116 0xebc23584690b56 0x222a1d7c051088e 0x16941d789c3091a) (w 0x13d458484c8875f 0x167c028859d07cb 0x14f6445853c89e3 0xc022e1c4f10eca)) (q (w 0x8dc2e045e59116 0x13d42cc85b1047a 0x111c3e885e48b83 0x17045f885931116) (w 0x1dda2f2c051133a 0x179402285931116 0x1444ce85c1088e 0xebc2d285c30eca))))) (q (q (q (q (w 0x13c6278853c875f 0x2aa229ec5c11339 0xebc2ad88ef054a 0x15d21d7c0510b4a) (w 0x24122d2c59f0b3a 0x13c42358a2d1116 0xfbc02884470b26 0x2a62278c765075e)) (q (w 0x13c4028855b077e 0x13c4203899d075e 0x1ac2028c051075e 0x20743b743af8fee) (w 0x236c0158ab089e3 0x17060878a088057 0x1d44388867b0dd1 0x5f437345c38e8e))) (q (q (w 0x97461c45e58de2 0x18f60a08c5f05b2 0x12ba321cbc91605 0x17c5ef44af87ee) (w 0x1d4a336cb8d141e 0x2acc37f467b965a 0x64c24f46878e62 0x2d2a353c515062e)) (q (w 0x1aae3a987691016 0x1cc22c1c2610b05 0x131a356cba71826 0x1bea35ac9370a86) (w 0x1443a146b7900a 0x1b8610688c68d87 0xd7443746e9923e 0x1ba43a946eb86ce)))) (q (q (q (w 0x231a374c17b0eda 0x24dc12e86e910c6 0xeec1e183bf0a96 0x13b418d86eb08da) (w 0x1ba636181cd0a26 0x1cfa181c3bb0605 0x162c3b746fd8d1a 0xe1c26d89608e0b)) (q (w 0xb5c083842505aa 0x2e9c1404707888e 0x1ca412486db0bce 0x1b6443985bf0e0e) (w 0x1c141818b2b0e62 0x1ba418d84ed0d86 0x11422387768e0f 0x2cac374870702f6))) (q (q (w 0x105c0c48c6a8e0f 0x77c47b802b11b6 0x77e04984e503a2 0x77c384c4db1719) (w 0x11b41d7836706ba 0x77e18d84ed0606 0xebe1dd83c3178d 0x1c4e35d8aaf06ed)) (q (w 0x8c5078245020e 0xf7c0dc8ab111b6 0x1ca42ba809309ca 0x11c40ef85bd18be) (w 0xda41b3836309da 0x1fdc5e3846d06ba 0x8d4130831b075e 0x77e36186e90e0e))))))) (q (q (q (q (q (q (w 0x1da45d3821910d1 0x139c0dc83638ea6 0x238c49b84c70a7e 0x1e1c0be873886d3) (w 0xda41f786aa8aeb 0xda639488e3088e 0x1ba649b853f098d 0x77c246870506d1)) (q (w 0x1b0c375835d06ce 0x13b418d830308da 0xb540e3897e86d3 0x123426386b50abe) (w 0x26fc38289048d6b 0x1b0c24686b507de 0x13b40ef844706d2 0x2afc2d443698636))) (q (q (w 0x23bc132863d02e2 0xf141e18a110a96 0x1bac23689e30776 0x35452045a9839a) (w 0x1cc45d386ff0b76 0x23bc158463d91c6 0x1ad61dd83c31422 0x28440818c7102e1)) (q (w 0x1c9c1ea809306ce 0x40e2de86b913c6 0x5f435cc0d5107d 0x1e3439f870d041a) (w 0x11b42c585550ec2 0x1ca408186b50c7a 0x13b423885a9008a 0xda42de874311c6)))) (q (q (q (w 0x40e02881df0636 0x11b44f183c3098d 0x5ec1b145a989da 0x1bac27287290372) (w 0x40c2d4836706ba 0x77c02888e30e86 0x1461b485bd0636 0x24c11e82a502e1)) (q (w 0x1e82081c35d0aaa 0x2c021b1c9d70282 0x11b41dd83c31422 0x8f40b841038206) (w 0x1c9c1ea8c111422 0x40e2de83630206 0xfbc263855f12fd 0xd74049817b120a))) (q (q (w 0x1b0c08189bf0b52 0x111c1b485bd00a2 0xc6c27681df08e2 0x2e84285834080a3) (w 0x3c461f84e68207 0xae01586e90aae 0x16fc01587090b05 0x1bac1ae836709da)) (q (w 0x1441d7846d0206 0x2e82015c1df0636 0xd7401585bd0126 0x77c36183af08da) (w 0x19dc247402b80a2 0xae015876480a3 0x315a081cb2507d5 0x77e37f85f101aa))))) (q (q (q (q (w 0x192218dc59d0055 0x1cc45d38b4b11b2 0x1db43b487670946 0x11bc39485a50683) (w 0xc6c01583031672 0xd221b1c59f10f2 0x13244378385149a 0x1ebc4a4436989ea)) (q (w 0x2bdc1028077041a 0x18cc14043eb839a 0x1da425183eb02e6 0x1ec241824906d2) (w 0x114375846f0d9a 0x1c54398876703be 0x16f42cf87650eda 0xda637082fa83bf))) (q (q (w 0x1b0c01581df06c5 0x77e3a988790636 0x2ce439481030681 0x21e4234846b0b56) (w 0x1d4c01581df133a 0xd8e5fe86448207 0x69c105807705f6 0x834083825d02e2)) (q (w 0x73446382d905aa 0x12ec0b8420b90f2 0xc4c24387b7139a 0x354106883e87d7) (w 0xd045d386ff0b32 0x1ca402283eb0e62 0x16f443c82430416 0x77c3618103133a)))) (q (q (q (w 0x1962081c7530056 0x1bb20efc4db099a 0x1d9c3b486ff0902 0x150c123420b8eda) (w 0x20b420b4341873a 0x139c0e38341126e 0x11bc54c836706ba 0xc6c0ef89b10b3e)) (q (w 0xac08186c30b7e 0x20b40f288248683 0xfae0ad83a705fe 0x2734128815d0415) (w 0xfac288848d03be 0x16fc1a0846b133a 0xac3618103088e 0x231c12e886283bf))) (q (q (w 0x82e2de81cd05aa 0x5941ce88011255 0x1ec16b8247082e 0xd9c1bf809880f7) (w 0x4c402984e500b2 0x1662cf82d90c82 0xd062a084d50b61 0x11bc1ae836709c1)) (q (w 0x6cc02c437f9362 0xd040b08aa91686 0x97413282510a82 0x16f41bf859f00f6) (w 0xc6c1f2820b008a 0xac36181030b3e 0x974430405983be 0x1ee0e682d5118e)))))) (q (q (q (q (q (w 0x82e4e684d5184d 0xdfe16a8c5f04a2 0xf7c19e81ab0059 0x117c2d6854707aa) (w 0xb641c1808b0682 0xc5401b814102ba 0x9743fa817104a2 0x14f44ce846b06fe)) (q (w 0x164121807b13a2 0x1b0c08181df0b7a 0x90c03d80450056 0xac0ef85bd00b2) (w 0x1aaa02cc1030d86 0x40e1f7807b8bb6 0x131c0efca1502e1 0xeec1df8a1111de))) (q (q (w 0x1b0c18d859f152e 0xc6e01580590ab6 0x13541a0cae102e1 0x156c26188c109fa) (w 0x16418d8a13133a 0x28ba02cc02b0d86 0x1d4c3b483010432 0x1bac636872910f2)) (q (w 0x28141d7844708de 0xc6e02c86c3091a 0x7401180950e25 0x6e439488db0dca) (w 0x41c0a0814301e2 0x2ce4507866d171a 0x1b0c502848d0636 0x624558401d80b2)))) (q (q (q (w 0x7440b888f711b6 0xd7437584e5184e 0xebc2ce846f06ce 0x16f40158059140a) (w 0x62410582b68283 0x2e3407888db1006 0x1b0c00e81410cda 0x1b0a00ec0590056)) (q (w 0x7602c801d046a 0x743618a051741 0x23343b6401d80b2 0x2bbc07780088057) (w 0x5f41754059851e 0x50e2ae88ee8283 0x6263b189690e61 0x81a011c0230339))) (q (q (w 0x196a0cecac714de 0x52a105c3f907fa 0x1a2417d423583de 0xc6e086815285d7) (w 0x298a1b3c0d10bc5 0x30840aa437f8a1e 0x2b432943af80fa 0x28c32940ad8756)) (q (w 0x143419743b5876a 0xfae2b38954865f 0x11ae4af81ed065d 0x11b600286bd1511) (w 0x34407c80a302a1 0x11c60038b588147 0x95a240c4d70b69 0xd2212bc5590c5a))))) (q (q (q (q (w 0x173c17844bb86c2 0x13b610d879a8993 0x1bac340842d0691 0x13f44f289d710de) (w 0x213457d453d8b7a 0x2bda2abc5bd09fa 0x145424f45598042 0x106e2c7841a8b07)) (q (w 0x14aa2cec12b08ed 0x16962de84bf035a 0xdfe0b881c306fd 0x161a2d4cae113e5) (w 0x13d435245ab966e 0x3f640b80fc8bb7 0x89c39488950c9a 0x2c8c58a836d0dda))) (q (q (w 0x1d4c0b8850308d6 0x27fc28683eb06e2 0x16ca1f5c9550ad2 0xd6c22f446b90b2) (w 0xa540ef435b89c2 0x4f437641df853e 0x142c43b8b230e52 0x89c472413d8b22)) (q (w 0x71c454462d8a1e 0x1dac2b3813d0e86 0x5c40ef855b0912 0x1d9209ec29f052a) (w 0x77e3b5858f0bb6 0xfac1b8813d0ea5 0xdb44648912827b 0x111c42c84bd0dae)))) (q (q (q (w 0x1b5a2edc75306e2 0x97a31ec61b06da 0x138403188b50bb6 0x18e454850b09ea) (w 0x111c1ae863d0615 0x18c2b385b506e2 0x18e28584f509c2 0x18c1aeca130911)) (q (w 0x189a031c3eb09ea 0x1ca45d381fb01fa 0x8341b68743039a 0x6e42cc861b0b22) (w 0x230445481df0ed6 0xd7428584f506e2 0x18c1f5813d09ea 0x16cc21784e680c7))) (q (q (w 0x5c44bd84fd1012 0x230414a81b504c2 0x21d42ad85470a92 0x179c06a828481fb) (w 0x2e9c10c81fb0c46 0x1d0c0dc81cd0e52 0x4f637f87310b22 0x2e9c0efc2190d71)) (q (w 0x1bfc09e89df0e52 0xa7c398876b178a 0x1da43a9837102e2 0x4f607e8b1d00c6) (w 0x2794273843305b1 0x163c3b2813d038e 0x3f43b585910e86 0x21644708340827b)))))))) (q (q (q (q (q (q (q (w 0x29ea1aec4fd0b5a 0xd742d989ed132a 0x1d0c27e82d514ea 0x1dac2c787650b22) (w 0x1bfa1aec13d01fa 0x2e9c2df80450d72 0x27b44a8829f0e62 0x23bc4a843eb8e52)) (q (w 0x1eec0fd8ba7052a 0x8641f585ad0fe6 0x6e426881cd0e52 0x16443a1813d06ba) (w 0x1d4c1b880fd0ed6 0x2b5209ec0630ed2 0x14745d086a9174e 0x120c3b384eb09fa))) (q (q (w 0x1d4c1b882191426 0x4821aec4a10912 0x10a4380876307e6 0x301c2a583370862) (w 0x9dc398897b0dfe 0x5c45d083e3178a 0x156c27e84d309aa 0x1ca450981b50912)) (q (w 0x21d42ad84c706ba 0x1da41b8813d0912 0x121c07e413d80c6 0xcde28a88c681fb) (w 0xcdc57081ad02e1 0x1d0c0e68b390a7a 0xcde07e876b0b22 0x15a42c384b708d5)))) (q (q (q (w 0x27dc215894e86bb 0x1d9427e81c713ca 0x1dac2c887430b1e 0x1ea1f5c13d01fa) (w 0x11ae37f844707e6 0x11ac2da84d513e5 0x1dac2c887430ec6 0xc4c228830a88d7)) (q (w 0x159c0d4849d08d6 0xa7c4a582af11de 0xd741f581710972 0x3f43b5858f0eca) (w 0x4f419b87290a22 0x13bc3c640fd80c6 0xfd406b83d0827b 0x25ec2b68742866f))) (q (q (w 0x2cec24c435d8eca 0xc662de8b5b0632 0x8221f5c1c30ebd 0x23f2235c5bd10c6) (w 0x26e225bc7dd0f62 0x11ea273c5bd0512 0x1a0c28c44ef889a 0x182c3ce87b30c8a)) (q (w 0x70411188c68a33 0x7de0fb82848a3b 0x1b4c05e84370741 0x14f612e82d70a9a) (w 0x8e10380230409 0x177a2b4c0bf04d1 0xa04142826d014e 0x874327863705ee))))) (q (q (q (q (w 0x29e48985bb043e 0x8760e6851306d1 0x2aaa2b6c9190b61 0x2784295458f984e) (w 0x15341768b968b5b 0x2f41d045db85ae 0x194a1d0c3bb0862 0x256c05483a9009a)) (q (w 0x4433484550222 0x25e43f585eb02a6 0x1b5c4828325021a 0x4460d688b08153) (w 0x9cc45243a985fe 0x3e40d2800d03ba 0x55407d82fb0146 0x9ce2438504834b))) (q (q (w 0x10f621e8b1b087d 0x1b620d2c1a505ed 0x256c388461b86e2 0x46c3a546238e32) (w 0x94c49a46278efe 0x7ee10c81fa8c7b 0x233a329c22d14e5 0x19662de82230382)) (q (w 0x27a232dca2d00c5 0x1772336cb9f107a 0x53c5f982cd05be 0x16ec2f6824b1276) (w 0xc3a2eec2f306e2 0xb043ec46778646 0x22f2340c5b906ee 0x3542a882c70582)))) (q (q (q (w 0x1a9606a89268d13 0x6c660f81b10cfd 0x2bda1d3c305074d 0x7342898207034e) (w 0x1aae0748c2a8cff 0xb5408381b906ed 0xf4235ac21905ae 0x1b1429745318a62)) (q (w 0x2be2297c5b90d3e 0x1aec0c046bd8a26 0x16f4449835a8303 0x1b6655a87688d87) (w 0x744370c7cb05b1 0x1a419a46e98b7a 0xdc400040698006 0x2cac32c8a208dd7))) (q (q (w 0xa6c5a346598536 0x2e8a32cc65904c2 0x2212cc65904b2 0x280c5aa46599002) (w 0x27c400e425984b2 0x172c36047018b7a 0x1c04598854f0e0f 0x111c613856b0532)) (q (w 0x23aa389c5b10b6a 0x1b3636685470852 0x1c4e38984fd16a9 0x1de423b89a30239) (w 0x222c23d868f0fba 0x111c38582590e9e 0x15ac3808b310e26 0x13f42da816f0b62)))))) (q (q (q (q (q (w 0x2314237411d8532 0xf0c08e8bf70aaa 0x88c27e85b10b6a 0x1d0a08ecb550b7a) (w 0x16f450c43c384b2 0x17ac3f8446f8446 0x2cac03b85558fd6 0x106408e82590c02)) (q (w 0x1ca45aa83c308de 0x88c2de8a948787 0x15ae2de8b5c88df 0x1bfc0158973066d) (w 0xa2414c86c10a9e 0x11ec341866f0ad6 0x2cac3b6822307e2 0x110a360c813023a))) (q (q (w 0x17419e84ff072e 0xe0c01e84710ffa 0x116a01ec5bd0112 0x104c01e83978cd6) (w 0x29fc2628489088e 0x8140c7831d052e 0x11d411185bd0386 0xa6408e86c108de)) (q (w 0x8140c78088807b 0x88c2de81c30086 0x116c360403d807a 0x19ac0f9811d0786) (w 0x1fac1038601007a 0x2cac11185bd0386 0x7cc1e18259023a 0x63e59580468087)))) (q (q (q (w 0x11ac10381e916ad 0x5bc2de803d1196 0x63c40f847f0446 0x10c40b8b2b0532) (w 0xa6c08e81f30786 0xf0c08e86c1072e 0x1bea01ec29b03e6 0xf45d140438f7e)) (q (w 0x12a400f403d8522 0xf614d803d0e52 0x4762548a01189d 0x2b620c7c44d0201) (w 0x64428a8acd1546 0xfcc06c83d284b3 0xa5e53689c28523 0x109c31182e90f09))) (q (q (w 0x182431d8873059a 0x7a14ccbab175a 0x2fb414b8729023a 0x1b4200fc03d052e) (w 0x1c242df4297889a 0xa3c0d489748537 0xa6c130854904fa 0x1b4c2ed85b48537)) (q (w 0xa7c26d85f309a2 0xb365c6826102da 0xade15b84db1721 0xb3415b829512e9) (w 0x2e3432c80e901e2 0x9842df829b0722 0x5bc4f9429b803e 0xb361f887c2856f))))) (q (q (q (q (w 0xba628a81931371 0x11ea18ec50f0a55 0x19bc298439187e2 0xc7625f831c872f) (w 0xf0e18589e30b41 0x12400681370bf9 0x28c07d80f90582 0x1f742fd82f702aa)) (q (w 0x23d41e886750c9e 0xdc209bc0d70b72 0x143c0f1403d807a 0x104e23a8a5c83c7) (w 0x2b42031ca0100c5 0x1c04366446b8a22 0x47608e837088df 0x27a2238c5c51379))) (q (q (w 0x17445dd44c58b8e 0x13fe2e78b8889b7 0x2992277c5c509dd 0x172c0bf45a18a2a) (w 0x1a60b5806882ff 0x672181c3070605 0x2fc173419d8a1e 0x77e2e881de817f)) (q (w 0x196a173c5c70cd9 0x17442f445c59402 0xee183803a8b8f 0x1462183c5d31469) (w 0x173446c45198b9a 0x17362e688b28b9f 0xbe2175c5d305d5 0x5fa17cc2f306e2)))) (q (q (q (w 0x172409d417f8ae6 0x172628589908277 0x11b201dc37d0075 0x102c3ba437d81de) (w 0x17f40248a2488db 0x174e2dc857a8ba3 0x9c41db80a504ad 0x3642e980f90506)) (q (w 0x19d431b85fb07ea 0x152a052c66f0d7e 0x95e16b85b30742 0x4da138c3f10e0d) (w 0x4b41d243b787ea 0x176e045802c874b 0x9b40ee81a101fd 0x8345f540ff85f6))) (q (q (w 0x191407f82828343 0x1544305879d0bce 0x3fe06a84ab02a2 0x56e151815b0751) (w 0x97a017cbab005d 0x229c33f426d8866 0x2ae445f81708bd3 0x21c410184b303da)) (q (w 0x6440c381cf114e 0x1a9c3db85830012 0xe741ee83950a92 0x16f4380890b090e) (w 0x12ce2f48af08407 0x160e29384d515a5 0x89c2948b5109c9 0x89e27c81c30ffe))))))) (q (q (q (q (q (q (w 0x124617284910fe1 0x117a2f4c6e915e1 0x2ae410345098a12 0x149231dc8a70bf7) (w 0x13dc1ad852911e6 0xa5c3b7452586be 0x2cac23a876502f6 0x151c2a789b11456)) (q (w 0x11d422f84eb072a 0x1cfa14bc5bd0612 0x35439a46598b16 0x1b84282465b8e06) (w 0x2fa4463466d8b7a 0x72e0e585bd0c32 0x15c41ee82031521 0x98414b85bd12c2))) (q (q (w 0x1b062de87e28407 0x12cc54946cd8616 0x2b6c36081710616 0x98414b84750b7a) (w 0x269436642038406 0x80e14b85bd0406 0x1c54083806d0295 0x20142e08151155e)) (q (w 0x1d9435986350bd6 0x5cc380847501aa 0x98439885bd093e 0x99414b80cd0dfe) (w 0xc5c24f818d02e2 0x1a9c02287290b7a 0x71c139406d8406 0x5c416b85bd0f96)))) (q (q (q (w 0xf7424b849f0356 0x11d42de806d0a9a 0x125c2c0854880db 0x80e2de854d07ba) (w 0x5c410189e50be5 0xf7424b849f0356 0x80e38085bd0a9a 0xa662e18aaf0531)) (q (w 0x18040a5809915c6 0x21c427e81ed0a46 0x229c0e4833f00ae 0x33433e86050f96) (w 0x5c40ca8009052e 0x64402287290316 0x125c1ce8267093e 0x80c124838707ba))) (q (q (w 0x16f423a870100da 0x99e38089e48317 0x16f424bc5810931 0x5c224cc5470512) (w 0x15c42c0c267095a 0x151c10182970932 0x208c5d642038316 0x70c13944999756)) (q (w 0x5c424b8475032e 0x1c2c089610c62 0x151c1018a85000a 0xa5c2de806d0316) (w 0x62e0bd868680db 0x1c7c22f4197937e 0x70c011420380de 0x9ce2de81710047))))) (q (q (q (q (w 0x1f4a24bcaa10ec9 0xd8427045819196 0x2ae21b0c5bd06d6 0x9ca088c5bd0222) (w 0x1dc2de811115ea 0x16061f7858086d7 0x2fe1ce80bf0a99 0x44413982af0315)) (q (w 0xdae4df806d06d6 0x6cc0888989032d 0x5ac28483610d86 0x1ca402285bd08ea) (w 0x2b8c1ae411186d6 0x334542814b070e 0x11d40028603032f 0x1144df82970e02))) (q (q (w 0x2642c080be8c0b 0x1814047803f0012 0x18041ad845f060a 0x7940e481e703d2) (w 0x26fc03685bd038e 0xfe23a8171008a 0x1ba43e58057032d 0xfc28284e9000e)) (q (w 0x1c041b580450222 0x26fc2de8475052e 0x1a0c0bd87c8817f 0x4460a58ae30602) (w 0xb4c066850906c2 0x17a42828045038e 0x2584312839d0dd2 0x16f405f85f30ae2)))) (q (q (q (w 0x26fc14b870108ea 0x1fdc0e38994817f 0x65e37486b10a0a 0xddc42f85a700e1) (w 0x2abc0c086bb0c42 0x52c5718163048a 0xd8427587cb114e 0x1b0c2848b6103a6)) (q (w 0x1ca44df87010b7a 0x180402280cd003e 0xa5c05f83b9032e 0x188a038c1b908ea) (w 0x18841bb8873005e 0x6455781810d76 0xcfc5718163060a 0x4cc0a5835b08be))) (q (q (w 0x7240f381e91252 0x6e4038816b03ca 0x7c39487010b7a 0xee40cb8045019a) (w 0xbe23a8297017e 0x22740a985ef0edd 0x2b8c0b18335155e 0x229c02b84eb0296)) (q (w 0x2ae40b580030f96 0x2d9428284e909c6 0x3340cb8601005e 0x11d42de80450e52) (w 0xee44df82970e02 0x1842017c0bf003e 0x11d42f48601137e 0x5c40e185fa80e3)))))) (q (q (q (q (q (w 0x1c44da80770f02 0xbc2f480bf0b7a 0x1f2c099407188ea 0x59c101814a8267) (w 0x3340388197828e 0xee409982970e02 0xbc23a85e90b7a 0x1412038c0bf003e)) (q (w 0x5c40e182038c76 0xbc0388335853a 0xbe23a85bd017e 0x1142f483350c49) (w 0x16f410140718b7a 0x1dc48089b4817f 0x70c0b8878111de 0x7c0cb8ae3017e))) (q (q (w 0x16f42f486250266 0x3341ea8701137e 0xe7414b847500e2 0x4ce017854f0a8e) (w 0x11d40e982d30221 0x602088c9bf0e02 0xc04122868f10aa 0x7c0cb8ae302c6)) (q (w 0x1ba43e588a70c4a 0x6e447783610222 0x2d9436181710a12 0xf542a489bf0b7a) (w 0xa5c23a8071019a 0x4cc3948547073a 0x446380802f0a9e 0x1a43ce8aaf1369)))) (q (q (q (w 0x65c1d181630c8a 0x189455c801f0dd6 0x1ba43e588a70392 0x1c406689bf0b7a) (w 0x151c1ce829708ea 0xbc2a781330e52 0xa62034c1110e02 0xc1457181630032)) (q (w 0xd6c22f814b067e 0x180c3008929003e 0xfc0f481e503ce 0x1a42828009038e) (w 0x4cc394811102d6 0xe1c1ce8071019a 0x153c2a485470492 0x1c0423a85bd005e))) (q (q (w 0xa7c2b84019852e 0x2abc0c5402f8d62 0xdc418a803b007f 0x114155830b13c6) (w 0x14140e9802f0e52 0x117c27c8171052e 0x11d400c85bd0a4a 0xe74132854c805f)) (q (w 0xb442a881080d3 0x11c0458aaf0d1e 0xc541ea83df0076 0xc2c4b08b2b006e) (w 0x6e40348009005e 0x5c414b850503a6 0x16f4292845f09f2 0x64394804508ea))))) (q (q (q (q (w 0x170c43f8498805f 0x9fc3a98037955e 0xf541ee82ab0076 0x18945428571070e) (w 0x117c27c81710e02 0x64292830b0e52 0xa5c00380cd0b7a 0x74430081b9008a)) (q (w 0xda038c475005e 0xe1c1ea83dd0076 0x258201bc4750c02 0x1bac0a58037053e) (w 0x74402a8071003e 0x1f2c39487010372 0xc2c0228007019a 0x13e40b88297005e))) (q (q (w 0x11d42de852508be 0xec14c40378032 0x9241c383d507ba 0x2b8c14f85f312c2) (w 0x1c0446e86010296 0x1c06687cb0e52 0x5c414b830b008a 0x11d4292845f09f2)) (q (w 0x13a402b833f0032 0xde01785bd006e 0x1565578b2b0315 0x15415583710315) (w 0xf541ee803b155e 0xa5c18580450e52 0x149422f84f902e2 0xdc2de801908ea)))) (q (q (q (w 0xfa40d687fa8077 0x3cc01d896113c6 0x1c18584c1006e 0xa5c022802f0006) (w 0x117c27c817100da 0x11d400c85bd0a4a 0xde3e389b4805f 0x180c0658ae308fa)) (q (w 0x1cc0b38077000a 0x27840e782090112 0xdc456981a906da 0x15c415782ab063a) (w 0x12cc11682970c4a 0x117c27c8171005e 0x16f423a80190a4a 0x9fc01b80468077))) (q (q (w 0x2414e8087019a 0xf414b8701053e 0x12cc00f81e30772 0xec0c1820900ee) (w 0x13e40b8802f045a 0x6423a852508be 0x1a9437f40198b7a 0xde32d8888805f)) (q (w 0xee00280070111 0xf61b882ab1655 0x81c0ce85ad0075 0x2dfc3b6403b845a) (w 0x113c05440478ece 0x1b6c3d9804680ab 0x11e445876912f6 0x1e0a038c5930aa9))))))))) (q (q (q (q (q (q (q (q (w 0x11d402340a99796 0x11e312854f00da 0x1da2065c5250b91 0x1e0439486eb1622) (w 0x1c43e480770d52 0x1d943a1801f0b26 0x5c43b687671116 0x32c22f84eb09fa)) (q (w 0x11c4f785bd08ea 0x64065806d0e02 0x1c0460385bd08ea 0x1c0460340478032) (w 0x1c042d941118032 0x12cc02241338032 0x6062de8475008e 0x91a0c5c1bb0ea5))) (q (q (w 0x65e023806908ea 0x1d4c39880ff0dfd 0x4d415c83710b2e 0x176a07fc2d7020e) (w 0x6be11481a7035e 0x2bac1c1833d13cd 0x5740d781b50366 0x219c00480ff04a2)) (q (w 0x1c040c081970b6a 0x11c0348019052e 0x150c1ee83df0222 0x6a446d40ff8266) (w 0x3fe02383df01fe 0x279a099c1d10cd9 0xa5c09987f5062a 0x64023854d08ea)))) (q (q (q (w 0x1db43df86fe8267 0xcf41b687670ed2 0x6414b84fb0616 0x3ac065811100da) (w 0xfa400c84750b7a 0x11c03480090266 0x186402280f28197 0x4cc1f480cb0006)) (q (w 0x6a40da81b30b6a 0x23fc03480190e02 0x12ca065c04701fe 0x3fe02384750b7a) (w 0x4c609881650395 0x1f7431b86ad02a5 0x4ce2bd86c510aa 0x1e2c38580d50281))) (q (q (w 0xb403b81330e7a 0x19b40dc89310352 0x11d42de888d1116 0x9241ec83db07de) (w 0x11c47f85470a9e 0xf542a6872900da 0x3fc02284170672 0x1b60658111052e)) (q (w 0x1eec32282fb0ea5 0x1dc04581fd0476 0x19b40dc8931005a 0x69c10687291116) (w 0xc1419c806d145a 0x153407f8045082e 0x32c1ea83db07b2 0x11c23a8019052e))))) (q (q (q (q (w 0x1c0400c8c750222 0x3340b3814c8033 0x16f428e82b2808f 0xad2036c26102e2) (w 0x1b6130806d008a 0xc24263840b008d 0x4c40308349060a 0x8940f5848715f6)) (q (w 0x16f4472851d0c5a 0x984132817108ea 0xb6438080190a82 0x14c5a8404780da) (w 0x13e40f8852909ca 0x12ec27240cb846e 0xb2029c1ef00a6 0x22c02083db07b2))) (q (q (w 0x24182866b098e 0x11d403083490c82 0xfa016c04505b2 0xfa407980210132) (w 0x131c19d8523065a 0x2bec27289e30b0e 0x26fc029802d0126 0x121c0cc82b10196)) (q (w 0x15140b884750b7a 0xb642d9826104ca 0x11c394804500da 0x8638080190a82) (w 0xb63e98691103d 0x280c0b881c70041 0x121c139402182e2 0x7c00c81710446)))) (q (q (q (w 0x17ac35b872c8083 0x1d0a023c7eb00e2 0x1cc4627802f805e 0x11d402080450eca) (w 0x1c044f2801f0042 0xd3c3a9404182e2 0x12aa029c76f0e86 0x1d0c3a986ff05ca)) (q (w 0x1dbc1b88731113a 0x1d94017873080c3 0x186c0298764805f 0x11d4133860100a7) (w 0x8601081710082 0xa3a020c2250249 0x60c3ca88f70a0e 0x297a036c0210b7a))) (q (q (w 0x16d2045c22b0b7a 0x1c042de820509aa 0x6a4010822b0032 0x18444da40938042) (w 0x32e1b88b810c02 0x3360e688271461 0xde1b88071006d 0xdc401b80470e8d)) (q (w 0x1ee201bc4750c02 0x564058810500de 0x32c06680370072 0x24036870108ea) (w 0x8411581250116 0x6a401040378126 0x16f401b80770412 0x67201bc0210456)))))) (q (q (q (q (q (w 0x16f458b852b09aa 0x1d1c26287568073 0x100c0a140478f0a 0x1be25185c680db) (w 0x256403684c313cd 0x24e01087010ab6 0x128c17b85cf0c91 0x1b9c37a86f102e6)) (q (w 0x1b1c1068221040a 0xbaa058c3710ed2 0x1cc2065c74b0442 0x1c400880790bba) (w 0x1ba03cc59307ae 0x1df43bf87830442 0xdc406582e100f2 0x1f5c5bf406f8ea6))) (q (q (w 0x1bd437886f3131a 0xb543a980b100de 0x121c1b884eb09aa 0x16cc2da85410a9e) (w 0x1c0423a85bd0126 0xdc00c8021033e 0x1e65e6876080df 0x1be23a806f092d)) (q (w 0x1f4a058c1ad10d9 0xbd43b780930be2 0x32e11083710b26 0x1e0a066c16b1741) (w 0x3fe3be87030f7e 0x1bd437887bf0dc5 0x121c23a80ff0196 0x164c5da40cb8032)))) (q (q (q (w 0x32c3bf87910f52 0x1d2a065c8cb08ea 0x32c3a787490086 0xa7405880cd0ea6) (w 0x121c01088cb00de 0x30ba021c0370032 0x8b42de826b09aa 0x1a44262874680df)) (q (w 0xfbc1f487e500d6 0x1fac3e986450bd6 0xdc438084750f92 0xfbc2bb80a880d7) (w 0x22d43f2854f07d2 0x1c0423a806b0c02 0x2c1c01284a1039a 0x22403b87530a4e))) (q (q (w 0x16c10484d509be 0xa1a012c5bd158e 0x15141f480cf121a 0xf7c03540a98492) (w 0x2a4523854b0c02 0x1cac03b83310e62 0x13dc01d82070702 0x1e42b884d509a6)) (q (w 0x61457585270ff6 0x16f401281730356 0x1bc01c838508ea 0x121c0108043045a) (w 0x160a012c0370032 0x8b400c85bd097e 0xdb401240378042 0x8b40378039006e))))) (q (q (q (q (w 0x6424380210086 0x1f4c016874c804b 0xb6022837102f6 0xf94016403795d6) (w 0x121c01080370982 0x840d680250032 0x8411f803e805b 0x5d43f540378126)) (q (w 0x33c0aa8bc10bd6 0x23bc194853f07d2 0x13dc55789e30616 0xdc295852713c2) (w 0xdc423a85bd00f2 0x9402287290032 0x24c010806d097e 0x84016829f005a))) (q (q (w 0x6b40da852a805b 0x84016836d0b7a 0x1dbc2f8868c805b 0xe623a80378eca) (w 0x5ec3b48ba7014d 0xae43a983710e62 0xee23a852d00c2 0x1da43b685f112dd)) (q (w 0x10e3a9803f8ece 0x64243803b0126 0xb401280450e52 0x18601f86ea8077) (w 0x182035c0cd0041 0x1ac0128729008a 0x64243802d0076 0x6c42cc8274804b)))) (q (q (q (w 0xaac01c402d847a 0x8401680250042 0x9401082a9004a 0x941548020805b) (w 0xec23a802e8077 0x9400f802d1116 0x1504210402d8126 0x1c0401685b30b6a)) (q (w 0xaac3bb40198032 0x9401d844d0b16 0x1dbc0108019007a 0x6600c84750eca) (w 0x1dba010c70106f1 0x8600c80210ac6 0x11d41528597006d 0x62010c0210032))) (q (q (w 0x1d42010c0210546 0x9643f871105de 0x4f40be86591131 0x6451e817a805b) (w 0x11d4029402f8e02 0xbc3808a3d0042 0x12ba01dc01904ba 0x1db422a890701b6)) (q (w 0xc944bc87650e62 0xf2c01ec9050dae 0x186333876480a7 0xbc1b8852d00a6) (w 0x28f408384750042 0xec00c82d70e02 0x1ae030842480a7 0x186c4bc88730cb6))))))) (q (q (q (q (q (q (w 0x14c5088387054e 0xec1b882d7020e 0x843808a3d005e 0x182029c4750032) (w 0x11d43808019147a 0x1c0451e804680db 0x14c23a80190042 0x152c1c3835c808f)) (q (w 0x1d0c08d803c80df 0x1bc1b8852d0abe 0x1f24322804700da 0xbc01d83710796) (w 0x14c23a80190042 0xa5414980388043 0x64010827d0b66 0x254427440198e02))) (q (q (w 0x38c39b402189c2 0x1cb42c8873a805f 0x3dc51688748073 0x1cfa01dc4bd060a) (w 0x242c50d403d9496 0x267454c83bf0776 0x3dc2ad848d10b2 0x14e5fa880c808f)) (q (w 0x3f2036c59f008d 0x156c4778171054a 0x364090406f81ee 0x10c42dc87310dfe) (w 0x5b414a8053085e 0x1f34460407981ee 0x1d8c03c8171053e 0x1bc1f7840f080e)))) (q (q (q (w 0x1b402380f709fa 0x25ea023c0f71426 0x11e410804708ce 0x1ca404288990d11) (w 0x164c2de8ad30556 0x14ec28f84870e86 0x156c2378a1309aa 0x262a036c0f7008e)) (q (w 0x1b402983870ce2 0xdec28f8ba10a76 0x1d8c22385b91816 0x3dc02383ef0032) (w 0x2141f9813680db 0xdec15283870a3e 0x284c27e8bd300a6 0x643b1806d11de))) (q (q (w 0x11c2ad87430b26 0x23bc029406d81ee 0x1ec394406f8ab6 0xaac50984d515a6) (w 0x302c03783ef00a6 0x156c23785bd088e 0x1b421488590076 0x8201dc0f7008e)) (q (w 0x2082023c4871296 0x253421d403b8076 0x26c21f40538abe 0xe64014834707ce) (w 0x1c8a036c0190826 0x82037c7110b1a 0x2ec406407980a6 0x301c410407b817a))))) (q (q (q (q (w 0x1cc201dc0f70076 0x213c3b640859576 0x164c3c140938ece 0x1d8a04dc03b0e9e) (w 0x29e1f783f10eea 0xce04380331419 0x97a054c38b0d91 0x156c477405d80ba)) (q (w 0x1c5417187528163 0x2f662689788177 0x1cd2065c1870631 0x185c2fa40cd8d96) (w 0x9bc01880c50622 0x17dc07c80fb075a 0x5544c7860b015e 0x17dc07d403187ea))) (q (q (w 0x554018860b001e 0xc61fa80d51476 0x2bb2057c8d10039 0x15ba062c0050032) (w 0x9741d440ff8a5a 0xcba082c2d705b2 0xf9a088cb1506ca 0x4c600c8395080a)) (q (w 0xc4c59280b91371 0x2e628884870032 0xed2099c3f10fa5 0x14445674137864e) (w 0x13d44cd85c88287 0x640cd414d8a16 0x66c3e9416788ea 0x1dcc519878a82db)))) (q (q (q (w 0x60633983d082f7 0x20ea0c2c0051699 0xc3414841979666 0xa64cf80288333) (w 0x676551819317b5 0x69e19d81b70995 0x19d4337864f06b1 0x3a607481848357)) (q (w 0x11c20c2c0190b7d 0x86c1d741ad87e2 0x6c62338b86835f 0x27ca0dbc2131225) (w 0x72600f81cd15e6 0x3544bc82bb0505 0x15620e5c5bb0c6e 0x9b42da41cf804e))) (q (q (w 0x78e0b385be83a7 0x1732061c0490185 0x9dc42b41e7888e 0x7be1b3820a83d7) (w 0x24ea0f8c3c70469 0xdc44bc89830576 0x7c3a941fd85e6 0x12542c283e88407)) (q (w 0x8de2888c228427 0x1daa11ec5d102a1 0x112c31541438286 0x23043b542458892) (w 0x996545876a848f 0x299a133c4010ed5 0x8a41118171039a 0x5c20e4c1c91702)))))) (q (q (q (q (q (w 0x6bc377422395e6 0x71c15b41af8efe 0x17fc39e4229803e 0x16c4124854f04e2) (w 0x7b4083844705aa 0x41441583a9055a 0x8a40b7876305fe 0x1c940a941ed803e)) (q (w 0x15ec36285ff0fba 0x280a135c5cb07e2 0x7243b1826b0492 0x9ae00f81ed02be) (w 0x7a42da844704e1 0x1d8c135810705b2 0x7a42a7866283d3 0x13b436a879083d3))) (q (q (w 0xb5459381b91536 0x183412485e7106a 0x1f40aa890f0c16 0x7a439e86f501c6) (w 0x1ca40228763055a 0x7b40af81c9003e 0x7a460582b483d3 0x7c0b7816b0452)) (q (w 0x24620f6c98103d3 0x16cc2da89f509a2 0x7c2d44229803e 0x6e42f3871684d7) (w 0x5f40aa8c410c16 0x1dfc09d878284db 0x16fc216819b0efa 0x41c223876b0836)))) (q (q (q (w 0x222c2d984d104ae 0x309c5708277113e 0x1d8c1288b6904fa 0x9ce0f68b31003e) (w 0x10b437c819b12f1 0x134412b81070b7e 0x2b8413b889f0b66 0x222c00f827d184e)) (q (w 0x158c12e825684eb 0x97600f86f884af 0x42440b845908f5 0x129414285510c6a) (w 0x5742eb80810e2a 0x12a43b3876d04da 0x9cc3948ba70dda 0x7c3b181ed1662))) (q (q (w 0x9b2084c25d0392 0xc443d427f80fa 0x9fc3c5803180fa 0x4240488161026a) (w 0x7b459882730e52 0x1bfc12e81c90ec6 0x1cc2048c01f0e62 0x172c23f4109803e)) (q (w 0x1f7431b899884bb 0x126c18683d30cea 0x11ac2d4858f09aa 0x7c0d481b50a22) (w 0x243c29c88f4836b 0x69c04c807712f2 0x15440b9849b165e 0x13ec03a884b061a))))) (q (q (q (q (w 0x309c083805f09aa 0x57417e889f15c2 0x1dac288888b02e2 0x1be40da817104ae) (w 0x7b404881091662 0x2da40f4801f0ec6 0x2cc437c81b502e2 0x7c0f681e90ec6)) (q (w 0x16c202fc1090122 0x28e42a7807d18d2 0xc437740a98152 0x7543c140318152) (w 0xc601880a98dea 0x1b8c51b807d1091 0x172c05441a78e06 0x31840d380318062))) (q (q (w 0x1d8c0b08729026a 0x424048848b0392 0x7b4598851700be 0x5c2054c2570ed6) (w 0x2440f480a900ca 0x12b2032c01f0df2 0x95c0b8894f090e 0x13240d740a983d2)) (q (w 0x9ac0d381b90062 0x122c3b180a90ed6 0x7b459880650122 0x424394801f0df2) (w 0x17c0b081350392 0x7b402f816118c2 0x9445b482748063 0x20b401881ed003e)))) (q (q (q (w 0x15343b5403183d2 0x1961c3818080bf 0x29b2048c80d0ed5 0x3143b540a9823a) (w 0x241c3678986818b 0x2a42c687c91266 0x2fe0e180be823b 0x242a09ac5bd105d)) (q (w 0x14a0b0c9ab0aca 0xffc4614053890e 0x116c38341a78152 0x18dc29741af8056) (w 0x2e9c3b382850946 0x3dc0188ba5129e 0x1bfc06a81af034e 0x1dac3b4876d0be2))) (q (q (w 0x7c3988419003e 0x1bfc2e0876481ef 0x66c3f585eb0e2a 0x5740af873101ee) (w 0x2abc12082a5003e 0xe643b540f78152 0x69e12d876a8337 0x1daa0d7c5630ed5)) (q (w 0x151c3b541b58a92 0x756243876a8393 0x1daa0f4c7f50ed5 0x14fc3b541ed8a8a) (w 0x95e05482fa8483 0x11fa12dc52d04d1 0x2a423d42698152 0x9ce2ad876a84d7)))))))) (q (q (q (q (q (q (q (w 0x15ea13ac5610ed5 0x2a42be427f8152 0xa5e0548578851f 0x1daa14cc39f0ed5) (w 0x2a423e42a38a86 0x986130876a854f 0x1daa159c55d0ed5 0x2a4444426384c6)) (q (w 0xb4e0548884856b 0x1222171c8d10ed5 0x2a448242eb8a5a 0xbce054893a85df) (w 0x1daa17ac0a91235 0x1edc3b542f79362 0xbf605487c885f7 0x1daa17fc0a90f9d))) (q (q (w 0x2a42dd408d811a 0xc4605486da8613 0x1b7218ec0a90fd5 0xf243b543278152) (w 0xcb605489788653 0x1daa198ca170ed5 0x2a44ed43359416 0xcee3ed876a8673)) (q (w 0x1f6219fc0a914ad 0x2a343b543478152 0xd3e21d876a8693 0x1daa1acc0a90fa5) (w 0x29e43b5435b935a 0xd860548a7c86bb 0x2d1a1b2c52d12a5 0x17cc3b543678a5a)))) (q (q (q (w 0xdc63d1876a86d7 0x1daa1bbc7750ed5 0x2a436b43799706 0xe0605489c886f7) (w 0x2aaa1c1ca050ed5 0x2a446b43858a5a 0xe565e3876a8717 0x1daa1ccca110ed5)) (q (w 0x281c3b5439d950a 0xe8e5dc876a873f 0x27da1d4c9cd0ed5 0x6f43b543ad8a5a) (w 0xebe0548c00837b 0xb3a080c0a90201 0x2a435742cf8152 0x4fe054813e876b))) (q (q (w 0x28fa1dcc0a908a9 0x2a462a43bb8152 0xc060548300877f 0x27ca178c0a905e1) (w 0x2a400043c98a5a 0xf56312876a8003 0xcaa1ebc0a91341 0x242c3b5432b8a5a)) (q (w 0xf6e296879687b3 0xd4a00ac0a90029 0x14b40fc43538152 0xf76054892683f3) (w 0x5da090c0a90241 0xbb43b541778a5a 0x7600e876a85db 0x1daa08fc0a9023d))))) (q (q (q (q (w 0x2a41b443df8826 0xf96054890686d3 0x18a2015c52d0055 0x2a43d643f58152) (w 0x100e29685a88803 0x1a4a202c0a90d71 0x14f43b544078152 0x104e054863c881f)) (q (w 0x69220bc0a90d49 0x11ac3b541a58152 0x876054821c8837 0xe4202ac0a900a9) (w 0x2a436f43918152 0x63e054818e8843 0x1daa14dc29b0ed5 0x11b43b54425941e))) (q (q (w 0xade29682b68877 0x1072224ca290ed5 0x1ec3b5441d8152 0x2f605480bc80f7) (w 0x1daa22ac0a90eed 0x1b43b5445997a6 0x2be057876a80db 0x1daa023c0470ed5)) (q (w 0x4143b5445f947a 0xe62968038820b 0x1daa038c0a900e1 0x643b540b18162) (w 0x29e053876a8033 0x1daa034c0690ed5 0x1e43b5446b8922 0x6160c2876a80f3)))) (q (q (q (w 0x1daa0dbc0a9036d 0x2a40bd40b98172 0x28605480a082f7 0x1daa074c52d01d1) (w 0x4c43b5446d91ce 0x11be29685688263 0x6aa014c0290ed5 0x14b40b641ab8152)) (q (w 0x2a40e5416d8152 0x2a605481328397 0x8a2099c2370ed5 0x5843b542298a5a) (w 0x14e029876a82c3 0x55a07bc52d01ed 0xdcc5c7423790a6 0x11ee228812688e3))) (q (q (w 0x11f651b88470621 0xf7a23fc2491145 0x57408244878686 0x122608387e0820b) (w 0xed214bc54f052d 0x2dc1d1407d80fa 0x9961a4826505da 0x20521a4c54f08fd)) (q (w 0x13d41cf82731396 0x9e4059825a873f 0x5c213cc2d7028e 0x1d8223fc1910ad6) (w 0x11f2245c02511a6 0x20641c8447d824e 0x206412b44919692 0xdee238837a892b)))))) (q (q (q (q (q (w 0x1e6203ec21b00f9 0x943a044978ef6 0x21741e840258916 0xfd625183f48917) (w 0x3242b888071145 0x5160a48145078a 0xa120a4c1d506d5 0x4dc07d43c581b2)) (q (w 0x95a09bc35101f2 0x4dc2fc864d03ee 0x5443a9807f0102 0x20e43ce80d5100a) (w 0x168209bc26b04d2 0x143425a8a7316e6 0x1266329817083ef 0x126e12b820d0665))) (q (q (w 0x82214bc4a1052d 0x7448844a5845a 0x95c0d081548953 0x62a0d0c64f0fba) (w 0x344085418b804a 0x14540c384a48217 0xf0423485b6894b 0x12ae00c847688d3)) (q (w 0x12b60a8879f1691 0x12be37f88fd0ec5 0x10fa259c2211659 0x18ba181c3930606) (w 0x354383826b0a66 0x10be21788d4896b 0x16bc19589e301f9 0x137426782290ada)))) (q (q (q (w 0x255c0b385bf085e 0xcae0938343122a 0x58c11d80f702e1 0x1dc55780970132) (w 0x64c175409780ea 0x26657b80090d7a 0x3de1858393116d 0xcf44f18367012d)) (q (w 0x2a7c1d38315006a 0x114407b8aaf0ff2 0x1dc45c80990e52 0x255c48a832b0362) (w 0x22e4004812702ce 0x59c09389150656 0x111c1ff84b4806b 0x39c21f803912ce))) (q (q (w 0x241cd80b501de 0x59c093803b14d6 0x22e426e82dc8073 0x78c004860f1506) (w 0xd40b381270072 0x2e9c4cb8c128073 0x1a3c42a86370702 0x111c04b836d054e)) (q (w 0x71c26e81b10882 0x6c06782d90372 0x73c394873101d6 0x144401a803901e2) (w 0x255c0b3812708a2 0x25c3938b028133 0x13442da809786ca 0x6c0788005038e))))) (q (q (q (q (w 0xe40e7872901d6 0x255c0b38451006a 0x3be09380990252 0x25204bc129012d) (w 0x2abc03b81630dca 0xadc04b822900ea 0x114404c812901de 0x144ab81670a16)) (q (w 0x1ca4075801b01e2 0x49c01a8039039e 0x245200dc91503c6 0x6e093801b094e) (w 0x8a01ac4330b69 0x2b41e8402382d6 0x1d631b8b268073 0x2bfa04ac4b90835))) (q (q (w 0x7544a540978b7a 0xe1c12480908133 0x19bc41c83d10506 0x3be24a84fe8123) (w 0x75420d82970369 0xa0c142824902e6 0xcea07bc5e70f66 0x15fc1a741638daa)) (q (w 0xbec0a1819502c6 0xc4e283170172 0x61205cc1d50032 0x2843b441638a22) (w 0x5360a68b12830b 0xa3a0c9c1d11151 0x6bc1ec41958946 0x2ae4011416182c2)))) (q (q (q (w 0x298401d867a836b 0x8c1068afb0872 0x2f1402284ab0b7a 0x138c11a818a839f) (w 0x240e1803b0166 0x17c174827b03d2 0x10d421c82b30616 0xd3c03383430856)) (q (w 0x16f40de81d5008e 0x1f7401d8308808f 0x70c56e85fa8167 0xa640e4805f04f6) (w 0x67403380890012 0x1cc20c5c5bd03aa 0x1a2c07182210406 0x1da41f884a305ea))) (q (q (w 0x1d9c56086ed0eda 0x72646584750ec6 0x7240ea80cb0315 0x2a2065c04508ea) (w 0x7263b1876d122a 0x32e06588cb08ea 0x205c18d8a690721 0x1d4c05d83530bd6)) (q (w 0x38406e8731003e 0x1d0c23a876301c6 0x2fe41c840dd8e2a 0x5443ce8683077e) (w 0x2b04065837501ba 0x11d43b1876d0dda 0x1d4c05d83528197 0x205c0718731003e))))))) (q (w 0xfc4065826905ea 0x1d8c3a18ac10eda 0xa8439840bb88ea 0x2b0418487dd1286) (w 0x2ec01d84750ec6 0x177 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122607827943471),(10,9150666050929243381894),(12,14967038066),(13,118205755318287),(14,121510666362994),(15,1581239),(16,1071980969685581992),(17,8781686107067412504749),(18,1135012671697158205),(20,623996741539576004203577925746),(21,138555109056627),(22,76170813119880326979903527),(23,1035927976699158551),(24,139102583791803),(25,435807790716356108556700885127),(26,1139540462795317403),(27,138555109884056),(28,56826383301802037027020098710056026118),(29,16711630971),(30,1135009372893569078),(31,9150666050924544794671),(32,96218878451851),(33,9150666050927229861935),(34,14966702233),(35,41376907157611403374271908523038539890),(40,31435871780638147534438414),(41,136904701288562),(42,67076316684317),(44,7932924208295196278922),(45,1071953480082833547),(46,121510666264719),(47,124258908258418),(48,16913219677),(49,139104932995288),(50,1932160244524965910),(51,124259512213643),(52,1017931725836279922),(53,104581381537530368309739546),(54,990912329042026610),(55,1135009371148738588),(56,6107389966),(58,238050106335270),(60,9187550529677042188402),(61,1139547605325471858),(62,4501514517371563663377),(65,1697181528371671154694),(66,1540331134025130066),(69,1004398935513636999),(70,9335020892325443477618),(72,1022614946194806739811204259862),(73,13577920657409239253040),(74,1121523312151019634),(75,122608097288361),(76,1121527164602490994),(77,119859250684024),(79,1558314196654440474),(80,67077793128495),(81,1288183430961635347),(82,6957173540361199308395957176426521),(83,986362543550120025),(84,67078330179664),(86,28110587807869520008265734),(87,995413728706117746),(88,1139547609419292786),(89,19262283962),(92,1040449721490006130),(93,8228234247457905778832),(94,100063746121754),(95,76171182090813144554660013),(97,282277532887434866873424109583),(98,1035946121862733938),(102,981886985562406939),(116,6863013050369298194547),(118,9335052420824926757018),(119,508957339790213137),(122,1080983769819603056),(123,15533198908105469386774),(126,1139547609419481211),(127,9298280541962477576307),(128,50583642497083),(129,1080983220466188335),(130,7121285471904203939954),(132,1581110),(133,224851805790218),(136,1121528813870227632),(142,37783175028475312430604314),(143,4501469454986473979918),(144,67103463572327997010272278),(146,96768768483467),(147,14630740083),(151,102265051635847),(152,968391028141899890),(153,1040449172807925874),(154,8523400165387843002538),(155,124834578247777864470880281),(157,549505682576826456),(158,1135033564565299302),(159,7707625171273973753493712152436808),(160,31131869222130632009891854),(161,127006881923186),(162,2810231490018851954988114170022338225039835250),(164,9298276032862875959410),(166,139104396001498),(173,106114348982425),(176,1117019715275235442),(177,15503908978),(178,119857237680263),(179,14967038075),(180,222104838832168),(182,119854485667920),(186,1135026962529476624),(187,569519521498012310903213572211),(189,12987624847057311547472),(191,1035949972367917177),(192,1932092624492707862),(194,131949583147055),(196,117659958394894),(197,5030631862748165564657116134899826),(199,68725584355387),(201,1139543212044017803),(202,1693419987928932440),(203,7895891077219287048252),(204,1540340479806595097),(205,120410953375858),(206,74962256325246109491781767),(208,15975952320762193911830),(209,891425031574052344718489616454),(210,792368073669318855701794308106),(211,100617462112370),(213,12655029451044869046337),(214,1585335796432035869),(215,139104664068210),(216,9335052420824390131869),(218,5111761503278650716624584281792682),(219,67074571755561),(221,8187813948),(222,1139547610426032242),(226,842273746907775115),(228,1117010367815245904),(229,549472693603721241),(231,75264118777692854754156658),(233,1139540461721182346),(234,15504007282),(239,4169256924873861939225),(240,176477455179814),(243,9334602006978267643969),(244,842271545871089778),(245,1040432131384664214),(246,124808731189362),(247,3283862732437419278342),(248,74055451198996002899206298),(251,1085494515601891497),(252,76473708761177622731669619),(253,11142342363015744405542),(254,549474892626976790),(257,1499200),(261,224306345377817),(265,72544146400072422055886998),(270,175934411235393),(273,102816082657448),(275,1085498366711161005),(283,2029367048981885141006),(286,5800992002147725756342504712716294),(288,134705409843314),(289,9335056922223987499165),(290,213311497658440),(291,1139547610090487922),(293,17833685210871661313736710),(296,9150454355355659141272),(299,21475369008),(300,8523413693229625106605),(301,819754100241612915),(302,193522167382096),(303,121510666264714),(304,102816619585650),(305,100617327632498),(306,8338914727845095194738),(307,15385147570105457541179),(308,23623041104),(309,23623073880),(310,6899546184568715526158),(312,66528238862423),(313,139104933027954),(314,139104664330354),(316,66497819980831275630149747),(319,206716307144792),(326,75264524642108318028071063),(327,206716307046488),(328,1540278906014588953),(332,120410684416114),(333,122058341539954),(337,134704335839346),(339,23623073872),(345,136905641074802),(346,8187461646),(357,562985691509047338),(358,13872496542763753201751),(359,1059713548264130739502110162959),(361,35737349308430),(369,986406529451376754),(371,4612203968122623287318),(373,15436898419),(374,124255217016946),(375,8188035160),(376,6107619353),(377,67073900691478),(378,48383880544278),(379,1139534964968824946),(380,175926223011888),(382,3383418),(383,67078330417240),(384,193530690732124),(385,8486502193434623385754),(387,549505682576703553),(388,3539066),(392,3440762),(396,614090803558139192279955792038),(398,3506298),(403,3473530),(404,1139540462795399282),(406,8187494422),(407,1121528813870252208),(408,1121523315238314098),(409,16980517040),(410,9335174018015335997554),(411,1540297598853333017),(412,27716902971),(415,175926223003701),(416,102815881314472),(419,2398346971951317467150),(420,115456573587507),(421,14228717645),(423,1121530462801936498),(426,391848905400516646),(427,7464233779847732961745848897241160),(428,8188002384),(429,1121520564580032626),(430,76472749431394504344289394),(431,130857051988138),(432,589329282504743856256118611990),(433,21542158350),(435,139104865329267),(436,11806988166701509853249),(437,9298276030114096889970),(440,1044962121505898610),(443,986407080079450226),(444,1099002568590942322),(445,36876406876784197756158001),(446,8486502191233452327059),(447,1085466477988216974),(449,102816619536498),(450,1139547061005746291),(453,1693419988130127897),(455,1117024664419500176),(456,193522167414871),(458,1098993770350174322),(459,124826129301236979065348118),(460,1121511768487010418),(462,8338874179505261527154),(463,1139547611097423986),(464,121510397894811),(465,986406526230118514),(466,986391134678147211),(467,999917328266371207),(468,1139534963089514610),(470,129755929460851),(471,227053110976534),(472,4612240027708249800769),(474,4501469454986541129742),(475,37178933470587485556318233),(476,67076316831770),(477,549472143847800858),(479,1585405623943790679),(481,75263823593769874975285383),(482,1396163716931960857),(484,842273197957398643),(486,508942495175196686),(490,9003029023752843591794),(491,50033148010510),(492,134155922456690),(493,138550948356211),(494,6107389974),(495,990912328974811250),(496,74961592138866218084008086),(497,102816082657450),(498,549489738181656602),(501,1071952930192629902),(506,299615645461855733345564278798),(512,29058670640),(513,102816552403059),(514,292764215570382873),(515,175926223003677),(518,136903761952921),(519,8338932741693915963506),(520,119311374590104),(521,4501523500381562552346),(522,68723839295536),(523,50031738937369),(525,127558852329586),(526,48383880544270),(527,1085470326144606353),(528,549487538889867286),(530,102816619380850),(541,9187464955233519591538),(542,67103500542408130997485714),(548,1121520566325100658),(552,16980336845),(553,1558296054712647739),(554,136349643391068),(556,9335174016363585175666),(557,16912711773),(558,37480131907821365445066780),(559,139102986346610),(560,121510733349021),(564,1139540462661181597),(565,4612199478817049763854),(566,8191340775807120490610),(567,950359589014364275),(568,4169342507561641214001),(569,193521630511121),(573,139101979238515),(574,8043298380128197468182),(575,69823694154859408967196840),(576,139102986526891),(579,990912328974835826),(580,990912328101421083),(581,3247018815225808298006),(582,1974494),(584,544986138285711420),(585,1121528814004240556),(587,1135043459901522009),(588,8892371074009718423722),(589,175938840961089),(594,1085494515534733454),(596,1139547609553887346),(597,14967062642),(598,35738154647574),(599,157244525314074),(601,67077793128465),(603,1950161454934712345),(610,175930249584699),(621,1441214007528095791),(627,8523413698178635456691),(630,1360149213027319825),(631,193522435842136),(632,138548934615101),(633,16175030487),(639,193521630543889),(640,1139543211104600221),(644,76171182144857989350785196),(652,1292599621092835393),(653,999917878961135639),(654,1071962826737049773),(656,1080981568514555993),(664,103367696003077311214313494),(680,30239120113686),(681,139104060399773),(683,1139533315969523885),(694,1139540460647653546),(698,8855473083357954695207),(714,14757953772949051490362),(716,139104395796656),(718,1004420377198420115),(722,1121528813333381289),(725,75264635318068610969821394),(738,139104932995276),(745,1693421087977537624),(746,213856219643910),(748,216055242899462),(751,34456525915544702910005266),(752,222652312666118),(753,224851335921670),(754,8486322008206566809616),(755,3449143),(757,3514655),(758,3547451),(760,16644243545),(763,3449113),(764,3514649),(766,27202970889757340920266758),(771,106114684493969),(777,194069641224206),(778,14610379820359375077434),(783,1445758287944736782),(787,1080983769819512859),(789,213310893555784),(793,1400676665629884454),(795,3547447),(796,3383611),(799,13208332681418425950255),(801,67103352950441142543343768),(807,3547457),(808,3252579),(810,132506319544525),(811,3285347),(814,1441220604597854256),(818,342314804574240774),(820,3514715),(823,3383639),(825,3514711),(827,1468222412562161670),(828,3383643),(831,102816082632846),(832,37176867295618198812311566),(838,8389353560),(840,8389353552),(842,195164521971718),(843,3383655),(844,3449191),(845,11585073225236054728730),(849,1071959527396786318),(853,100615582834826),(858,6899883986427813683214),(862,124258371461295),(874,16175128798),(876,131954280636463),(892,117659959230487),(894,1135007167763120182),(898,16912441435),(899,66528238862424),(934,1135043455740772441),(952,139104932274290),(970,8781474434036165386382),(974,3383583),(975,2629919),(981,157236270161942),(985,3449209),(986,3088705),(988,119311441690777),(989,3383599),(992,66528238829648),(993,13872496542763753201752),(994,1035947773545725979),(1002,3481959),(1006,3547423),(1007,11142297321521979711530),(1012,1080983767806247005),(1014,1292558934397468686),(1016,157236270161934),(1024,12550594707),(1026,157233853964302),(1031,1139543212849643722),(1033,14966014038),(1035,3514721),(1040,16912957563),(1043,102814874558598),(1046,12953419929),(1050,3481903),(1052,3383607),(1057,188569935560726),(1059,3449175),(1062,1139540463063883979),(1066,3547439),(1068,139103053766856),(1069,1117010367546597430),(1083,132506319184045),(1086,1040432130981970062),(1089,13208413754460270542886),(1091,1288131758479573079),(1095,3481969),(1099,136352328237229),(1100,8486484158686758821927),(1102,14631256091),(1103,12550840474),(1105,134154512908402),(1106,1918659564040838266886),(1108,139104396001450),(1109,1071952929722843179),(1110,1071952928111419431),(1111,1589872933513396311),(1114,139104597450972),(1115,9335052420824927125704),(1116,8191340775256492564627),(1117,68725382848541),(1118,4538191809097369010198),(1125,16107307089),(1135,995407130629849244),(1140,1139532766213939354),(1142,1585334694974251033),(1144,999917328870744214),(1147,118209782145162),(1149,999919527894032538),(1150,157236001456153),(1160,139104932823154),(1162,12483256435),(1167,67078329999408),(1169,30239925420054),(1170,396364601467518990),(1182,170430141227058),(1183,9335137993064527020204),(1184,4501550553319300980824),(1185,157236001693722),(1188,157240632500238),(1189,1121527164602957993),(1191,1892574),(1192,130304208887976),(1194,1121530463808970968),(1195,16912441459),(1198,999920078253867213),(1201,9335052420824927150280),(1202,999919527893885067),(1205,193519952724033),(1206,226507516026928),(1207,4464621029226359300143),(1208,72846562344924362912235585),(1213,14631256187),(1215,136902151143596),(1218,157242646298646),(1225,999917878961684563),(1227,12550619187),(1236,1035947773545898086),(1241,842273747645841542),(1243,544986136809275417),(1256,12550643851),(1257,63475173277808086433841299),(1258,106114483224721),(1259,12550774938),(1262,71939646596776408078729384),(1264,132505379938449),(1265,136903762043084),(1266,16980345005),(1270,139104932823221),(1278,102816619602074),(1293,9335174029561080512725),(1297,11437508310083813433366),(1298,157236001693710),(1299,106113610752145),(1302,139104395927756),(1313,111611974123661),(1321,1747432393037717551),(1322,222657211752454),(1325,120409073991837),(1328,12550791322),(1338,12550750355),(1343,1117025214175502509),(1345,98416425255046),(1348,8486502191235264069766),(1351,6125438744705404038538038238920710),(1352,71939609680754869359984774),(1358,1396179110363324454),(1362,11142698173774585741350),(1366,1139544861110395091),(1367,9664061455),(1371,29058351118),(1373,1540279456911474743),(1377,824256600088977543),(1381,999919527357014163),(1385,130853629149353),(1387,995415378779332754),(1389,1139541562776576173),(1390,139103388950701),(1391,102816082665626),(1394,1117012564556595289),(1406,1071955679106138282),(1409,67103352950441142543122578),(1410,8523413698176957669511),(1414,1067475718978773158),(1417,16980517084),(1418,1121528814205984944),(1424,16980541681),(1427,170430141227046),(1428,1121524415823773900),(1430,8187813936),(1432,136353804386393),(1434,14362542169),(1436,1818799),(1438,134702725243055),(1444,21475369020),(1445,175929444278319),(1447,999919524135018579),(1456,8781713152855103619244),(1462,819740354534367366),(1466,139104395952301),(1469,842273747646120104),(1486,71939166783244619765596315),(1487,1396179110363324438),(1488,16711606444),(1491,126456051392551),(1496,67078330220569),(1506,16711516313),(1511,157233317101585),(1518,120410147537030),(1520,213858971246598),(1522,8389140539),(1526,16175055023),(1528,106114617417881),(1532,16980516957),(1540,1693419988130340967),(1546,2176950012070290743302),(1548,222654258888719),(1549,1918673077040220094479),(1558,139104597450845),(1560,157242377297934),(1561,16643727447),(1569,130304678666394),(1573,1819486138248028170),(1574,12214525975),(1581,102816485367922),(1584,1139547059864952989),(1587,1139547061072363632),(1590,12282331289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec23a88870ec5 0x3761f982688197 0x1d8a059c0b30195 0xefa065c47501ba) (w 0x32c465830117f2 0x11d405d80b30ec6 0x2ec45787628167 0x2cc37f40cb88ea)) (q (w 0x2982059c0bb0196 0x50a065c943020e 0x9e05c8027062e 0x7c00c815b0805) (w 0x2d605a80c48173 0x9aa070c64f1691 0xf120adc5210fd2 0x39c1f341e382fa))) (q (q (w 0xbfc1a482f28453 0x1562c98054846b 0x11b200cc019081d 0x144c1f5426988ea) (w 0xa5e23a88b884f7 0x94215bc41908f9 0x144c0114251803e 0x67628a819c8047)) (q (w 0x89a16ec4750605 0x112c10542278a1e 0xa1a174c96b054e 0x66c21f425584aa) (w 0xc06034826485f7 0x602181c12705f9 0xbfc179831d0a6e 0xd44056418181b2)))) (q (q (q (w 0x288c13f43158642 0xcae10584ee8637 0x205c1e88b4f04d5 0xcee322864d0cde) (w 0x28c1e9800f0479 0x17e42f5867301f6 0x3e06a893d0c6a 0x3ec051800d0bf9)) (q (w 0x278c4aa400d8092 0x44613e80fb8222 0x94c14088ad05a1 0x18e40a980770e62) (w 0x95a11ec79d1072 0x1d4a11ec23d0c8a 0x7060e0851d06d2 0xe24530810707c9))) (q (q (w 0x94e17e86cf027e 0x94c01585a50681 0x1a44346836d064a 0x73428b876f00c2) (w 0x15b424c4253844e 0x73445484f505d6 0x11d42558253044e 0x94e1e5881302ce)) (q (w 0x81c3a9820d0479 0x104c37f81b917e2 0x16f40f58731082e 0x1c5444e81670956) (w 0x33c038807700aa 0xf2c409847507ba 0x199202ac2530e86 0x27c1f2804d071a))))) (q (q (q (q (w 0xc74334876f00c2 0x129402a8170813f 0x4404f814d05d6 0x1c41ee83b900ee) (w 0x204c0b384ab044e 0x94c44e87430796 0x184077405588ea 0x83411285b50dda)) (q (w 0x21f409a84e500ba 0x11d42de81c3161a 0x17c202ec2030322 0x2e843b6830718da) (w 0x11d425582eb00ba 0x1d4c02a876902ce 0x2b7405f405d803e 0x17602e805508ea))) (q (q (w 0x1644d980710e85 0x82402d8077010e 0x1bb41e588130b7a 0x2cb410687690966) (w 0x59c00f875300aa 0x1db42f8830680b3 0x60c0b88293052a 0x7c3a9805d00b2)) (q (w 0x16602a876902ce 0x1d0c0d481c10445 0x5cc39885bd153a 0x109c026808280b7) (w 0x2524227810f09fe 0x16c255404d8e2a 0x18dc17e864508ea 0x16e02c81670612)))) (q (q (q (w 0x2e43a986450439 0x1cc406f80db009a 0xc742f5866900b2 0x1543b482fd0d06) (w 0x59c1e5881303e6 0x2e40d08752809b 0x134196810f0e2a 0xc241e588130b7a)) (q (w 0x1a8a026c05b02ce 0x13437f880500ee 0x59c18e85eb0b7a 0x13602d80590e62) (w 0x1fc420980771155 0x16c0268743113a 0xc742f580590e62 0x59c23a84ab0b7a))) (q (q (w 0x5a2026c3cb1026 0x6ec19f82e1036e 0x34439885e10002 0x105c322808100fe) (w 0x15617e807107ba 0x83410c832f0ed1 0x59c02a874280b3 0x1bfc39483cb1026)) (q (w 0x202ac04d008a 0x16e026872904ae 0xfa416c8317104d 0xf0414f89510e2a) (w 0x2c5407d83d7077a 0xdb44f0828d0222 0x86402c86ed0ed2 0xf2c409820d042e)))))) (q (q (q (q (q (w 0x187c02d40598002 0x134022872900b2 0xe1c035405980aa 0x127425882130486) (w 0x209c1448317093e 0x16f416c82d5020e 0x23dc409816708ea 0xa5414f817113a2)) (q (w 0x5c433c81c70796 0x7ba02dc295053e 0xa9c2138151069a 0x1e74227810f04d6) (w 0x193440b86450cf2 0x17402d871480bb 0xf2c40981670c8a 0x20402a80450dfe))) (q (q (w 0x134394805900fe 0x5c420f876880b7 0x15414f82951696 0x1ca402c8aaf0002) (w 0x2c5202cc05b009a 0x83427887690a06 0x95c5a48b4b02e2 0x16c02c829f052a)) (q (w 0x16602687290002 0xbbc19683b903dd 0x113c087808100fe 0xc742f587151292) (w 0x159c280876880b7 0x9142d9831f06e6 0xbbc3b7844700bb 0x7bc2ea832b05d2)))) (q (q (q (w 0xcb41dc80d10216 0x111c02e806080d7 0x14d409f876e80bb 0x1da40d1842300c6) (w 0x82c187836f069a 0xbbc1f783f907fa 0x1a8433082e900ba 0x45452a85d50bc6)) (q (w 0x15cc040807f00d6 0x19a418186cf0d06 0x1761888699063a 0x14a42958c430925) (w 0x1da44fe82e906da 0x86408381190bc6 0x54c06980d1041a 0x16c02e82b50802))) (q (q (w 0xc7418486830bd6 0x16f402c87670606 0x204c0b384750956 0x15402286ff0796) (w 0x16602687290002 0xdc2f881e71761 0x11d400080590eda 0x11437f872902ce)) (q (w 0x265c1794001809a 0x1cc406a832d020e 0x11437f80550002 0x412000c167009a) (w 0x9dc45140378252 0x7544ee404d84fa 0x176432f40558a22 0x16e230848680b3))))) (q (q (q (q (w 0xc2a02ec001129d 0xfb2030c00111e2 0x39c06240638002 0xcb428d83e480d7) (w 0x205c06e40838002 0x43b140b986da 0x3160008b34817f 0x227a069c00108ed)) (q (w 0x71206ec399086e 0x1240d240ef825a 0x4160f382ee81f7 0xc742f585f90349) (w 0x1243a982fd0c8a 0x17ac06b88fd056a 0x42e05f801f063a 0x23b413883970d05))) (q (q (w 0x211c298838a821f 0x4e438a41118f66 0x2d242578c61021e 0x444324860b021f) (w 0x314101876d122a 0x35c2c4876f0002 0x34c06280bf0216 0x1db40c087308217)) (q (w 0x182c0878752822b 0x245401881110c92 0x4542c4876f0eda 0x31408587630df2) (w 0x1932085c0d30002 0x13d424d89710172 0x92400740b98b7a 0x44608584aa821f)))) (q (q (q (w 0xe2c2a783870729 0x12dc33a86c5066e 0x4e4061411584c2 0x1f7447e81550582) (w 0x65c38386c50756 0xe1c1ec854f04fe 0x1dba061c0d7076e 0xbbc17f81bb0b46)) (q (w 0x410180c3020a 0x119c45a40c3818a 0x27843e080b30a9e 0x13d4194897106da) (w 0x117c0b841198b7a 0x119c4f287290f2a 0x221c1c7803f00ee 0x35c3b4851902aa))) (q (q (w 0x46420c80c30b7a 0x42c088876d017e 0x30e00f8753018a 0xec44db859b04e1) (w 0xbfc2d181ba8233 0x1d4c08cc11905de 0x7c06280c30ede 0x42c08a80bf0eda)) (q (w 0x210a061c0bf0eda 0xc344a18291058e 0x75407b83610c16 0xa0a08ac0d90b7a) (w 0x1b1435f8637075e 0x16f40ea83608253 0x360d6800c826b 0xc3412488430521))))))) (q (q (q (q (q (q (w 0x75409a801906d6 0x19411a40d981b2 0x1e7c0654065863a 0x30c3984139843a) (w 0x4d40528198827f 0x128c3b340a5822a 0xa3c2a78b210ed2 0x2943a181290ba6)) (q (w 0x194410859700ca 0x1be43b180c50eda 0x4fc061810b0002 0x1db40528064822b) (w 0x22ec08740658b2e 0x64032876f0292 0x6615c841903aa 0x1464065803f0e51))) (q (q (w 0x4643b780b90ed2 0x42c06280190eda 0x408886f90ec6 0x6609f81150186) (w 0x1d8c08580c500c9 0x4fc06180010df2 0x19406c876c80cb 0x43b1810b018a)) (q (w 0x1d4a032c13f022a 0x179c1e240a58062 0x32c102860b02e6 0x2e62de81cd0462) (w 0x17ac40b800d1449 0x78c2a886350bf2 0x652006c767174e 0x2e430587690f66)))) (q (q (q (w 0x1d9c00687290196 0x1db4052876f0ea6 0x1d8c062801900ca 0x408886f90832) (w 0x4fc08a82b90186 0xd9c0e683e2801b 0x211c18d83d08033 0x1bfa032c7b30bce)) (q (w 0xd4401c400d801a 0x19cc19080130092 0x108419682b505de 0xe6093816d063a) (w 0x4c177831506b1 0xf4419682b50092 0x4e210831d0ce6 0x35c00680498076))) (q (q (w 0x275a052c0c5017e 0x2e8405cc9e5085a 0x2fc06b8039001a 0x4a01cc0a5018a) (w 0xe4061c76f0b12 0xe605f80d7018a 0x17e42f5864501f5 0xc7417e832d056a)) (q (w 0x4a065c1270eae 0x10b444f40d981ae 0x249207dc00d13da 0x4da085c1890a72) (w 0x2d2c322864d102e 0x42c03b867f0e52 0x10442e2876902e2 0x43a9873101fa))))) (q (q (q (q (w 0x3405c80d7018a 0x32c05280d901f6 0x2fc06b82b70072 0x2fc06b80c3018a) (w 0x2d2c3944039818a 0x3414a81708187 0x366273830a8197 0x32e006829f0195)) (q (w 0xe406583830149 0x32e01c84aa814b 0x32024c0d70091 0x3ee0b880dd81ba) (w 0x244322821d0185 0x1d4c39885c50ed2 0x37400084590822 0x29406580c50092))) (q (q (w 0xe400680bf01ae 0x2662de80988123 0x177c2fc826f01f1 0x154410786350156) (w 0x2e9c0078405164e 0x1cc445d80970e52 0x67c20c80910ede 0xae407d80990ea6)) (q (w 0x34052804901ae 0x31401c80bf0196 0x3740b582b0801f 0x2940658049001e) (w 0xe400680c5017e 0x17c06c8046801f 0x841a184350892 0xe62de809903aa)))) (q (q (q (w 0x11e2c480b90edd 0xec2c480310edd 0x1d8c00680c50026 0x12600f80010df2) (w 0x3a02fc00f0956 0x248a048c00d0556 0x71c08382d50492 0x24407d89d70e62)) (q (w 0x124009800d0076 0x400f87630df2 0x1bfc02f800f018a 0x6442de81a0801b) (w 0x12661980be801f 0x6600680190089 0x7ac23f820d1659 0x80c00780cf053a))) (q (q (w 0x3e184800d008a 0x1240078c4d0025 0x6448a4049817e 0x6602485890ede) (w 0x18dc3988b9f0e85 0x2b7c0b840498612 0xcb40838049113e 0x1d8c626800d055e)) (q (w 0x6400780450002 0xabc111400f801a 0x3c093803b008e 0x3e00680450032) (w 0x6617a84890915 0xb9c324849b0edd 0x8b40fb404780ca 0x1af421c8a608093)))))) (q (q (q (q (q (w 0xdfa02fc2eb0e86 0x2240068293053a 0x196033800d01d2 0x53c3b683f10025) (w 0xc742f580bd1862 0x17c15c859100ca 0xbac0008477017e 0x4e0068045001e)) (q (w 0x11dc006805f0089 0x722032c00100bf 0x4c46580650572 0x2982009c001001e) (w 0x8cc2de81cd173a 0x226636800c80cb 0x1cc41f880e3008d 0x1d0c05f87530eda))) (q (q (w 0x4c53f80650112 0x114007800108ee 0x3c02f4013801a 0x16cc01540478002) (w 0xe4416684470a9e 0x1afc3b487670eda 0x11c3b183390d06 0x4e000800f0026)) (q (w 0x4c43b8bc50019 0x3c175800d008a 0x17e150800c808f 0x1960068bc50025) (w 0x1940e18add0369 0x11400985bd00be 0x3c02382eb001a 0x4e4ea8170801f)))) (q (q (q (w 0x11e05d822f0c0d 0x32032c00f001a 0x14741f1408997e2 0x34c0448065039a) (w 0x34022800f0b7a 0x1961f8813a801f 0x97419080170159 0x205c1e98abb050a)) (q (w 0x6ac22b81171072 0x124425686450c9a 0x2c8200bc2e5098a 0x16f428e4089835e) (w 0x6741198b048123 0x58403382990012 0x34022800f03aa 0x34c05d809781a6))) (q (q (w 0x2660078053001a 0x7540b88259112d 0x34022800f0002 0x61c0458132814b) (w 0x34022800f0002 0x34c00680bb014a 0x3c04c80390132 0x266069800d008a)) (q (w 0x62c0a5865500e5 0x25c03384370852 0x11400781d502c2 0x34064816f01a6) (w 0x14e00780530132 0x10e421581f10ae1 0x9641ea8add09c6 0x16f40ea80210386))))) (q (q (q (q (w 0x34022800f0002 0x14c04c80d302e2 0x11400780530072 0xc62010c0d3001a) (w 0x3c00081d50092 0x840068045030e 0x3c0108187012a 0x228a010c00d008a)) (q (w 0x3c0d381af155a 0x2134272403981a6 0xe40b881c309fa 0x34c00680450b7a) (w 0x126054876c8073 0x1d4c4658c330031 0x3414e80388033 0x14e149800c8073))) (q (q (w 0x3045a4810706c5 0x3944518571078e 0x21c004829904c6 0x5c413d804100ee) (w 0x2ec3a9802500a6 0xe4069800d008a 0x20840244025801e 0x14c0b88a7f1196)) (q (w 0x43b1800d008a 0x274a01cc0390042 0xa6413180e50246 0x89402080330012) (w 0xe40ac805302e2 0x34c0068045004a 0x96006829d001e 0x34022822d0665)))) (q (q (q (w 0x119c22f89e502e2 0xce069800f0166 0x2f7452180c70295 0x3462680190872) (w 0x2cc01280010ec6 0x134c2da403981a6 0x640028435073a 0x43b18c4d0072)) (q (w 0x2cc23389e5004a 0x660698033001e 0x3402285570045 0x223c049402381a6) (w 0x5c4214804c8067 0x8400780250046 0x3c22f403981a6 0x9401c802302e2))) (q (q (w 0xe443b640238042 0x1d8c62689848073 0x10634787dd0002 0x135c26a82ed0885) (w 0x16d4569800f0532 0x16f40208039088e 0x49400480010ec6 0x11400c808b0456)) (q (w 0x9401180d3001a 0x31c0ac81468073 0x8ac09280090246 0x3402280190116) (w 0x34c01c802308ce 0x1db41f880168033 0x1dbc00087630e86 0x1d8c62687310ea6)))))))) (q (q (q (q (q (q (q (w 0x5e00c80250002 0x73c006401980be 0x3c00c8021002e 0x242ce8424802f) (w 0x413083a51586 0x34c0068045001e 0xb6421b88a28033 0x34c0078c5b167a)) (q (w 0x3e0068045039a 0x1143a981390e61 0x640008763001a 0x11c0224001802e) (w 0x5e00080d3001a 0x40068bf10089 0x73457e4017802e 0x404885bd001e))) (q (q (w 0x600b800d008a 0x1d92006c6950909 0x436a400f8e0a 0x660008b38802f) (w 0x25b2010c0010919 0x44a740238442 0xe60008bec804b 0x16fa020c0190e51)) (q (w 0x3dc32440458002 0xbf43228406808f 0x1361d187628093 0x532029cbe114a5) (w 0x2ce40fc405f85d6 0x19e000802505d6 0xfec1bd847106ad 0x2d2418382df07ee)))) (q (q (q (w 0x165c3b48767123e 0x1aa432280670eda 0x943a185910672 0x1914262876e80cf) (w 0x1d0c1ed807385fa 0xa02033c75300ce 0xaec06f8c1502f2 0x2d240fe81dd05be)) (q (w 0x179c17e8645123e 0xe9c1a540778622 0x1d8c355862b0262 0xfc41fb83fb15ca) (w 0x2f84010877f0276 0x3340bf80030016 0x46c3c1877d00ee 0x19c01287430002))) (q (q (w 0x5fc05381048017 0xbf4322849a80ef 0x1c52045c76f010f 0x246000819b01da) (w 0xc8422e83b305fd 0xd4421f8387079e 0xfc40548391088e 0x43420c80910ec6)) (q (w 0xc7433982fd0d06 0x2c08387430eda 0x512048c00100ce 0x54004815900ae) (w 0x66c1d182e301ce 0x125c3a680a70dee 0x1e4c3c6813b0046 0x22c04887230002))))) (q (q (q (q (w 0x1d0c086876d05fa 0x41c03380250016 0x4078817e8017 0x16bc1208b608047) (w 0x142c23380ed16ea 0x428b872118ce 0x8e01183a280af 0xbe41a3814f0675)) (q (w 0xd72045c001020e 0x83400088e90b32 0x29c01187630116 0xb24160810702fe) (w 0x15c00080390e52 0x208408681070072 0x2d243da828e8047 0x29c3b487670946))) (q (q (w 0xb043b6800102fe 0x2c03380250046 0x132011c743113a 0x22f4026c0cf01c6) (w 0xf2045c70f00af 0x38433a403d80ae 0x1d8c3b683f1010a 0x119c07682fb070e)) (q (w 0xb04011808b007a 0x22743a1810d058e 0x403381070016 0x8e0c280408017) (w 0x248a01ec97b0042 0x1db202bc4ad057a 0x943b7800100ee 0x4ea03bc03d00ce)))) (q (q (q (w 0x126c134874b07de 0x1d2439680e30ec6 0x33c03380250e9e 0xf7c1a18060810b) (w 0x1c2c233808d0336 0x38c06a87210ec6 0x22e067873d0092 0xd0c269846900c1)) (q (w 0x2d442c88b7087a 0x9941d1826911e2 0x1ce2046c0010336 0x1d8c4a1802f00ca) (w 0x2140458087011a 0xbf43228067007a 0xcb418e85eb019e 0xbe005802500ee))) (q (q (w 0x9a4478805b0f71 0x1c8c3b1870d0336 0x1cfc02480e301aa 0xcb4067802f0ea2) (w 0xf4005806700ee 0x2164589402f8002 0xafc17c405b8b32 0x83402d40658d02)) (q (w 0x54c3ce864500ca 0x5c2032c0390e52 0x16c11f82390112 0xe43948065155e) (w 0x2c01e802f0e86 0x29c4b7405b80ce 0x1d9c00c8729002a 0x16c000876d0ed2)))))) (q (q (q (q (q (w 0x208401e8067004a 0x258c3dc4015805e 0x35413488f10dfe 0x1cc43a18057019e) (w 0x15a02dc0010336 0x1d8c3988743189a 0x54017800b00b6 0x101a02dc067007a)) (q (w 0x9ac037868f0c9e 0xd0c1ef844708ca 0x1c3413483ef0f72 0x33c07180d50ec6) (w 0x16c3a8873f00ae 0x2c01e802f002a 0xfbc041400b80ce 0x1d0a00ac44d0d1a))) (q (q (w 0x22005c00b17ca 0x2c3a9402f86ee 0xf610f82568017 0x47202bc2670c8d) (w 0x46c3b782e5089a 0x40202dc05f0e86 0x12a43b18743185a 0x114a02fc76f04e6)) (q (w 0x19a406783ef1326 0x1a1416787ab09de 0x11ac13387290c12 0x1134172811b1672) (w 0x17c0c787630002 0x9401d805b0e86 0x306a02dc7650016 0xcfc06881b705c2)))) (q (q (q (w 0xa8439486ff09b6 0xf7403886450032 0xec3a187690606 0x17e3b2805b0016) (w 0x1dbc17280570cb9 0x1ca43b482191222 0x1bfa02bc01d0032 0x24443b74065881a)) (q (w 0x1d8c0c78101088e 0x16c005874300ae 0x27a02bc76500be 0x1c408d80110772) (w 0x5343a1876507ba 0x229202dc03b05d6 0x36c16f82e10096 0x1cc401e869b0826))) (q (q (w 0x1c408d80110ed2 0x17b417e864507ba 0x2c02d803b0612 0x15c01287430eca) (w 0x12a400a876e8097 0xf7202fc11b00b7 0xec02f8763189a 0x2c02587650e86)) (q (w 0x3fc185404b80ae 0xbac32a82dd13c6 0x24fc0f2833280af 0x41c02b805f9152) (w 0xc742f582eb02a6 0x15e005803b0072 0xb2c1dd824f00a5 0x1dbc172841503ea))))) (q (q (q (q (w 0x15c040805f00a7 0x1d0c17580390e52 0x1bfa02bc00b0076 0xec15a80d70542) (w 0xbac02f40678016 0x1ca4033808100a6 0xec02b87630072 0xe63a1800b0096)) (q (w 0x14e00c80a10e51 0x2c01d80390045 0xcd42d54023804a 0xe6000819b04e6) (w 0x38202bc39f0015 0x1d0c02b876f05ca 0xec02580230612 0xec02940238016))) (q (q (w 0x8e01187690016 0xabc0dd81cb0dfd 0x119c4f289ed02e2 0x1cc43a180490e2a) (w 0x2c01d80230096 0xec03987428047 0x2572005c00b0046 0xb143f640238002)) (q (w 0x92a024c23702ae 0xa1a025c2150422 0x2e9c54e4053974e 0xc442f38729003e) (w 0x1f7a02bc0250032 0x17e161804b8096 0x20402987670ed2 0x41c08b804d056a)))) (q (q (q (w 0xc2442a83110bce 0x8c3dc86fe80a7 0x66c1f782ef088e 0x33c06a876304d2) (w 0x17ac029832d1286 0xb0c1404053863a 0xc442f3814f023e 0x7c01288990f8a)) (q (w 0x20402f40678236 0x226403382b5050e 0x46c08b87c50c4e 0x215418885e7003e) (w 0x1d9202fc0250612 0x128c3b6405b80b6 0x2e9c02d8067891e 0xc4434c87670ed2))) (q (q (w 0x37c03f8763001a 0xcb40a9894301b6 0x7c02b805300be 0x6418e85eb0e52) (w 0x142029c109004a 0x3d404d88990946 0x53c026800d1352 0x1d9a028c10701be)) (q (w 0x128c31940578282 0x2e9c3b6800d050e 0x15c04087690ece 0xb2402882c70076) (w 0x16442c981170226 0x1ee42a9870c801b 0x11841ef802309a6 0x4bc544403b8336))))))) (q (q (q (q (q (q (w 0x66c13488f10076 0x9400f804d04ca 0x38c3b180cf01aa 0x164c2c887650002) (w 0x1d9a01dc0530b1a 0x1fc3b482c50096 0x2e9c02482870102 0x183441a860b0bce)) (q (w 0x3401d872902a2 0x9400c8729003e 0x123400f873100a6 0x164187400d8002) (w 0x6607180df01b6 0xa12006c00d0e85 0x1784625403b82fa 0x47c1da804f03ae))) (q (q (w 0x12606d80df029e 0x8a201dc6370075 0x1112025c0010736 0x447d404d8002) (w 0x14600088e8809f 0x2c0a029c001116d 0x454440578002 0x17e000896480b3)) (q (w 0xf82037c0011595 0x409040718002 0x1de000817680e7 0xdf2041c0010c85) (w 0x414d40858002 0x22600083c2810f 0x6c2014c0010051 0x7cc04740018002)))) (q (q (q (w 0x2360f98a908117 0x152042c1f30109 0x33c031405583e6 0x1a5c142863f061a) (w 0x72047c17d1072 0x1d4a01cc9110072 0x2e006800b001a 0x2442006c40b0095)) (q (w 0x216c37e404b95ae 0x25615c800a8123 0x2a04bca5b0015 0x71c005409998b6) (w 0x27e0e8800a8137 0x2a052c1e90015 0x4ac00540a7825a 0x2ae16c800a8153))) (q (q (w 0x2a056c2db0015 0x2540df40b385ae 0x2e604a8614816b 0x2a05dc0950b29) (w 0xd6c00540bd94ea 0x30644f800a817f 0x2a061cb7b0015 0x2004005405f80be)) (q (w 0x1be037800a818b 0x2a063c3990015 0xb5400540c98752 0x33604a85fc8197) (w 0x2a068c8df0015 0xf2400540d3904e 0x21e043800a81af 0x2a06ccadb0015))))) (q (q (q (q (w 0x1a400540dd8d6a 0xc6018800a80d3 0x2a06fc3830015 0x9e400540e184da) (w 0x39e14b800a81cb 0x2a000c0010015 0x3bc00540e98326 0x2e01b800a81db)) (q (w 0x120201bc0950091 0x22000c00108ce 0xa60cd83010052 0xa2c19681070159) (w 0x162c3cc4049819e 0x404b40958f06 0x25e13b825a8003 0x17ac0a980110659))) (q (q (w 0x7845a44011863a 0x15d427685e481df 0xc9c41a8aaf0402 0x2dc002805881e3) (w 0x2cc018825b08de 0x3d622d8454816f 0xbf2078c95701e1 0x11e43b786830b12)) (q (w 0x27402c836d1662 0x3940d9846f088e 0x57415480b3018a 0x8ec00280070116) (w 0x6e4078809b02e2 0x22e09380f4800f 0x1ca04ec25b0165 0x39c3b18b310df2)))) (q (q (q (w 0xaa404e80070116 0x10404d84dd02e2 0x25fa003c045016e 0x1e06b80070136) (w 0x1cfc3c6807d0ded 0x1f60c2875280e7 0x135c1c2408b8082 0x1be059825b00de)) (q (w 0x49c04ec0a10ea5 0x2ce020800700de 0x10405981850eb5 0x1be0378127000e) (w 0x22a059cba703f5 0x1be037800712ae 0xf32045c0070ea5 0x1bc06b40b7974e))) (q (q (w 0x104050808a80df 0x77c03280fc818b 0x2e9c020812700a2 0x314045806f000e) (w 0x1463b487310082 0xa02032c9570139 0x1943b4406f849a 0x84003804100a2)) (q (w 0x36c12a40078182 0x220c191801880a3 0x1da4015876d1282 0x1f543b3817d054a) (w 0x54c03f832d064e 0x41c010831d0bd6 0x255c3988041000e 0x4e15580128033)))))) (q (q (q (q (q (w 0x1db43e186771105 0x178c33080130056 0x1da437686ff02be 0x35406d876702fa) (w 0x1afc00880191286 0xcb419387d505fa 0x17ac0a9807f179e 0x1c0838021063a)) (q (w 0x4e4ab87310082 0x663ac80a10f0d 0x136c10c803d151d 0x5f43a9876900de) (w 0xcb400880db0032 0x19140098007020e 0x179c193883505fa 0x1cc402080210622))) (q (q (w 0x74c407401192ae 0xbac28584f501d2 0x660af8a268027 0x2a9426d81d90169) (w 0x306430e80190ea6 0x2e9c3b486ed0dfe 0x36c5e7815300fe 0x17ac322883501aa)) (q (w 0xc7417e8327065a 0x1c08380410026 0x25c06540138022 0x20d45d382010372) (w 0xc400d81530c1a 0x49c05481070082 0x13d401a880e8033 0x144547402b8a16)))) (q (q (q (w 0x136c10c803d00de 0x2043b48753174e 0x5f436c81fe806b 0x64020803d8ece) (w 0x4400981270056 0x250c306883505d6 0x191401a8007020e 0x18343ce85e7106a)) (q (w 0x41c02089430c16 0x4c093802b0032 0xd617580070022 0x54c30688350079) (w 0xac01a87630036 0x10400981270032 0x44003810705d6 0x2d2003c0250e62))) (q (q (w 0x135405640118c3a 0x6604f80aa8027 0x224004829f01d9 0x11ec015c9e31436) (w 0xd60208085024e 0x10404284510055 0x13f412f83ac8057 0xf65d0809b13ca)) (q (w 0xc04f804900ed 0x104042802b007a 0x1940038025006a 0x1da40208007003e) (w 0x30c14e803e8007 0x6c1b3820301ba 0x9400380030082 0x1c020801f013a))))) (q (q (q (q (w 0x7c03240038ed2 0x1c00187690082 0x279406883ac8007 0x1a00dc09b09fa) (w 0x49c000801b1742 0x6e00f807c8003 0x6c2c480010edd 0x25ba000c0070082)) (q (w 0x1d9c3b6876307e2 0x1da400f87530082 0x40018025000e 0x137c05640018042) (w 0x1e5d382848007 0x16c200dc1ed0159 0x9cc12380a50026 0x56a009c0190002))) (q (q (w 0x29c32286831696 0x34c0a880090f3a 0x104009810700f6 0x6f401c86f90ea6) (w 0x6c02640138002 0x9cc2d884d309aa 0x40c05840198002 0x9cc2d982b1088e)) (q (w 0x6e00080c70082 0x12c00c84311221 0xe400980050036 0x1600081bd048e) (w 0x4e00080df1741 0x31c26a83a10159 0x244415885b10132 0x6612382730162)))) (q (q (q (w 0x6400284111459 0x400981bd0072 0x2a0c0018068800b 0xb8c1d1805f01e6) (w 0x232001c0010336 0x10428881d50626 0xcc32540198002 0x643a982191696)) (q (w 0x9d427584fb0616 0x1da402085b30b6a 0x14000801d0002 0x1a001c0030037) (w 0x41d18731019e 0x24a015c8390082 0x223c10c85b509d6 0x1043a98b4b0c96))) (q (q (w 0x19140158033803a 0xc01387531696 0x43b480050082 0x1640cd801a8007) (w 0xc000816316da 0x121404787668007 0x66c39880b90ca2 0xcc00080410832)) (q (w 0x1d4c0c28b4b0c8a 0x43b48003004e 0xe02080050b2e 0xf4c33a80750e61) (w 0x4cc0468173061a 0x4020851103aa 0xa3c3b6401b8ec6 0xc341e9866f0d7e))))))))) (q (q (q (q (q (q (w 0x63420d81430942 0x6c06480d902e2 0x2cc4021851103aa 0x10400187630df2) (w 0xe01080050002 0x21a002cba703bd 0xe001801b8002 0x12bc05188bb0199)) (q (w 0x1bfc59a876f05e2 0x1fc040879d0bee 0x2d2c16986450c92 0x1da437c87630432) (w 0x58c00180410ea6 0x2d2a001c0170002 0x1da4398876d008e 0x5e00080410ea6))) (q (q (w 0x1d4c37f80050e61 0x843b480410006 0x12e41b840038036 0x26c2848171060a) (w 0x160ea80bf0a22 0x52015c03b0611 0xec3b34015806e 0xde2019c3090082)) (q (w 0xc402285b1099a 0x1afc604876c806b 0x1d9c01a854f011e 0x66c05d8657090a) (w 0x1da42cb80410832 0x144401880390042 0xf60018001008a 0x57455788cb0839)))) (q (q (q (w 0x1841f78b6d02ca 0x2f408382a300ae 0x9d412880ab0196 0x16cc22f84fb09a2) (w 0x10401e801d0b6a 0x144401880390042 0xc00f8001008a 0xf6001801f0e62)) (q (w 0x9d403880cf0075 0x66c39880350ece 0xe401e83090082 0x11400f85110062) (w 0x1db201ac0030002 0x20c1f787670f86 0x13442a780cb0546 0xd400e85b50b66))) (q (q (w 0xe401e82fd0d7e 0x7c01085110ed2 0xc00080450062 0x2bc26c8068806b) (w 0xddc036805716da 0x66c001801f04d2 0x1a3c13540398002 0x1bfc02080d50076)) (q (w 0xfbc4f18023088e 0x940cd87670072 0x3a01cc001008a 0x940198039006a) (w 0x3c019403981aa 0x1cc401c86fe807b 0x19a01cc003003e 0x5f406a803b0d3e))))) (q (q (q (q (w 0xa424186ff0082 0x7c0cd805f0ece 0x843b48025006a 0xe601c80010006) (w 0xe437f80d50079 0x7c3988025006a 0x2c22d40398006 0x1a3c23988ed0dda)) (q (w 0x1da43b38b350076 0xcc3b180010082 0xcc00786ff0006 0x1be401a80210e62) (w 0x94001801f0072 0x2e01580408007 0xae00180010ee1 0x66c006805f0011))) (q (q (w 0x3600080030876 0x86401acba706a9 0x1d8c02087690ea6 0x1cc4012800d0073) (w 0xba006c0130042 0x4e000819b00be 0x18fc34e881704d5 0x120c0758063061a)) (q (w 0x14c22380290012 0x1ee420483430046 0x17c3b3801307de 0xc000819b00d6) (w 0xe40128041001a 0x1dba017c731004a 0x1b1413f83330b36 0x3bc01d83f1041a)))) (q (q (q (w 0x2e9c3b3876d006a 0x38c01980410ea6 0x3401784f30ec6 0x40438731004a) (w 0x1ee42318022801b 0x40cd806b0026 0xd1403c40238006 0x1a4157830b0012)) (q (w 0x7540018331004e 0x152017c5110002 0x144a5835f1652 0xacc01785110082) (w 0x40de81d5069e 0xdc02d4005801a 0x10400787670066 0x1cc2007c7310002))) (q (q (w 0x14006800f0072 0x27c1af40058056 0xbdc00c80090616 0x40ea802700d2) (w 0x38c00b400f8a22 0x1cc400780178ec6 0x17400b400f800a 0x24439a4017800a)) (q (w 0x14007805d002e 0x20e4003400d801a 0x1e0208b4b0c8a 0x2dc03f8c190021) (w 0x223c059809303b6 0x2d2c322864b0f76 0x1c06d80410432 0x1cc43a9800d000a)))))) (q (q (q (q (w 0x1e6400a800a800b 0x1043c58783012a 0x6c0028768800f 0x279441640058042) (w 0xc40008023003a 0x2e0128003000a 0x36001882d0009 0x14001815f13a9)) (q (w 0xab4001400d801a 0x1a7c31f400f800a 0x18c083830d156e 0x1ee424180eb009e) (w 0x1d9c00980290012 0x1cc40cd806b00be 0x2abc00580030002 0x940078041001a))) (q (q (w 0x1d9a000c005003e 0x3455780e301c2 0x1d8c39880250082 0x6002801f0002) (w 0x4f4016821b07e9 0x1400f804102ea 0x1cc34887648007 0x2abc3b480070006)) (q (w 0x3400787311196 0x2c0008041004a 0x5ea000c005003e 0x1d8c071861301c2) (w 0x10455787310002 0x94006800f1196 0x108005003e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h79 h92 h94 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1155 u31 31) u55 55),Z2247,Z3452⟩,⟨(R u15 Z317 15),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 (R Z2461 u16 16) 48),Z3756⟩,⟨(R u92 Z608 92),(R u34 Z1723 34),Z2793,Z3929⟩,⟨(R Z941 u17 17),(R (R Z2059 u103 103) u112 112),(R u92 Z3112 92),Z4130⟩⟩,⟨⟨(R u65 Z125 65),Z1202,Z2295,Z3538⟩,⟨(R u1 Z408 1),(R u92 Z1430 92),Z2647,Z3799⟩,⟨Z650,(R u34 Z1800 34),(R Z2884 u55 55),Z3959⟩,⟨(R u18 Z971 18),(R Z2112 u97 97),Z3187,(R u18 Z971 18)⟩⟩,⟨⟨(R Z193 u66 66),Z1228,(R Z2326 u125 125),Z3602⟩,⟨Z455,Z1457,Z2692,Z3860⟩,⟨Z701,(R (R (R Z1875 u33 33) u39 39) u53 53),Z2947,Z4050⟩,⟨Z1051,(R u98 Z2157 98),(R u63 Z3265 63),Z1051⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2362,Z3651⟩,⟨(R u15 Z530 15),Z1502,(R (R u117 Z2747 117) u125 125),Z3886⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1938 98),Z2997,Z4078⟩,⟨(R u18 Z1094 18),Z2211,Z3325,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1180 u95 95),Z2258,Z3462⟩,⟨(R (R Z348 u79 79) u103 103),(R u92 Z1369 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3761⟩,⟨(R u15 Z619 15),(R u98 Z1739 98),(R Z2805 u114 114),Z3937⟩,⟨Z951,Z2070,(R u63 Z3125 63),Z4155⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2303,Z3543⟩,⟨(R u1 Z421 1),(R u92 Z1437 92),Z2664,Z3826⟩,⟨Z654,(R u98 Z1826 98),(R Z2909 u128 128),(R (R Z4022 u39 39) u103 103)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u34 Z2119 34),Z3200,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u1 Z205 1),Z1235,(R u48 Z2330 48),Z3616⟩,⟨Z497,Z1467,(R Z2697 u114 114),Z3868⟩,⟨(R Z721 u94 94),(R (R Z1900 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨(R u117 Z1059 117),Z2166,(R u63 Z3269 63),(R u117 Z1059 117)⟩⟩,⟨⟨Z276,(R Z1285 u81 81),Z2374,Z3697⟩,⟨Z546,Z1510,(R (R u117 Z2752 117) u125 125),Z3902⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1949 98),Z3004,(R (R Z4110 u39 39) u103 103)⟩,⟨(R u82 Z1109 82),(R Z2220 u123 123),Z3335,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1186,(R Z2271 u112 112),Z3467⟩,⟨Z353,(R u92 Z1421 92),(R (R Z2619 u55 55) u59 59),Z3769⟩,⟨Z628,(R (R Z1769 u33 33) u39 39),(R u127 (R u117 Z2843 117) 127),Z3945⟩,⟨Z961,(R Z2089 u33 33),(R u63 Z3137 63),Z4163⟩⟩,⟨⟨Z159,Z1217,Z2309,Z3575⟩,⟨(R u65 Z437 65),(R u92 Z1441 92),Z2678,Z3831⟩,⟨(R Z666 u79 79),(R u98 Z1836 98),Z2918,(R (R Z4038 u39 39) u103 103)⟩,⟨(R u82 Z1009 82),(R u34 Z2132 34),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1247,Z2339,Z3620⟩,⟨(R u15 Z513 15),(R Z1473 u31 31),(R u117 Z2730 117),Z3874⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1916 34),Z2966,Z4064⟩,⟨(R u117 Z1069 117),(R (R Z2193 u47 47) u59 59),(R u63 Z3273 63),(R u117 Z1069 117)⟩⟩,⟨⟨Z293,(R u18 Z1297 18),(R Z2378 u112 112),Z3719⟩,⟨Z558,Z1525,(R (R Z2776 u50 50) u53 53),Z3912⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2026 48),(R Z3017 u114 114),Z4114⟩,⟨(R Z1126 u94 94),(R u48 Z2229 48),Z3375,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1191,Z2276,Z3496⟩,⟨Z402,(R u92 Z1426 92),(R Z2642 u123 123),Z3787⟩,⟨(R u15 Z633 15),(R (R Z1794 u97 97) u103 103),Z2878,Z3951⟩,⟨(R Z965 u81 81),Z2102,Z3183,Z4167⟩⟩,⟨⟨Z184,Z1224,Z2317,Z3589⟩,⟨(R u65 Z447 65),Z1447,Z2682,Z3848⟩,⟨Z681,(R u98 Z1840 98),Z2931,Z4046⟩,⟨Z1023,(R u98 Z2145 98),(R u63 Z3232 63),Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1262,(R u48 Z2344 48),Z3639⟩,⟨Z522,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u117 Z2738 117),Z3882⟩,⟨Z814,(R u34 Z1924 34),(R Z2990 u50 50),Z4073⟩,⟨(R u18 Z1081 18),Z2201,Z3319,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1322 82),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3733⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1630 u16 16) u31 31),(R u117 Z2783 117),Z3923⟩,⟨Z926,(R Z2034 u39 39),(R (R Z3093 u28 28) u59 59),Z4122⟩,⟨Z1141,(R u48 Z2236 48),Z3437,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),Z2252,Z3456⟩,⟨(R Z323 u39 39),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2488,Z3758⟩,⟨(R u92 Z610 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2794,Z3930⟩,⟨Z948,(R (R Z2061 u103 103) u112 112),(R u92 Z3113 92),Z4131⟩⟩,⟨⟨(R u65 Z126 65),Z1210,(R Z2297 u47 47),Z3539⟩,⟨(R u1 Z411 1),(R u92 Z1432 92),Z2652,Z3813⟩,⟨Z651,(R u34 Z1801 34),Z2897,Z3960⟩,⟨(R u18 Z974 18),(R Z2114 u97 97),Z3196,(R u18 Z974 18)⟩⟩,⟨⟨Z194,Z1229,(R Z2327 u125 125),Z3613⟩,⟨(R Z483 u2 2),Z1464,Z2693,Z3861⟩,⟨Z706,(R u117 Z1886 117),Z2948,(R (R Z4053 u39 39) u103 103)⟩,⟨(R u117 Z1053 117),(R u98 Z2160 98),(R u63 Z3266 63),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1277,Z2363,Z3661⟩,⟨(R u15 Z531 15),Z1503,(R (R u117 Z2748 117) u125 125),Z3895⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1942 98),Z2998,(R (R Z4103 u39 39) u103 103)⟩,⟨(R u18 Z1095 18),Z2214,Z3327,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1181 u95 95),Z2259,Z3463⟩,⟨(R (R Z350 u79 79) u103 103),(R u92 Z1370 92),Z2594,Z3762⟩,⟨(R u15 Z620 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u117 Z2834 117) 127),Z3938⟩,⟨Z952,Z2076,(R u63 Z3127 63),Z4156⟩⟩,⟨⟨(R u65 Z130 65),Z1214,Z2304,Z3559⟩,⟨(R u1 Z423 1),(R u92 Z1438 92),Z2665,Z3828⟩,⟨Z663,(R u98 Z1827 98),(R Z2910 u128 128),Z4030⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3201,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1236,(R u48 Z2331 48),Z3617⟩,⟨Z498,(R Z1469 u31 31),(R Z2699 u114 114),Z3869⟩,⟨(R Z722 u94 94),Z1905,(R (R Z2961 u123 123) u125 125),Z4061⟩,⟨Z1063,Z2170,(R u63 (R u48 Z3270 48) 63),Z1063⟩⟩,⟨⟨Z281,(R Z1286 u81 81),Z2375,Z3703⟩,⟨Z547,Z1513,Z2753,Z3903⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R Z3013 u114 114),(R (R Z4111 u39 39) u103 103)⟩,⟨(R u82 Z1114 82),(R Z2221 u123 123),Z3337,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1187,(R Z2272 u112 112),Z3488⟩,⟨Z363,(R u92 Z1423 92),(R (R Z2620 u55 55) u59 59),Z3771⟩,⟨(R u15 Z630 15),Z1780,(R u127 (R u117 Z2847 117) 127),Z3946⟩,⟨Z962,Z2091,(R u63 Z3140 63),Z4164⟩⟩,⟨⟨Z172,Z1218,Z2311,Z3577⟩,⟨(R u65 Z440 65),(R u92 Z1442 92),Z2679,Z3832⟩,⟨(R Z670 u79 79),(R u98 Z1837 98),Z2919,Z4039⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z2134 34),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z225 65),Z1248,(R u48 Z2341 48),Z3632⟩,⟨(R u15 Z517 15),Z1490,(R u117 Z2732 117),Z3875⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),Z2977,(R (R Z4067 u39 39) u103 103)⟩,⟨(R Z1070 u81 81),(R (R Z2195 u47 47) u59 59),(R u63 (R u48 Z3274 48) 63),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1305 18),(R Z2379 u112 112),Z3722⟩,⟨(R Z559 u79 79),Z1606,(R (R Z2778 u50 50) u53 53),Z3914⟩,⟨Z917,(R u48 Z2028 48),Z3071,Z4118⟩,⟨Z1129,(R u48 Z2230 48),Z3385,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1192,Z2282,Z3500⟩,⟨Z403,(R u92 Z1427 92),Z2643,Z3789⟩,⟨(R u15 Z634 15),(R (R Z1795 u97 97) u103 103),(R Z2880 u55 55),Z3955⟩,⟨(R Z966 u81 81),Z2103,Z3184,(R Z966 u81 81)⟩⟩,⟨⟨Z186,Z1225,Z2320,Z3591⟩,⟨(R u65 Z449 65),Z1453,Z2683,Z3849⟩,⟨(R Z693 u16 16),(R u98 Z1841 98),(R Z2934 u59 59),Z4047⟩,⟨Z1025,(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63),Z1025⟩⟩,⟨⟨(R u65 Z232 65),Z1265,(R u48 Z2345 48),Z3641⟩,⟨(R u15 Z524 15),(R (R Z1498 u94 94) u125 125),(R u117 Z2739 117),Z3883⟩,⟨Z815,(R u98 Z1932 98),Z2992,Z4075⟩,⟨(R u18 Z1083 18),Z2203,Z3321,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1323 82),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3735⟩,⟨(R (R Z590 u16 16) u28 28),(R (R (R Z1631 u16 16) u28 28) u31 31),(R u117 Z2787 117),Z3924⟩,⟨Z934,Z2053,(R (R Z3094 u28 28) u59 59),Z4123⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2240 48),Z3439,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1177 u95 95),Z2253,Z3458⟩,⟨Z329,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3759⟩,⟨Z613,(R u98 Z1735 98),Z2795,Z3934⟩,⟨Z949,(R (R Z2062 u103 103) u112 112),(R u92 Z3117 92),Z4132⟩⟩,⟨⟨(R u65 Z127 65),Z1211,(R Z2299 u47 47),Z3540⟩,⟨(R u1 Z414 1),(R u92 Z1433 92),Z2655,Z3816⟩,⟨Z652,(R u34 Z1810 34),(R Z2906 u128 128),Z4017⟩,⟨(R u18 Z982 18),(R Z2115 u97 97),Z3197,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1230,(R Z2328 u125 125),Z3614⟩,⟨(R Z484 u2 2),Z1465,(R Z2695 u114 114),Z3864⟩,⟨(R Z718 u94 94),(R u117 Z1888 117),Z2958,Z4054⟩,⟨Z1057,(R u98 Z2161 98),(R u63 (R u48 Z3267 48) 63),Z1057⟩⟩,⟨⟨(R Z270 u2 2),Z1280,Z2364,Z3670⟩,⟨Z541,Z1504,(R (R u117 Z2750 117) u125 125),Z3900⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1943 98),Z3001,(R (R Z4104 u39 39) u103 103)⟩,⟨(R u82 Z1103 82),(R Z2217 u123 123),Z3328,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,Z2265,Z3464⟩,⟨(R (R Z351 u79 79) u103 103),(R u92 Z1375 92),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u15 Z621 15),Z1746,(R u127 Z2837 127),Z3939⟩,⟨Z953,Z2083,(R u63 Z3128 63),Z4157⟩⟩,⟨⟨Z139,Z1215,Z2306,Z3561⟩,⟨(R u1 Z424 1),(R u92 Z1439 92),(R Z2670 u50 50),Z3829⟩,⟨Z664,(R u98 Z1828 98),Z2912,Z4034⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z2126 34),Z3220,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u1 Z207 1),Z1239,(R u48 Z2332 48),Z3618⟩,⟨(R Z509 u66 66),(R Z1470 u31 31),(R u117 Z2727 117),Z3870⟩,⟨(R Z723 u94 94),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨(R u117 Z1064 117),Z2174,(R u63 Z3271 63),(R u117 Z1064 117)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R Z2376 u112 112),Z3706⟩,⟨Z548,Z1515,Z2767,(R (R Z3906 u39 39) u103 103)⟩,⟨(R u82 Z907 82),Z2011,(R Z3015 u114 114),(R (R Z4112 u39 39) u103 103)⟩,⟨(R u82 Z1115 82),(R Z2222 u123 123),Z3339,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1189,(R Z2274 u112 112),Z3493⟩,⟨Z400,(R u92 Z1424 92),Z2623,Z3774⟩,⟨(R u15 Z631 15),Z1781,(R u127 Z2850 127),(R (R Z3949 u39 39) u103 103)⟩,⟨Z963,Z2093,(R Z3149 u53 53),Z4165⟩⟩,⟨⟨Z174,Z1222,Z2313,Z3578⟩,⟨(R u65 Z443 65),(R u92 Z1444 92),Z2680,Z3835⟩,⟨Z671,(R u98 Z1838 98),Z2920,Z4040⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z2135 34),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z226 65),Z1251,(R u48 Z2342 48),Z3633⟩,⟨(R u15 Z518 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u117 Z2733 117),Z3880⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1918 34),Z2978,Z4068⟩,⟨Z1076,Z2197,Z3317,Z1076⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),(R u127 Z2420 127),Z3724⟩,⟨(R Z560 u79 79),(R (R Z1628 u28 28) u31 31),(R u117 Z2781 117),Z3916⟩,⟨Z922,(R u48 Z2029 48),Z3085,Z4120⟩,⟨Z1132,Z2233,Z3412,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1197,Z2283,Z3524⟩,⟨Z404,(R u92 Z1428 92),(R Z2645 u123 123),Z3791⟩,⟨Z637,(R (R Z1798 u97 97) u103 103),(R Z2881 u55 55),Z3957⟩,⟨(R Z967 u81 81),Z2106,Z3185,(R Z967 u81 81)⟩⟩,⟨⟨(R Z188 u66 66),Z1226,(R Z2323 u125 125),Z3595⟩,⟨(R u65 Z450 65),Z1454,Z2690,Z3854⟩,⟨(R Z694 u16 16),Z1850,(R Z2935 u59 59),Z4048⟩,⟨Z1037,(R u98 Z2151 98),(R u127 Z3260 127),Z1037⟩⟩,⟨⟨(R u65 Z233 65),Z1268,Z2354,Z3642⟩,⟨(R u15 Z525 15),(R (R Z1499 u95 95) u125 125),(R u117 Z2742 117),Z3884⟩,⟨Z817,(R u98 Z1936 98),Z2994,Z4076⟩,⟨(R u18 Z1087 18),Z2207,Z3323,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u92 (R u82 Z1329 82) 92),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3739⟩,⟨(R u92 Z597 92),(R u92 Z1649 92),(R u117 Z2788 117),Z3925⟩,⟨Z935,Z2056,(R (R Z3096 u28 28) u59 59),Z4127⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2241 48),Z3445,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1179 u95 95),Z2257,Z3460⟩,⟨Z332,(R (R Z1367 u31 31) u59 59),(R u117 Z2525 117),Z3760⟩,⟨Z618,(R u98 Z1736 98),Z2799,Z3936⟩,⟨Z950,Z2064,(R (R Z3118 u123 123) u128 128),Z4154⟩⟩,⟨⟨(R u65 Z128 65),Z1212,(R Z2300 u47 47),Z3542⟩,⟨(R u1 Z420 1),(R u92 Z1436 92),Z2656,Z3823⟩,⟨Z653,(R u34 Z1812 34),(R Z2907 u128 128),Z4019⟩,⟨(R u82 Z997 82),Z2117,Z3198,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1231,Z2329,Z3615⟩,⟨Z486,Z1466,(R Z2696 u114 114),Z3866⟩,⟨(R Z720 u94 94),(R u117 Z1898 117),(R (R Z2959 u123 123) u125 125),Z4055⟩,⟨(R u117 Z1058 117),(R u98 Z2163 98),(R u63 Z3268 63),(R u117 Z1058 117)⟩⟩,⟨⟨Z275,(R Z1282 u81 81),Z2365,Z3696⟩,⟨Z542,Z1509,(R (R u117 Z2751 117) u125 125),Z3901⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1948 98),Z3003,(R (R Z4108 u39 39) u103 103)⟩,⟨(R u82 Z1108 82),(R Z2219 u123 123),Z3333,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1184,Z2269,Z3465⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R u15 Z622 15),(R (R Z1768 u33 33) u39 39),(R u127 Z2841 127),Z3944⟩,⟨Z960,(R Z2088 u33 33),(R u63 Z3136 63),Z4162⟩⟩,⟨⟨Z141,Z1216,Z2307,Z3572⟩,⟨(R u1 Z426 1),(R u92 Z1440 92),(R Z2673 u50 50),Z3830⟩,⟨(R Z665 u79 79),(R u98 Z1829 98),Z2917,Z4035⟩,⟨(R u82 Z1008 82),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1242,(R u48 Z2333 48),Z3619⟩,⟨Z512,(R Z1471 u31 31),(R u117 Z2729 117),Z3873⟩,⟨(R u15 Z735 15),(R u34 Z1911 34),Z2965,Z4063⟩,⟨(R u117 Z1065 117),(R (R Z2191 u47 47) u59 59),(R u63 (R u48 Z3272 48) 63),(R u117 Z1065 117)⟩⟩,⟨⟨Z288,(R u18 Z1296 18),(R Z2377 u112 112),Z3716⟩,⟨Z554,Z1516,Z2768,Z3908⟩,⟨(R u82 Z910 82),(R u48 Z2025 48),(R Z3016 u114 114),(R (R Z4113 u39 39) u103 103)⟩,⟨(R u82 Z1121 82),Z2223,Z3341,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1190,(R Z2275 u112 112),Z3495⟩,⟨Z401,(R u92 Z1425 92),(R Z2641 u123 123),Z3784⟩,⟨(R u15 Z632 15),Z1792,Z2859,Z3950⟩,⟨(R Z964 u81 81),Z2096,Z3177,Z4166⟩⟩,⟨⟨Z177,Z1223,Z2315,Z3579⟩,⟨(R u65 Z446 65),(R u92 Z1446 92),Z2681,Z3837⟩,⟨Z677,(R u98 Z1839 98),Z2922,Z4044⟩,⟨(R u82 Z1012 82),(R u34 Z2137 34),(R (R Z3228 u94 94) u125 125),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1260 u17 17),(R u48 Z2343 48),Z3635⟩,⟨(R u15 Z519 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2736 117),Z3881⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1922 34),(R Z2989 u50 50),Z4069⟩,⟨(R u18 Z1077 18),Z2200,Z3318,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1316 82) 92),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3732⟩,⟨Z565,(R (R (R Z1629 u16 16) u28 28) u31 31),(R u117 Z2782 117),Z3917⟩,⟨Z924,(R u48 Z2031 48),(R Z3092 u59 59),Z4121⟩,⟨Z1135,(R u48 Z2235 48),Z3434,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1200,Z2286,Z3536⟩,⟨Z405,(R u92 Z1429 92),(R Z2646 u123 123),Z3792⟩,⟨Z643,Z1799,(R Z2883 u55 55),Z3958⟩,⟨Z970,Z2109,Z3186,Z970⟩⟩,⟨⟨(R Z191 u66 66),Z1227,(R Z2325 u125 125),Z3596⟩,⟨(R u65 Z452 65),Z1456,Z2691,Z3858⟩,⟨(R Z695 u16 16),Z1852,Z2946,Z4049⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2361,Z3644⟩,⟨(R u15 Z529 15),Z1501,(R u117 Z2745 117),Z3885⟩,⟨Z820,(R u98 Z1937 98),Z2995,Z4077⟩,⟨(R u18 Z1089 18),Z2209,Z3324,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1341,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3745⟩,⟨(R u92 Z603 92),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2789 117),(R (R Z3928 u39 39) u103 103)⟩,⟨Z936,(R (R Z2058 u103 103) u112 112),Z3111,Z4129⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2242 48),Z3449,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
