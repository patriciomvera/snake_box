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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 100065222246416) (lf 155659) (lf 155659)) (lf 3825606697) (lf 14832738507) (lf 1990771)) (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 16443416725) (lf 68727732084797)) (node (lf 1677910035) (lf 16443154581) (lf 1810525) (lf 3490079)) (node (lf 981886983751221386) (lf 95509714830349899516968988) (lf 132506789404841) (lf 3490135))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 102816082665643) (lf 12396716465226405969936) (lf 134156727894194)) (node (node (lf 95667109314694) (lf 131955757547606) (lf 95667109314694) (lf 95667109314694)) (lf 132503030849681) (lf 999917878962176150) (lf 139104597410012)) (node (lf 118207768879239) (lf 100617260679318) (lf 139103053766813) (lf 3440943)) (node (lf 1812127759) (lf 1745097) (lf 15906463915) (lf 3162467))) (node (node (node (lf 110512261111943) (lf 136349911810076) (lf 110512261111943) (lf 110512261111943)) (lf 3288702989) (lf 12470404365078758055954) (lf 134706483601589)) (node (node (lf 7674638256168252833928) (lf 136355683172466) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610018867) (lf 136903762043093) (lf 3187075)) (node (lf 119307817394327) (lf 33539064487963) (lf 1859683) (lf 3359035)) (node (lf 1482921) (lf 7047028807) (lf 16980517101) (lf 3482023))) (node (node (node (lf 5033517067) (lf 119858981978166) (lf 5033517067) (lf 5033517067)) (lf 11142049619144025096206) (lf 7852433491) (lf 13872528070709319761976)) (node (lf 12013723795) (lf 133602945163411) (lf 12765696388745191309338) (lf 3457297)) (node (lf 3959644171) (lf 12550815898) (lf 1071984270166999238) (lf 3227973)) (node (lf 100616656707719) (lf 181424519471114) (lf 16040911023) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 117657408552976) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 15906513101) (lf 64329148555347)) (node (node (lf 1171471) (lf 133053792796736) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 1540279456911474758) (lf 68727329235005)) (node (lf 47832447000599) (lf 31339772796951) (lf 6241869853) (lf 3227941)) (node (lf 51131384569883) (lf 1441222253865304120) (lf 136905372803273) (lf 3391835))) (node (node (node (lf 13355835527) (lf 133051108442136) (lf 13355835527) (lf 13355835527)) (lf 12550774955) (lf 114912656949392) (lf 68727597867123)) (node (node (lf 10035389090457605750792) (lf 126458467762266) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751733905) (lf 1777753) (lf 1949918)) (node (lf 819738705199775878) (lf 35737953558553) (lf 995415378645057692) (lf 3162419)) (node (lf 19193315342) (lf 56630687899719) (lf 15235375275) (lf 3424615))) (node (node (node (lf 900803498022609030) (lf 1425454) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234829) (lf 133605092925651) (lf 139104664330421)) (node (lf 3422724115) (lf 63225610002451) (lf 136903762043033) (lf 3285391)) (node (lf 972865490711134356) (lf 67624059232283) (lf 16242229475) (lf 3178813)) (node (lf 30239724216359) (lf 5973286921) (lf 16980484269) (lf 3391859))) (node (node (node (lf 13624254603) (lf 136351656640566) (lf 13624254603) (lf 13624254603)) (lf 1360112928808026126) (lf 7852499029) (lf 16712106200)) (node (lf 14161436819) (lf 1089973376486105234) (lf 122610379350171) (lf 3424537)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 1908841) (lf 3211591)) (node (lf 127005875364007) (lf 119860459298954) (lf 62129722499121) (lf 3391869)))) (node (node (node (node (lf 4764803079) (lf 133050571571216) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 15906480269) (lf 13651140117479000129586)) (node (node (lf 3154239499) (lf 1785946) (lf 3154239499) (lf 3154239499)) (lf 106114751783085) (lf 122610110882003) (lf 114852675792889672658288700)) (node (lf 3691175943) (lf 1396146674501730326) (lf 8389369933) (lf 3162407)) (node (lf 121506840682651) (lf 1581232) (lf 1080992019110232232) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 102265050841116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452171) (lf 50033618231379) (lf 13724918087124272185396)) (node (node (lf 114910844559501) (lf 138553095848026) (lf 114910844559501) (lf 114910844559501)) (lf 7084346957107568115856) (lf 5973401625) (lf 8658067521)) (node (lf 963870385950048390) (lf 35737953542169) (lf 14967070935) (lf 3359031)) (node (lf 106113677893777) (lf 118210990497927) (lf 129757540335786) (lf 3309929))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 133605092909203) (lf 1135043461982617780)) (node (lf 3422773267) (lf 102816619602099) (lf 1117012018828214424) (lf 3449251)) (node (lf 1269787) (lf 67623924883483) (lf 1612345848116297766) (lf 3408193)) (node (lf 56628540203047) (lf 14564335817) (lf 132507057627309) (lf 3178869))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 1071953480082866342) (lf 14832804051) (lf 8389615707)) (node (lf 10182981059645553156114) (lf 3557187605) (lf 122610245066955) (lf 3326235)) (node (lf 120407060603019) (lf 68723570860077) (lf 66527500755017) (lf 3293515)) (node (lf 1035927981531660455) (lf 7315497035) (lf 13577380161132188794928) (lf 3408255)))) (node (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 5436448785) (lf 134706483716275)) (node (node (lf 96216999387271) (lf 2031736) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 122609976631495) (lf 139104597410012)) (node (lf 84023517546404981246148614) (lf 12282380454) (lf 139103053766869) (lf 3244331)) (node (lf 990879889489084564) (lf 696393) (lf 16040960203) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 3288703019) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497287824) (lf 8120901705) (lf 1056881)) (node (lf 88520954929301) (lf 66524816023577) (lf 193522637176920) (lf 3522871)) (node (lf 105563922071696) (lf 126458200121478) (lf 68727060930605) (lf 3285391))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 1089990970819895442) (lf 66527500640313)) (node (lf 10403094675) (lf 133603213615283) (lf 67626206978075) (lf 3383707)) (node (lf 6107144219) (lf 11585104750433446215706) (lf 128108608643271) (lf 3522881)) (node (lf 10847144912192706764806) (lf 14564270217) (lf 16175194343) (lf 3375481))) (node (node (node (lf 9887797121270329483274) (lf 133053390143546) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1071952929991475342) (lf 16443449557) (lf 8255135803)) (node (lf 117108525703317) (lf 4094074901) (lf 999920078253867162) (lf 3359007)) (node (lf 837755303000948874) (lf 35738221912093) (lf 13282196222757367775272) (lf 3293523)) (node (lf 1384489) (lf 7315628109) (lf 1085498367919587536) (lf 3539327))))) (node (node (node (node (node (lf 141838208024582) (lf 102264245534736) (lf 141838208024582) (lf 141838208024582)) (lf 3288670217) (lf 15906480331) (lf 67627817787491)) (node (node (lf 112710479126669) (lf 119859653066816) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 9003002018649834406036) (lf 68727732019293)) (node (lf 1677910023) (lf 134152566751380) (lf 6241869909) (lf 3522847)) (node (lf 1286173) (lf 1581121) (lf 136904835915977) (lf 3539287))) (node (node (node (lf 13355786375) (lf 119856968712216) (lf 13355786375) (lf 13355786375)) (lf 96218878664843) (lf 132505178579089) (lf 134156727763122)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 972895731106496662) (lf 1056891)) (node (lf 118209782161559) (lf 35737953558581) (lf 139103053717661) (lf 3457327)) (node (lf 157231907782670) (lf 1745101) (lf 16040878283) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 12470512451469814947858) (lf 139104933028053)) (node (node (lf 1204243) (lf 138554706460786) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 119311441764505) (lf 3195139)) (node (lf 119307817394325) (lf 67624059232307) (lf 23757373539) (lf 3391803)) (node (lf 1482925) (lf 5973352521) (lf 16175177933) (lf 3506545))) (node (node (node (lf 9597722763) (lf 126456051843126) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417126) (lf 5704933397) (lf 136905641238745)) (node (lf 14161207443) (lf 133603213598867) (lf 12765696388194831515674) (lf 3490065)) (node (lf 6107127819) (lf 12550750362) (lf 1071984270166999206) (lf 3293509)) (node (lf 127005875314855) (lf 14698520779) (lf 1974385) (lf 3219847)))) (node (node (node (node (lf 9799024774) (lf 119856431841296) (lf 9799024774) (lf 9799024774)) (lf 11342766217) (lf 14027432077) (lf 64329148424243)) (node (node (lf 1140973579) (lf 136352327729216) (lf 1140973579) (lf 1140973579)) (lf 62126769446957) (lf 1540279456911474710) (lf 68726792364093)) (node (lf 3691175955) (lf 31339772698647) (lf 68725718605853) (lf 3260709)) (node (lf 10478164998020038606868) (lf 1441222253865304112) (lf 136905372803241) (lf 3490139))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 11611234443) (lf 131955422757008) (lf 66528306159701)) (node (node (lf 88520417992841) (lf 131956025983066) (lf 88520417992841) (lf 88520417992841)) (lf 132504104607913) (lf 5973401685) (lf 8658067577)) (node (lf 963853893275631750) (lf 66524816023607) (lf 1135028616763703452) (lf 3277107)) (node (lf 157231907782670) (lf 1468220762355195910) (lf 130857723248842) (lf 3457383))) (node (node (node (lf 900812294115631238) (lf 117659421818926) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 133605361361107) (lf 1135043461982863540)) (node (lf 1812127763) (lf 63225878437907) (lf 136903762026649) (lf 3293443)) (node (lf 972861642219094152) (lf 32439015923739) (lf 1892455) (lf 3277117)) (node (lf 56628003282983) (lf 14027399367) (lf 15906480301) (lf 3424627))) (node (node (node (lf 10403045515) (lf 138550679928886) (lf 10403045515) (lf 10403045515)) (lf 97318524510375) (lf 6241820693) (lf 136905574121688)) (node (lf 7748434236364146507923) (lf 1482805) (lf 121510733439179) (lf 3490073)) (node (lf 102814874558611) (lf 35738222026797) (lf 66528037642343) (lf 3342663)) (node (lf 127005338427527) (lf 1679437) (lf 62129454063665) (lf 3416479)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 8707854109071898132620) (lf 13651140117478999998514)) (node (node (lf 3154239495) (lf 1884262) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 119311441748119) (lf 114852675792889672121417788)) (node (lf 5838659591) (lf 1396146124410372118) (lf 6241755165) (lf 3211559)) (node (lf 121506840682645) (lf 1581216) (lf 1117020816129196200) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 12550758539) (lf 63227757764691) (lf 13724936101522781667380)) (node (node (lf 97317584773257) (lf 131956831289446) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827497320616) (lf 66526426882073) (lf 8658034801)) (node (lf 1253401) (lf 66524816023605) (lf 14967062742) (lf 3424567)) (node (lf 106113677861009) (lf 127008023044231) (lf 130857051963562) (lf 3342697))) (node (node (node (lf 1006739467) (lf 133052584837166) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 133605361344659) (lf 2039929)) (node (lf 5570256915) (lf 100617462112403) (lf 1794139) (lf 3482023)) (node (lf 1946378259) (lf 11584825526706189451290) (lf 1612345848116068390) (lf 3440961)) (node (lf 56628003266567) (lf 15638077641) (lf 139104127393965) (lf 3309941))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 8781442908838841073806) (lf 16443416787) (lf 8389615675)) (node (lf 86321931657363) (lf 7852171315) (lf 122610245066907) (lf 3391773)) (node (lf 120409073885339) (lf 68723570860061) (lf 66527500754985) (lf 3342667)) (node (lf 1035923583082487942) (lf 6241787981) (lf 13577380161131920359472) (lf 3441023)))) (node (node (node (node (lf 4765048839) (lf 102264782405656) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 7583965257) (lf 134706483585203)) (node (node (lf 79174434898054) (lf 2064508) (lf 79174434898054) (lf 79174434898054)) (lf 132503030849705) (lf 122609976631447) (lf 16980541676)) (node (lf 100615582834835) (lf 12282380438) (lf 121510733455517) (lf 3309867)) (node (lf 990879889489084556) (lf 696397) (lf 16040960171) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 50033618214931) (lf 136905641320629)) (node (node (lf 7674638247921714299016) (lf 133057014022256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 5973286937) (lf 8657969217)) (node (lf 84122774184073) (lf 94300641405253634983526424) (lf 193522637176912) (lf 3178809)) (node (lf 105563922038928) (lf 1646665) (lf 62129722466349) (lf 3375473))) (node (node (node (lf 5033287691) (lf 105565330604086) (lf 5033287691) (lf 5033287691)) (lf 26941189349391) (lf 1744981) (lf 13872528070710125199448)) (node (lf 12013707411) (lf 133602810945683) (lf 67626072694811) (lf 3211529)) (node (lf 50031738724379) (lf 11585104749883086422042) (lf 128108608643239) (lf 3547567)) (node (lf 100617059377319) (lf 15638012041) (lf 16175194287) (lf 3424633))) (node (node (node (lf 86321394720907) (lf 136351925076026) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 14564368533) (lf 13946297033705831219258)) (node (lf 954862087250813074) (lf 7852236853) (lf 999920078253801626) (lf 3408159)) (node (lf 981870491076804746) (lf 68723839311917) (lf 13282196226605859799080) (lf 3342675)) (node (lf 3288670247) (lf 6241755149) (lf 1085498367919587504) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 105562780467216) (lf 1138823) (lf 1138823)) (lf 3825541129) (lf 13758980237) (lf 67627817787475)) (node (node (lf 918828891648401546) (lf 126456722931776) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622097) (lf 1761367) (lf 68727732019261)) (node (lf 3691192343) (lf 1499191) (lf 6241869901) (lf 3178789)) (node (lf 33537051025429) (lf 35738222010417) (lf 136904835915945) (lf 3342681))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 11745468587) (lf 132505178546321) (lf 133605831098546)) (node (node (lf 10035244958226898321416) (lf 136353804124246) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132504104607917) (lf 999917878962077846) (lf 25636634746)) (node (lf 118209782145171) (lf 66524279136309) (lf 139103053652125) (lf 3506479)) (node (lf 19193348118) (lf 14228750536) (lf 16040878251) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 4094009357) (lf 12470512453668838203410) (lf 139104933028021)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 32439284424723) (lf 136903762043081) (lf 3227907)) (node (lf 720660063086346376) (lf 33539064422427) (lf 23757471843) (lf 3506491)) (node (lf 12081004712) (lf 7047094345) (lf 16175177901) (lf 3539313))) (node (node (node (lf 10403029131) (lf 131953610063926) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 7852466261) (lf 136905574121688)) (node (lf 12013756563) (lf 837769598330101906) (lf 122610379350227) (lf 3178773)) (node (lf 6107389979) (lf 102816283967642) (lf 1071984270166769830) (lf 3342661)) (node (lf 127004935774343) (lf 13758980235) (lf 62129722695761) (lf 3244411)))) (node (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 15906611405) (lf 67627683307571)) (node (node (lf 1140973575) (lf 138551351017536) (lf 1140973575) (lf 1140973575)) (lf 62126769446953) (lf 1540279456911376406) (lf 114852675792889672658419804)) (node (lf 5838659603) (lf 1396146674501828646) (lf 8389369941) (lf 3309861)) (node (lf 10478164998020038606860) (lf 1441222253865271344) (lf 132506789159081) (lf 3244381))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 131955422724240) (lf 68727597867093)) (node (node (lf 97317584773263) (lf 133055537627226) (lf 97317584773263) (lf 97317584773263)) (lf 132503030800529) (lf 5973401673) (lf 8658067569)) (node (lf 963870386017198226) (lf 66524279136297) (lf 1135028616763637916) (lf 3309875)) (node (lf 88521223381137) (lf 1468229558448218118) (lf 130857723248810) (lf 3506535))) (node (node (node (lf 900812294652502150) (lf 119858445107246) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 133605361377491) (lf 1117027414004367540)) (node (lf 3422740499) (lf 11289920813158069854226) (lf 136903761928345) (lf 3326211)) (node (lf 972865490711134344) (lf 67623924949035) (lf 57731273482279) (lf 3350935)) (node (lf 56628540153895) (lf 14564270279) (lf 139104396091597) (lf 3506547))) (node (node (node (lf 11476787339) (lf 105565599039546) (lf 11476787339) (lf 11476787339)) (lf 97318524510351) (lf 7852433429) (lf 16712007896)) (node (lf 1220629) (lf 3825639475) (lf 121510733439131) (lf 3522841)) (node (lf 120407060603027) (lf 35738222026781) (lf 62129454243913) (lf 3162443)) (node (lf 127005875298439) (lf 5436448843) (lf 13577380161132188991568) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 1712209) (lf 13651140116928103333938)) (node (node (lf 9961448974183116652550) (lf 1966192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132503030849709) (lf 122610110881991) (lf 114852675792886373586534460)) (node (lf 5838921751) (lf 100617327796375) (lf 8389369885) (lf 3309863)) (node (lf 720662262378037388) (lf 12953452704) (lf 1117024664621220008) (lf 3408225))) (node (node (node (lf 9740205152083657170950) (lf 1277980) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 837765199746654346) (lf 47834460741651) (lf 13724936103172250435636)) (node (node (lf 114910844690577) (lf 133056342933606) (lf 114910844690577) (lf 114910844690577)) (lf 8855234388183685070992) (lf 8120901717) (lf 1056889)) (node (lf 10330573028832560988180) (lf 35737953443865) (lf 6241853521) (lf 3473719)) (node (lf 88521156264080) (lf 117661167575174) (lf 1941613) (lf 3244397))) (node (node (node (lf 2885787659) (lf 136351119769646) (lf 2885787659) (lf 2885787659)) (lf 15906218125) (lf 981902380739747986) (lf 66528306077785)) (node (lf 5570453523) (lf 133602945179827) (lf 67626206978131) (lf 3514795)) (node (lf 1946378251) (lf 11585104750433446281258) (lf 1612345298024710182) (lf 3473729)) (node (lf 56628540137479) (lf 14027399305) (lf 1135039063399170220) (lf 3342709))) (node (node (node (lf 13624500363) (lf 126456320278586) (lf 13624500363) (lf 13624500363)) (lf 1071953480082866318) (lf 14295916693) (lf 8255332443)) (node (lf 117108525670547) (lf 4094107701) (lf 122610245001371) (lf 3490077)) (node (lf 120409073868947) (lf 35738221977629) (lf 66528037642281) (lf 3342673)) (node (lf 1035927981128999046) (lf 7315529805) (lf 132507057856721) (lf 3473791)))) (node (node (node (node (lf 9597689991) (lf 105563317338136) (lf 9597689991) (lf 9597689991)) (lf 1342097980676988938) (lf 5436416017) (lf 133605898215603)) (node (node (lf 95667176464522) (lf 119861129461846) (lf 95667176464522) (lf 95667176464522)) (lf 106114751783057) (lf 122609976533143) (lf 16980541660)) (node (lf 118207768879251) (lf 100617260679318) (lf 139103053766861) (lf 3359023)) (node (lf 990878240020267148) (lf 178126521466952) (lf 15906660555) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 63227757748243) (lf 139104664576213)) (node (node (lf 7674638256168252850316) (lf 136355548954736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 8120901657) (lf 1056833)) (node (lf 119307280507029) (lf 94300641436780481642561560) (lf 193522637144144) (lf 3211577)) (node (lf 160532187676712) (lf 5436416071) (lf 1639371844329504812) (lf 3441009))) (node (node (node (lf 2885902347) (lf 1490998) (lf 2885902347) (lf 2885902347)) (lf 26941189316623) (lf 5973385299) (lf 13872528070710125199416)) (node (lf 14161191059) (lf 102816619585683) (lf 12765696388745191374922) (lf 3244301)) (node (lf 3959644179) (lf 102816351084699) (lf 128108608413863) (lf 3178821)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 1958119) (lf 3449251))) (node (node (node (lf 95117487743115) (lf 138550948364346) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622125) (lf 16443482325) (lf 2072701)) (node (lf 954862087519248530) (lf 12148170901) (lf 990912328639266970) (lf 3440927)) (node (lf 981886983818403986) (lf 68723839311901) (lf 136905372803303) (lf 3359063)) (node (lf 3825541159) (lf 7315496973) (lf 1085498367919390896) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 1179664) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 14832771277) (lf 67627817787443)) (node (node (lf 918828892453707914) (lf 131954281152576) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446959) (lf 48934106587159) (lf 68727731888189)) (node (lf 5838675991) (lf 31339772796967) (lf 8389369947) (lf 3195173)) (node (lf 33537051025421) (lf 11806492703664571351088) (lf 128108608430249) (lf 3359067))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 131955422757064) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 138552827412566) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030833297) (lf 999917328870719638) (lf 1958111)) (node (lf 118209782145159) (lf 35737953558569) (lf 1135028616763703500) (lf 3522863)) (node (lf 19193348110) (lf 1630279) (lf 16040681643) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 105564793733166) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 120410953392339) (lf 136905641074869)) (node (lf 1812111379) (lf 63225878470707) (lf 119311441666201) (lf 3260675)) (node (lf 7969714099905612644488) (lf 67624059232299) (lf 16309346531) (lf 3522875)) (node (lf 1368103) (lf 5436416009) (lf 16980484301) (lf 3359091))) (node (node (node (lf 11476770955) (lf 133053121708086) (lf 11476770955) (lf 11476770955)) (lf 1360113478899384334) (lf 5973385237) (lf 16712106216)) (node (lf 14161240211) (lf 1089971177462849682) (lf 122610379350219) (lf 3277079)) (node (lf 50031738707987) (lf 102816283967642) (lf 1071983720075411622) (lf 3162439)) (node (lf 100617059360903) (lf 14698504331) (lf 62129722695729) (lf 3375485)))) (node (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (lf 11879653513) (lf 14832738445) (lf 13651140117479000129618)) (node (node (lf 3154255887) (lf 1753174) (lf 3154255887) (lf 3154255887)) (lf 62126769446929) (lf 1540278906820018198) (lf 114852675792889672658419772)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 6241820701) (lf 3326245)) (node (lf 88521223397525) (lf 12953452704) (lf 136904835670185) (lf 3342685))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 12550791339) (lf 1728595) (lf 68727597867061)) (node (node (lf 97317584773261) (lf 136354072559706) (lf 97317584773261) (lf 97317584773261)) (lf 132504104607889) (lf 8120901719) (lf 1056893)) (node (lf 963870386017198214) (lf 66524279136281) (lf 1135028616360984732) (lf 3326259)) (node (lf 106113677893785) (lf 127008023060679) (lf 130857723052202) (lf 3539303))) (node (node (node (lf 900812294652559497) (lf 126455514972206) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906218155) (lf 120410953375891) (lf 1135041812513849524)) (node (lf 5570224147) (lf 11289920815357093109778) (lf 977398781112287384) (lf 3350935)) (node (lf 972865490711117960) (lf 67623924949019) (lf 1612345848116297798) (lf 3375425)) (node (lf 30239724199943) (lf 15638012103) (lf 139104396091565) (lf 3539315))) (node (node (node (lf 13624270987) (lf 1523770) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 14564368595) (lf 8389615731)) (node (lf 10182981059645284720658) (lf 4094074931) (lf 121510733373595) (lf 3244315)) (node (lf 102814874558603) (lf 68723839311931) (lf 62129454243881) (lf 3244363)) (node (lf 819750800968704134) (lf 6241755211) (lf 13577380161132188991536) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7583965261) (lf 134706483716307)) (node (node (lf 96216999387275) (lf 1982578) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783081) (lf 122610110881943) (lf 139104664527069)) (node (lf 47832446984199) (lf 100617260679318) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 16040960227) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 117658213859356) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 63228026200147) (lf 139104933028083)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320592) (lf 5973385241) (lf 8658034753)) (node (lf 10330573028832560988168) (lf 66524816023593) (lf 1585337443753328720) (lf 3506487)) (node (lf 105563922071704) (lf 126457260597382) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1812062219) (lf 138550143057966) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 1089988771796639890) (lf 66528305946681)) (node (lf 10134659219) (lf 102816485367955) (lf 51133398278171) (lf 3547567)) (node (lf 3959660571) (lf 11585104750433446281242) (lf 131407277777123) (lf 3506497)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 1974511) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 131953878499386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1071953480082833550) (lf 14832836821) (lf 8255332411)) (node (lf 99516339658901) (lf 7852204085) (lf 999920078253867210) (lf 3522845)) (node (lf 120409073868939) (lf 68723839311925) (lf 13282160193960348811304) (lf 3162451)) (node (lf 1035927981531652230) (lf 5436448781) (lf 132507057856689) (lf 3506559)))) (node (node (node (node (lf 10134560903) (lf 1245208) (lf 10134560903) (lf 10134560903)) (lf 1342104577746755594) (lf 7583965201) (lf 134156727894226)) (node (node (lf 95667176464518) (lf 126458199326806) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607919) (lf 999917878962176198) (lf 16980476124)) (node (lf 100615582834823) (lf 12282282134) (lf 121510733389981) (lf 3408175)) (node (lf 990879889489035404) (lf 1679561) (lf 15906660523) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 133051376877596) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 63228026183699) (lf 139104664576181)) (node (node (lf 7674638256168252850312) (lf 138554572243056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284441139) (lf 103972048106303450790821912) (lf 3162371)) (node (lf 88520954929289) (lf 1531963) (lf 1585337443753328720) (lf 3277113)) (node (lf 1417385) (lf 5973286983) (lf 1639378441399271468) (lf 3457393))) (node (node (node (lf 5033385995) (lf 117659958689846) (lf 5033385995) (lf 5033385995)) (lf 25841409253391) (lf 6241820755) (lf 13872528070710125068344)) (node (lf 10403111059) (lf 133603213631667) (lf 12765696388745191374874) (lf 3244303)) (node (lf 6107127827) (lf 12550815914) (lf 131407143526567) (lf 3195205)) (node (lf 127005338443943) (lf 1663051) (lf 1958063) (lf 3539321))) (node (node (node (lf 112710479093899) (lf 1572928) (lf 112710479093899) (lf 112710479093899)) (lf 62125695688749) (lf 14832803989) (lf 68727732084829)) (node (lf 1237015) (lf 16443154611) (lf 999919527894007962) (lf 3473695)) (node (lf 981886983818403978) (lf 95509714816837451367415836) (lf 132506789404873) (lf 3424599)) (node (lf 7046766631) (lf 14027432139) (lf 1085498367650955440) (lf 95667175669776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e144828f108d 0x211c3ff82871009 0x211e1e883a48fff 0x1e9a463c08f04c9) (w 0x1fbc37c47a78fde 0x1c82465c74f1193 0x233e3d488cd8fba 0x15ac468c4bd1049)) (q (w 0x23563f7874e91a7 0x235e45e84bd104d 0x1d6246cc1650349 0x236e1c687598dae) (w 0x1d5a468c8d1116d 0x2376380838d0daa 0x1f6a46fc15106c1 0x238e3a988e18fba))) (q (q (w 0x1ef63ed87dd0f79 0x1582472c3d109a1 0x131c1d248e78a8e 0x23ae3f7871c91d3) (w 0x1f6c476c7dd0f2d 0x197c477c53d0fb7 0x23ce2b5865a91e3 0x23d6454816510e9)) (q (w 0x6a447bc8c90f25 0x1b643f686a491f3 0x23f63f787d891f7 0x1fb247fc7ef0f25) (w 0x1a943c989018fde 0x1d02482c53d1207 0x107c40647418fde 0x1b4c3d549079166)))) (q (q (q (w 0x240648087d89213 0x235438e490b8d4a 0x23f647e8730921b 0x1652487c22f06bd) (w 0x1b5c3814911841a 0x24563eb87b49227 0x1d8248bc5bf0e12 0x16fe1ce85bf122a)) (q (w 0x9e2371c79d0dc5 0x7441314915845e 0x246e10b83629233 0x69c132891d82a2) (w 0x1b6437c871d123f 0x248616f831a8e3b 0x47c491c1e7063d 0x249e30b85aa924b))) (q (q (w 0xe32494c8eb0f75 0x142441e492b850e 0x1fdc352492d9156 0x1a9436b87f8925f) (w 0x1f0437f47038e06 0xdb441e49318e46 0x24d607f831a9267 0x69a49bc1210949)) (q (w 0x19642f9493982ca 0x1e4c3dd838d0a7a 0xb8c005493b8e9e 0x1c143f08728927b) (w 0xc32394c1bd059a 0xdbc1c3493f8656 0x2506010804c870f 0x250e1e583d10949))))) (q (q (q (q (w 0x251601783af03e5 0x16ba4a3c3cb076d 0xa542e2827500de 0x24c40d34949844a) (w 0x253608281a89297 0x17e24a7c7410e9d 0x132433649518b82 0x255631b862292a7)) (q (w 0x6a24abc5c10b55 0x19924acc38b1196 0x1b643f3495b8b12 0x25763ce879a8db3) (w 0x258629d895f8eae 0x1be2368c6d10e65 0x23dc29d46d98db2 0x1fa43f587508df3))) (q (q (w 0x5b40b8800a92c7 0x1e1e3f7878692cb 0x19c443e49678f26 0x1fac3a1496990e6) (w 0x2a4b5c6fb0e87 0x1f9a4b6c16b02de 0x1b3c3b2496f8f0e 0x1a924b8c70f073a)) (q (w 0x130c47447f38fe6 0x25ce226849e91d3 0x1c8a4bac95f0715 0x1d5413389778da6) (w 0x5fc004817c92f3 0x5fe3f7873082fb 0x1d3a4bdc8e30cbd 0x25fe188897d82fe)))) (q (q (q (w 0x1cda4c0c2bd06ad 0x1c0418889838daa 0x261e3ee877e930b 0x262e24689898dfa) (w 0x1f643bec7ef0ef9 0x263e36886fc931b 0x26462f986d70f89 0x264e38089830625)) (q (w 0x1fd24cac0df0261 0x1c8e35287230f82 0x1b5c393499784ce 0x266e28e83a49333) (w 0x267642f84af10d1 0x1fa24cfc77d0f25 0x1b5438049a18fd6 0x268e26486688dab))) (q (q (w 0x1c1a4d2c20d0389 0x1c1e0de873d0fc6 0x71239ec2970389 0x19bc34849a78522) (w 0xb3c364872a9353 0x1d741ce46c98e16 0x6f4367870e8e57 0x1c3e03582788d9f)) (q (w 0x269a4d5c6370cd1 0x92c1af49a7852e 0x18ec4d249ad8722 0xd7a4d2c6690cda) (w 0x1e4a4d7c36100e2 0x26ce13389b191d6 0x9c24dac44f0941 0x8bc2d749b7845e)))))) (q (q (q (q (q (w 0x26ee14f83909373 0x188248bc9170379 0x151c2d649bd8c6e 0x27064bc838a937f) (w 0x22fa4e1c7eb0f11 0x22fa4e2c8b90afa 0x227a42bc857053e 0x222a4e3c8a10afa)) (q (w 0x1cca4e4c6bd0d6a 0xa941ca4733919a 0x272e4c581a8919b 0x27360f485e10ac9) (w 0x210a4e7c1e904f1 0x1fb24e8c36f06da 0x2356352838b11aa 0x20ea4e9c66f06fa))) (q (q (w 0x9e24eac87506da 0x15ac2a949d7845a 0x276e46e81a893b3 0xd8a383c7070675) (w 0x1c3e353822d0e1e 0x6a24eec2fd01f9 0x278613389df9262 0x164a4a3c9470bfd)) (q (w 0x278e2fe85fb07a6 0x1c043fbc79d0fed 0x279638181a88e03 0x279e35c86b51179) (w 0x27a608d82dd0635 0x27ae1e883d70bfd 0x16ba4f6c6d30f7d 0x12bc42a49ef80e6)))) (q (q (q (w 0x10242ea49f19096 0x27d6142838c93e7 0x1f2a4fbc9290bdd 0x1b405b47cb8fba) (w 0x1fbc3e349f980ce 0x258e4b183888f8f 0x27ee43081d11151 0x27f610b82bd06bd)) (q (w 0xe224ffc7d90cc1 0x1ccc1344a018e9e 0x280e3f086be8e67 0x28160de80030e0a) (w 0xe2a3e4c7eb0f91 0xc5a503c265121a 0x1afc0014a09857a 0x23f433046bf8d82))) (q (q (w 0xcac41546c18622 0x1b5c3a348fd8652 0x1d1e197865e8daf 0x1cd2505c1d10aa9) (w 0x1cc2d947358da6 0x1bc2d94a0d80e2 0xcac1c64a0f80da 0x14fc3ed86609423)) (q (w 0x284e2e085ac8a7f 0x9e2369c6d30ea9 0x285e0e38a15842e 0x1efa50cc22f04e9) (w 0x189c34e46d38da6 0x28762e086989437 0x266a50fc08904c9 0x288627b899b8a32))))) (q (q (q (q (w 0x13fa4fbc9f704c9 0x1932511c175089e 0x25f41874a2588f2 0x1a72514c389144f) (w 0x140450d4a2b85fe 0x28be0ba84f8945b 0x1eaa518c20904e9 0xb1c1ab47358e6a)) (q (w 0x28ce23984568f57 0xd5251ac5b50d3d 0x15fc2fc4a378dae 0x24a649482649473) (w 0x1a7a51dc1d10619 0x1f843bb4a3d88fa 0x14fa51fc75d0eef 0x1db229fc41f0ad6))) (q (q (w 0x18a444d476d8fc2 0x2144142880e9483 0x291612b82871487 0x222a521c7ff1485) (w 0x113427f4a47865e 0x1ea63ee87a89493 0xe92525c3731065 0x8442c94a4d88ee)) (q (w 0x197a2c9c5f90bfa 0x6fc15b4a4f8966 0xaf41b342b78572 0x2946108866c8573) (w 0x1c9a494c9290be1 0x9ec1cb47279322 0x294e368830e9323 0xe740018a030eb9)))) (q (q (q (w 0x280e31188968ebb 0xafe15f82c51409 0xd9a52ac5410c41 0x25c40de4a5785be) (w 0x296623c869892e3 0x2232023c0470749 0xed252dc6af0d7a 0x25d429c4a5d879a)) (q (w 0x14ac1d1852c92eb 0x14b620f853c8a57 0x128252fc79d0f85 0xf8c27d4a61889a) (w 0x23a449b4a638a3a 0x299623e861e926f 0x14e2514c6a31451 0x1992533c6a30962))) (q (q (w 0x1282534c58f098a 0x2002535c4a7079a 0x6f2422c845011e 0x113445546c98d92) (w 0x29b633b86791176 0x29be203840f0175 0x122a4dfc5dd137d 0x2a538c1a51312)) (q (w 0x14e2539c125024e 0x13e253ac1a511ee 0x69253bc4ff0802 0xb7c3124a79820e) (w 0x29f6169831a94f7 0x197a53fc7eb0df5 0x18a4480c6a51202 0x2a0e48185389503))))))) (q (q (q (q (q (q (w 0x1374542c9c30fe1 0x2a1e35785070d4a 0x2a261e983cb0ac9 0xd62545c5470c3d) (w 0x263c0d4496b92d6 0xe22547c30f151b 0x1932548c6b106fa 0xe22549c2ff0c36)) (q (w 0x17ea4bdc6b712f6 0x15f42ff4a958556 0xe4a54cc6a7152f 0x29fc3c44a9b835e) (w 0x10ec218875c8f13 0x29fe17f835e8877 0x69254ec8f70a79 0x23bc3304a9f82ae))) (q (q (w 0x262a477c56b097a 0x2a8653c81070962 0x30405e801d0099 0x19c428384e09547) (w 0x28c65188278954b 0x259e26f89670a71 0x1c063528701034d 0xf84366874d0ee5)) (q (w 0x171c2d54aa78006 0x1e6e52f879a9553 0x17b252fc2df0c41 0x1e022b6c56d0836) (w 0xc3a4c1c30f1306 0x14e24c7c1a5131e 0x29e23bfc77f11da 0x6a2476c79f1226)))) (q (q (q (w 0x2aae24589899312 0x69254eca9d0349 0x1ec03b498b9316 0x295e1198a5680ef) (w 0x1a92556c20903e5 0x1fa43f587f18fe2 0x1a943fb87808fd3 0x1c0c46c47f7891a)) (q (w 0x93c11a4aaf8cf2 0x2ace1db84a29563 0xc7a55ac5151505 0x141c5414ab783c2) (w 0x2aee3f4868c9573 0x6923b2c7650739 0x140429c4abd82a2 0x2ae63388ab8957f))) (q (q (w 0x14e4398c8ff0e61 0x1e743c048ff861e 0x2b06119893c8f03 0x2b0e17280090469) (w 0xd6c562c6d70ff1 0xedc24f4ac78d4a 0x1e7c3ac8a909593 0x1ce63ad87389597)) (q (w 0x2b36352830f0ff2 0x2b3e24f802d0941 0xc3a565cacb0a71 0x1ce41894ad1822a) (w 0x2b265678ac895a7 0xc7a56ac8f7034d 0x1a9256bc02f005a 0x1efc3e087f58fea))))) (q (q (q (q (w 0x2b6648588f28f7f 0xc6c56dc02b03e5 0x70456d4add8632 0x2a1a56dc3190636) (w 0x4540d24a878ce2 0x1e5c4c3848a95bf 0x2b8e2c2866c95c3 0x2b961d285cb0389)) (q (w 0x2b9e31d82d50c41 0x1aa23b0c7610739 0xbc1da4ae98bba 0x2bb62b08aeb8ac6) (w 0x24462b089110acd 0x1a62577c57d0cc9 0x1e4c29d4af18c6e 0x1a943f6c7ed0fde))) (q (q (w 0x2bce24b89a48fdf 0x188a57ac20d0b21 0x138257bc63b05aa 0x1d8c1ce4af982ca) (w 0x2bee1f184f68ec7 0x194257ec6710d49 0x2bfe30f862505fe 0x16fa580c3e31441)) (q (w 0x1f6c32d45bf8486 0x2c1621185fc9607 0x153c2aa81ff0af5 0x153e2eb86a883ff) (w 0xe72583c58b0389 0x13045644a3f947e 0x2c2e26586689613 0x13da3c5c79d0f15)))) (q (q (q (w 0x5dc27f4b0d88ee 0x2b1656286a4961f 0x120a2c9c5d70b25 0x146434c4b1181f2) (w 0x16ac03a83e88a33 0x2b141ab4b138b5a 0x141c3f68afc958b 0x1a9454284de8fdb)) (q (w 0x2bf62be85f8950b 0x25ea58ac15106cd 0xca41c64b178672 0xc6c01583189633) (w 0x250610589409637 0x29224eec0db13b9 0xe0c5214a498a62 0x23ce35988f29487))) (q (q (w 0x2ada58ec6bd0a79 0x176c4a44ab7823e 0x14b635c852c9293 0x274a4bac6bd12e9) (w 0x1ad447749d38d62 0x24ee35b893a91df 0xa29fc6b90a7d 0x1b3400146cb8d96)) (q (w 0x1b0e36180028d9b 0xa362c6c50005 0x1c140de40038d8e 0x1c1638481bc8d8f) (w 0x6f2384c70b0379 0x1d7c1ce41bd8e1a 0x19ee3f2867a873b 0x1bca352c7f90d49)))))) (q (q (q (q (q (w 0x1f7437446f38fd6 0x1b863e086e08dd3 0x1bd2375c79d0dd5 0x1d6c37646f58f3a) (w 0x1bde3ad86f68ddb 0x1d9a385c7e10f41 0x1f84388470d8fc2 0x1c5e3f087168e23)) (q (w 0xe72361c7e30d85 0x1f5c3d1439d8fc6 0x1b163eb86c48eb7 0x1d82382c7d70e09) (w 0x1ee4001475f8fae 0x1c263dc87088007 0x1de23b0c7910ee1 0x1e4436547678f22))) (q (q (w 0x1d8e3c887628d97 0x1cba378c74d0de1 0x1d34366472f8e9a 0x1d362398a928d9b) (w 0x27ba1c3c6b1070d 0x1abc55c477180e2 0x1e4635787ec8ef3 0x17bc34783850cb9)) (q (w 0x23ec4f689a10fb2 0xe223cec7f50fe2 0x10342fe47a186da 0x1ee61e189708f47) (w 0x15ce2b8857312e1 0x1d3a3e0c0e30635 0x1b4c2f847d791f6 0x1b2c39647dd8716)))) (q (q (q (w 0x197c4c6848a8fc3 0x1bf447086608fc7 0x1fae2388a648fcb 0x1fb631084730c49) (w 0x1b323fcc5d90d51 0x26360d48113021a 0x2bba4f7c37b0d9d 0x270c3f84a658c72)) (q (w 0x2ae64f685f09527 0x115258fc0e308a9 0x1b343d24b2181d2 0x2c963eb838c9647) (w 0x1982593c27b0715 0x15a4594c38d11c6 0x2cae2fe85f904f6 0x2952596c42f0c45))) (q (q (w 0xaf418d4a55857a 0x54421784f8965f 0x41c5384b318916 0x24bc36a81a49667) (w 0x2cde3ac8388966b 0x1a4236cc6d90d19 0x4243f14b398fce 0x1f5e3eb83888fc7)) (q (w 0x1a4259dc78909bd 0x93c2ea4b3d8c16 0x9c0054b3f8b66 0x2d0e15e89349683) (w 0x2aaa3f1c32f0fc5 0x2c4a5a2c4b3020e 0x1d8c3db4b478b82 0x2d2612387b78b7a))))) (q (q (q (q (w 0x16e62dc85b712e1 0x2b7a5a5c6430d31 0x10bc2504b4d82a2 0x2d463138668969f) (w 0x2d4e1c686d30be5 0x2d560ac850b09bd 0xd823e0c0e90f81 0x2d660a88b57857a)) (q (w 0x110a5adc4010b55 0x14941d24a3f947e 0x11245884b5d8a46 0x34c3664b118c7a) (w 0x296623b8a5896bf 0x16f25b0c4a91505 0xbfc1b045bd8f6a 0x2d8e15783948f6b))) (q (q (w 0x17e25b2c3af0ac1 0x17ea5b3c3cf0796 0x6f25b4c5fd07a6 0x17744734b6b86f6) (w 0x2db62a38afe91cf 0x17745b7c5470b55 0x198417b863296e3 0x18f4224861e96e7)) (q (w 0x2dce5b9865a96eb 0x11125bbc63f0c41 0x2de6244848d019e 0x1d7e3af878d0a2d) (w 0x1e362e183e30b55 0x16fa4a8c5d712a1 0x15ac2f685f307f2 0x2dee36787b28b7f)))) (q (q (q (w 0x14e25bec5310a9d 0x2e061c48b7f92be 0x13ea59bcb370f3d 0x13f25c1c17707ce) (w 0x158a5c2c17707ce 0x14e25c3c567079e 0x2b6c3284ae195c2 0x2e261b6897495b7)) (q (w 0x17e25c5c5150a71 0x249c50e4b8d882a 0x2c4a493c5d70b82 0x2e3e2a38b6f0802) (w 0x12925c8c6190d35 0xec42524b938766 0x2d9e5b3849e972b 0x25425cbc6f90349))) (q (q (w 0x2d9c5ccc3d107ae 0x29225b3c5d70b82 0xb643104b9b87ce 0x185c34d4b9d8c7e) (w 0x2e860b78362973f 0x3cc0754ba38466 0x2e7e5cf8b12974b 0x2e9e27d80e708ad)) (q (w 0x1a425d4c36f11a9 0x8a41b14bab8cae 0x16de2db85ec975b 0x184a5d7c0ff169d) (w 0x2ece15e8bb1885e 0xc625dac67711f5 0x286c4804bb785be 0x147c28d83a49773)))))))) (q (q (q (q (q (q (q (w 0x1c1438c821c9777 0x2ef61658612843b 0x158c2b0802f03dd 0x2f062548668977f) (w 0xf8c1d24bc39506 0x10f4086848e978b 0x2f1e2c483a4891f 0x2f2626284c10749)) (q (w 0x2bb25b2c58316c9 0xe92576c561079a 0x193a5e5c4cd0996 0x101c4234bcd85fe) (w 0x1624336484788ee 0x2f463278668979f 0x1a7a5d3cba709ed 0x171c1d24bd38b92))) (q (q (w 0x2f5e1b7838897ab 0xe2a5ecc16d09f1 0x19143334bdb86de 0x2aa61f18aa897bb) (w 0x1a7a5efc6450d39 0x14c43544be18b8e 0xd8c07282e697c7 0x2f9e2cd8be586be)) (q (w 0x128a5f4c5dd0a91 0x19a418f84730aba 0x128a5f5c1230cda 0xb441b04bed885e) (w 0x2fc60a88b3497df 0x7125f9c0430299 0x12542b04bf58c8a 0x2fe631d866897ef)))) (q (q (q (w 0xd7a4b1c9630d21 0x2ff616f8bfb8452 0x6925ffc99b15e1 0x100c27b4c01820a) (w 0x14745784c03881a 0x14c46018bc8980b 0x101c1d24c03889a 0x302616f8360980f)) (q (w 0x302e31d82d90c45 0x300e5e48c031809 0x1a6a602c081016d 0x173c34d4c0d8c6e) (w 0x187c5908620981f 0x304616f8adc9643 0x304e2a385dd16c9 0xe9260ac2110b21))) (q (q (w 0x190c3344c178b86 0x1cac3b683e09833 0x185417986348edb 0x172434d460f8c1e) (w 0x171415385fc9837 0x266c5a583a4983b 0x69c0aa898c9697 0x30863cd85f0983f)) (q (w 0x2812611cbbb09f5 0x26a2120c24100a6 0x1f6c29c49a98c52 0xe761ce87688fb7) (w 0x1b3a612c3a10a51 0x69a613c28b051a 0x182c1874c2982a2 0x30b608a81a89857))))) (q (q (q (q (w 0xe4a617c2ed0e51 0x1f4c3184c318362 0x136c0d24c338ec6 0x100452644db8916) (w 0xbec2328c32986b 0x30de0bb8a5688cb 0x30e622881250941 0x112461dc6390c3d)) (q (w 0x1a4c232868c987b 0x2e6452c83a488cb 0x236c3cf4a598b82 0x2a562c08a9491b7) (w 0x1f4a61fc2e306cd 0x12bc29e47d38ec6 0x2f662298bd89883 0x14f2621c46f08b1))) (q (q (w 0x17ac1c64b039606 0x1d3c622c53d0cc2 0x1fcc47d895d11c2 0x1e6c2f94c47925e) (w 0x312620f852d0f37 0x25ea625c4390915 0x24f41b04c4d8c52 0x41c21c8aaa989f)) (q (w 0x314e322866898a3 0x1a7262ac105151d 0x18fc34d4c578c7e 0x316e36b835898b3) (w 0x193a62ec7390621 0x31863338c5f88f2 0x318e20f8c210a59 0x2123cdc79b0a79)))) (q (q (q (w 0x56c26f4c65880a 0x319e2b485f282b7 0x2d443484c6993da 0x24462a3891096a3) (w 0x31ae01580e30015 0x31b63638717043d 0x2b2a637c23306c5 0x14544ba4acb8a2a)) (q (w 0xce44344c7186fa 0x31d6117836698e7 0x2586283896117b5 0x21a263bc5470b65) (w 0x1b940774c79897a 0x19cc42c40ef8d7e 0x31f6118827498f7 0xa8463e4c7f812e))) (q (q (w 0xce45c04c81812e 0x5843664b81897a 0xddc1c44c8382ba 0xbdc3484c858666) (w 0x1b1a17bc3770712 0x2be2643c27d0502 0x58c3654af98cf2 0xcc41c44c8982be)) (q (w 0xa040de4c8b86d2 0x5cc1b14c8d84fa 0x11e4237861e991f 0x324e04c82769923) (w 0x16ca64ac22f06c5 0x151c6484c978a92 0x326e14a82749933 0x2a9a64ec99f1639)))))) (q (q (q (q (q (w 0x41c4e54c9f80b6 0x32860ef85629397 0xd7a58fc46f163d 0x100c1f44ca385b2) (w 0x2dca652c5b30b5a 0x19cc5d447d38fa6 0x2ea6154839696e7 0xd82653c2a30729)) (q (w 0x1af44974ca985c6 0xa1c2b58b289957 0x66c06c819e9653 0x84c1ed8aa2995b) (w 0x8340fa4caf8182 0x2dbc2a38b3e9963 0x2dbe1eb83a4967f 0x151c2ee8c9915da))) (q (q (w 0xb6431d86209967 0x32de0ef8270996b 0x32e61b180e506bd 0x69a65dc7930a71) (w 0x266c27c4cbd82b2 0x33060e38266997f 0x3302335c6270cd5 0xbfc1734cc39332)) (q (w 0x331e2da85f0998b 0x332624f8c6b0949 0x159c2b481c70d81 0xa544f14ccb8ac2) (w 0x26641324ccd837e 0x1c9e3938266999f 0x2a4bfc97f0719 0x11c46034cd181c2)))) (q (q (q (w 0xb92603c4ff09f6 0x334e312861f05fe 0x129c25083cd076d 0x189266bc44f19ab) (w 0xbfc3124cd9889a 0x281266dc44d0c3e 0xb943124cdd8476 0x14fa66dc44d19b6)) (q (w 0x7a418f453f897a 0x25fe194897e99bf 0x15842b3820d03dd 0x1752671c3af19c3) (w 0x2ac42d54ce5881a 0x148441a4ab18b66 0x33a6011814c99cf 0x1552675c5910ccd))) (q (q (w 0xba418d4ced874e 0xc7c0f981c119df 0x33ce206852899e3 0xae267ac69d0d36) (w 0x5fc1318313042e 0xcbc29f42b991d6 0x33de38b86c68a7f 0x184a1cec39d0755)) (q (w 0x26641314cf98f92 0x33f6163830c99f7 0x2c6267fc2ff0d35 0x24341314b19850e) (w 0x34061528390921b 0x340e1eb83cf0949 0x1e2586c5a31619 0x16c203cc6c50dba))))) (q (q (q (q (w 0x1b761f184fb081a 0x341601380290acd 0x13ea683c6290cb9 0x3426587845708e2) (w 0x342e10c821b1409 0x115a686c4b311e5 0x112c65f4d0f88e2 0xc8c5024d11874a)) (q (w 0x305e4f58c169a27 0x76268ac55d03e5 0x199a0ecc6c30e26 0x171c34d471396de) (w 0x345e272869c96df 0x1c4a68cc3d70ccd 0x19a4648863716de 0x100c2d94b6f8c6e))) (q (q (w 0x12445904d1b8b5a 0x187c2d383e30d52 0xa1c4fb4d1d9922 0x22544fbc87f0d76) (w 0x201a68fc0bb0112 0x22544fb8d21811e 0x16d420888491a3e 0x32441d285690b56)) (q (w 0xf5c2c882110426 0x2c8426481b693ef 0x2ec05f84fb0106 0x2246908c9114de) (w 0x14543388a8294df 0x226c448883514b6 0x1de44484d1f8952 0x253442d4d239136)))) (q (q (q (w 0x244c1328287103a 0x296c29c879f1332 0x349e08289e49a4b 0x20c20985011a49) (w 0x12a42648a491a3e 0x34a6143887e9a4b 0x14e43cf899904ca 0x2c8427d850114b6)) (q (w 0x84453784a91a4a 0xf5c1d285910426 0x107c4034d259922 0x23ac3dd8a5b0be6) (w 0x15a469287ff04ca 0x84c108884914de 0x32441eb83a50b22 0x22ac52488a09a4b))) (q (q (w 0x1fd41898671022a 0x9a439089770da2 0x22cc45f81d10d62 0x29bc6928865110e) (w 0xe9431082bd1092 0x164410882131922 0x27dc353859b07ae 0x8bc1ae83911a3a)) (q (w 0x32441d28b6f042e 0x16440e082e50422 0x188430f80e907ae 0x2dbc36e8d2293ef) (w 0xe9468d86a70952 0x348a36ecc9107ae 0x2782537cb6f0952 0x223c0e88287022a))))))) (q (q (q (q (q (q (w 0x347642e889310fe 0x2284692c11514e1 0x2ec0448d1d10ca 0x4542454d2b8372) (w 0x104469588489a5b 0xf8c22681730b62 0xb94254842f14de 0x188430f80e90382)) (q (w 0x29be0a88d1b0bbe 0x3046908d1d1129 0xf8c2d884111092 0x29bc68d85df1642) (w 0x8444fb86dd0722 0x32441d285910426 0x113469146dd87ae 0x187c2548b6f0dba))) (q (q (w 0x27de28384de8dbb 0x199a537ca3b1091 0x297467046dd8dba 0x17ba68ec235000a) (w 0x20d2695c79913da 0x20f2697c86f02ae 0x2e2a698c87702ae 0x1ae444d88351a56)) (q (w 0x34ac69289c69a57 0x9ec42e85691a5e 0x2c68281eb04ee 0xbf40ce8d1d0462) (w 0x172c2c281c505b2 0x16cc57685b50822 0x13cc2728b71167e 0x17742488b2109e2)))) (q (q (q (w 0x10bc5b7854b15d2 0x12a4310861f01d2 0x102421349c79922 0x124459084f10b56) (w 0xf44648861f0d4e 0x7041ae82e4967f 0x10242c88c070b62 0x3a4213866707c6)) (q (w 0x2cfc310861f07a2 0x347a59fc9c70dba 0x67433382110722 0xd7411481c501f6) (w 0x18840748b6f196a 0x102c203861f0992 0x109c20483ff0b62 0xf446488b3f1642))) (q (q (w 0x33aa59fc9c70dba 0xf4459f82e50382 0x187c07489c70dba 0x1e3438946dd8c42) (w 0x153c2eb84911642 0x1b7630f8c910dba 0x1c4e2eb85c50b59 0x17ba4e3c115151d)) (q (w 0x244c0d34a8f9a52 0x19a2603c7c5167f 0x28dc35246dd8dba 0x9e251bc67306de) (w 0x1a7a675c5df0462 0x7d268ec5b50a02 0x347e13a826f0bc2 0x9d4138806b1681))))) (q (q (q (q (w 0x34961b18cb91683 0x11c422c4d2b8442 0x11f43264d3389da 0x34de34f8d358d36) (w 0xc8269cc2530b59 0x9c269dc1e7023e 0x1f6c32f4d3d8bb6 0x34fe07484fe8fb7)) (q (w 0x159a6a0cb870769 0x151c2b14d438a8e 0x172469a8bd29a8b 0x28f651e864c9a6b) (w 0x33326a3c22504f1 0x17242d64ccd8bb6 0x352e2ef82251a93 0x192a6a6c22106c5))) (q (q (w 0x107c44a464b947a 0x141c2848842947b 0x210425e88169a9f 0x22bc25e88229aa3) (w 0x355620f88ee9aa7 0x17ea6abc5091061 0x114466a4d598b82 0x35762ef8ca49ab7)) (q (w 0x22c26afc5dd0ac9 0x35866a788390a2a 0x2042520ca41112d 0x312a408c8150c52) (w 0x102c043477f8efe 0x29226b1c0b7017e 0x8bc6ae4d6580de 0x359e2ef89149abb)))) (q (q (q (w 0x2cb26b4c22f0b65 0x8bc65c4b2d8c4e 0x128456781289ad7 0x34140f582769adb) (w 0x324e0ee8c929adf 0xa640ee809904dd 0xf4c2fa842684df 0xac13b45f58812)) (q (w 0x35ce3538d71804a 0x35d618f831919a2 0x2d74203899b0a51 0x8943894d7788fa) (w 0x19a41eb8af49af3 0x2bd43364d7b8cce 0x35ec32784790742 0xbd41f987b89afb))) (q (q (w 0x1a342f6823f0402 0x17b635685ef0d1e 0x1ee61f3817109f5 0x10ae215839f0859) (w 0xd82216c3a30851 0x35fe17f8a7f00e2 0x1a9c127825304e1 0x360e2b585ee9b03)) (q (w 0x18642a44d85850e 0x36262e0869e9b0f 0x1a7a51cc5d91471 0x17ea6bbc69b1aee) (w 0x17f26c5c57d0bb2 0x175c5b44d8d8bae 0x364603981789b1f 0x1a6a0adc67902b5)))))) (q (q (q (q (q (w 0x1af45414d938c8a 0x365e24b831e9b2b 0xe926ccc5c10d35 0x5cc27c4d9b884a) (w 0xf5c1e688e69b3b 0x368633987f49b3f 0xe923f1c4b30fc5 0xe922bfc5c30afe)) (q (w 0x1cc0c04da38b06 0x1abc35a88c49b4b 0x1af41948b249b4f 0x12bc258882a9b53) (w 0x36b625e88209b57 0xbfc30d80e905d1 0x36ac6d688a49b5f 0x207c258888e914b))) (q (q (w 0x36c617f83189b57 0x36ce24f83cf1591 0xe426dac5df0d51 0x1b41384db78522) (w 0xc6407082e880db 0x4840a64db9863e 0x1b413b4dbb807a 0x36f6208808480db)) (q (w 0x19b43338479182d 0x8441068276982f 0x127c1e7866c9b7f 0x12a433688a49b83) (w 0x140427c8d609b87 0x371e1178a7e9b8b 0x140451aca350be1 0xaac15281c49b93)))) (q (q (q (w 0x373603480869b97 0xe926e7c157105d 0xaa40e246478c8e 0x3dc0a74dd18546) (w 0xaf431383029ba7 0x62c1ab869101da 0xdcc37987431342 0x24436640ed8ce6)) (q (w 0x2f2c6e94dd58eca 0xe7c1d184ce9baf 0x376e2498b1e9bb3 0x3192699c0e71a65) (w 0x14c44b94c6580d2 0x1e362eb878c92e7 0x2bf24dcc5df1371 0x12bc6d64afd8bb2))) (q (q (w 0x2a562ec8a949b5b 0x2f6a28cc63d0a31 0x1aac4d44bdb8d62 0x32de2f08cb69353) (w 0x2c426acc5d71ab1 0x1aac6424b118986 0x34d60e18d34990b 0xe226c2c6b31b09)) (q (w 0x13146e04ddd8d7a 0x2b663598ad89b83 0x2faa540c6ab1501 0x1ac44b14beb8982) (w 0x2e0635a8b8092c7 0xbda631c6b918c5 0x1ae454742f78d62 0x2c0e35a8b02951f))))) (q (q (q (q (w 0x2caa3cec6ab0f39 0x1404f4b2b8d6e 0x1c097409d813a 0x1ae42b6409f825a) (w 0x4be2918b10825b 0x2f822b6c67116a9 0x1aec58c4b118a3a 0x2a063378a809633)) (q (w 0x25825aac5dd171d 0x177448849618d7a 0x2dce3588b729223 0x2ca251bc6b1146d) (w 0x1acc2df4b298d76 0x27e0d9809e8b7f 0x25636286df0129 0x1b7e3f686510c41))) (q (q (w 0x5e6002800702f1 0x1d8a4e7c5e1139d 0x140427c4435886a 0x239c2a38aea971f) (w 0x377e123897095d7 0x12926f0c3ff07d1 0x9418f4de3876e 0x379e0f48d7a9bcb)) (q (w 0xc7a6f4ca3d101d 0x2e1c2ca4deb9bce 0x15ac4624ded8ac6 0x1d411a4def9172) (w 0x15e26f8c5ad0b56 0xea421d457996f6 0x2dee0f48cea8877 0x37ce2d68d1b0ba9)))) (q (q (q (w 0x37d645a856b1181 0x12826a0cd410acd 0x37c0bd4df788e6 0x37ee06f81289bf3) (w 0x1a426fec2251a79 0x1324b7c56d12de 0x10440434dff87b6 0x33362e28ccc9c03)) (q (w 0x6d2701c0df06c1 0xaac1c84e0582e6 0x3826091831a9c0f 0x1a7a705c59f0bf5) (w 0x192c6074e0d8b9e 0x93c1af464b8b9e 0x30441048bb69c1f 0x384e16881c49c23))) (q (q (w 0x22ea70ac4730c9d 0x1d2a70bc8bf0c52 0xa5c1c8474b8e12 0xd8c039817a9c33) (w 0x15ac32e4e1b9972 0x5d469f83609c3b 0x8bc2ef8d249a7f 0x3886226861e9c3f)) (q (w 0x1b32711c44d159d 0x1b32712c15502a6 0x5cc27d4e278206 0x38ae20f853a9c53) (w 0x5ea716c5490b59 0xf9c5874e2f935e 0x94c1258e2c961f 0x2fa42d84e3183da))))))))) (q (q (q (q (q (q (q (q (w 0xaa47094be98b5e 0xb7c1af4e338546 0x2edc015831a9c6b 0x384c18d4e3785be) (w 0x38ee01581e11c73 0x1a7271ecc270ec9 0x293271fc74d1a66 0x293625084a7079a)) (q (w 0x386a720c3cd09a1 0x11dc3344e4389de 0x2fa2723c6431c8b 0x47c0a54e499c86) (w 0x37960138de49c97 0x39361e983d10cd9 0x193a727c42b0825 0x9e2728c2df05a2))) (q (q (w 0x177c2d94e5383ce 0x34e669c8df29cab 0xc6272bc1250635 0x10bc5c74e5983d2) (w 0xc7c0f18e12971f 0x125c0954e5b8636 0x824336831f0282 0xe441c98e130422)) (q (w 0x1fa44d44e5d86c2 0x1a4272fc6ab0cde 0x1f9c596c4df165a 0x19c449788fb0f16) (w 0x3186630866c9cc3 0x49c18f4e638b16 0x399e14b8cb69ccb 0x2ce2734c1751681)))) (q (q (q (w 0x399a59cc67111f6 0x4243604e67845e 0xc3a360c32f0966 0x11cc5674e6b858e) (w 0x2922736cc5f0c9e 0x35ba03ac07100ea 0x12ac4b84d6f8d4e 0xfec12282050792)) (q (w 0xe2c1c68b1d0a76 0x1d3c3c980a70152 0x1af437f88c90dc2 0x9160ed831e8153) (w 0x10a21e4c5311121 0xfee2fd85ff0b9a 0x1b8644981d110b9 0x39be155858b1ab1))) (q (q (w 0xe942e68d770bf9 0xb4c18c4e718c86 0xc7c08f81b49ce7 0x39de0ab88389ceb) (w 0x366273cc1a71272 0xe441528e6f17ea 0x284e2eb8a1297eb 0xe92737c6370ccd)) (q (w 0x59473b4e7b8846 0x45408288209cef 0x1ad425e8a829043 0x66403280849cfb) (w 0x1ad44824e7f833e 0x3a0e0ac88309d03 0x3a1640d810710e1 0x208440c810710bd))))) (q (q (q (q (w 0x74408288249043 0x994498893890bf 0x26c64d882649d0f 0x41404781d113c1) (w 0x3a2640d880310ea 0x22da67dccfb0d49 0x13e2745c86903a2 0x14c42268a77149a)) (q (w 0x36863568da09d1b 0x3372747c1150621 0x3a46133826300b2 0x1542749c11f19a1) (w 0x2952301c65d0c06 0x197449f85510c4e 0x295647086d10f52 0x15246a4c2291a91))) (q (q (w 0x1cd639a85509d2b 0x16ba74bc2870715 0xca41c44e9987c6 0x3a7671d831e9d37) (w 0x175274fc2c50625 0x4840054ea18822 0x380c0054ea3823a 0x3a9e3c4856c9d4b)) (q (w 0x3aa6142808f13b5 0x2f02397c72f0fa9 0x1a4429c8bc18c4e 0x29143ff88869d57) (w 0x2e410782b28fff 0xcac59242b3817a 0x142c358896e948b 0x188a285c37d0ce2)))) (q (q (q (w 0x289c58c496f85be 0x8bc43d4a278652 0x23240d24ead8cf2 0x3ac604781a69d5f) (w 0x14343b14eb382ca 0x27be1bb89ee9d6b 0x16da75bc11f1d39 0x12e43b145b7882e)) (q (w 0x14343b24eb9896a 0xf9c2d94ebb8a22 0x1b7c6bf8c6a9d7b 0xb7c53d8921176e) (w 0x144475a4c6b94be 0x7b408f831e9d6b 0x3b0600c81d69d7f 0x37b2749c3e71d25))) (q (q (w 0x2a761c5631b7e 0x5ac0054ec587ce 0x3b265c383a49d8f 0x692765c1d10aa1) (w 0x1a0c29d4ecd81fe 0x25743aa89ed0be2 0xcdc2dc4ecf8eae 0x31f65078c7c9da3)) (q (w 0x2e1c2b38d050769 0x3b4e283853a876b 0x2a0a76ac6cd1d75 0x280447d87e71756) (w 0x7442bb4a0191f6 0x2eae0b086be8aef 0x1f5a76bc57d0ccd 0x3b661b786b10ce6)))))) (q (q (q (q (q (w 0x20da2dec7050b79 0x316c352470582ae 0x3b6e1f6876498b7 0x115274cc5c31d31) (w 0x7d276ec6250fda 0x270c5964edf8412 0x22413b4b2d9342 0x3b8e2ed86a89dc3)) (q (w 0x3b4a772c3c30ed9 0x1afa769c6ad083e 0x29941d24ee78222 0x2a6421184251796) (w 0x2a661e1875c94cb 0x14c23680c50026 0x14e429d869107ee 0x6340c581a7034a))) (q (q (w 0x1bd436a895d0fce 0x14541ab87450e82 0x1abc339837302ae 0x5942838b969dd3) (w 0x167c2b14eeb8d5e 0x1a7c5b48b5c9ddb 0x347429d4eef8b9e 0x1d5c4f6895d0be2)) (q (w 0x105c71e4d1d8eaa 0x3bce2808d889de3 0x32c277acb691335 0x23240d34cb1804e) (w 0x1d3c4648c009def 0x6941a788fa9df3 0xd245664efb9192 0xd0c5294efd8682)))) (q (q (q (w 0x3bf40d28b350dfa 0x3bf677d874e94a7 0x18d277fc6bd11a9 0x1c44363463588c2) (w 0x3c065e5866c8e23 0x3c162e68f038b16 0x9ce10b85df04e5 0x6625d8c6271761)) (q (w 0x19dc3d54f0781e6 0x3c2631b869c8f57 0x15ea785c28716e5 0xf062a885550782) (w 0x17f44f5840d0749 0xc2e18581a88aab 0x72619681c90619 0xcb613481a10625))) (q (q (w 0x1b1c2bdc15d1755 0x3b9e0858ee69757 0x1e943d985450781 0x3c3e35e87d69e1b) (w 0x1852788c54716dd 0x1f542a186110c6a 0x1b1c367870b0c6b 0x39ee28c8e7a9e27)) (q (w 0x99a78ac5fd16d2 0x2443654f1784f6 0x3c6e0de8f198126 0x18d278ec0e905c9) (w 0x17046c646358f4a 0x151c31e8ec89e3f 0x11dc2aa4ec98bba 0x3c8649882648aab))))) (q (q (q (q (w 0x19cc28381651659 0x3c962a38d409e47 0x3c8a793ceb51919 0x260633981651302) (w 0x16ba791c2250b5d 0x2f1a794c24b04a6 0x17462fe85ff0ba2 0xc7a5e3c4231b35)) (q (w 0x3fc4758d9b9982 0x3cae1c589590e9e 0x30ba796c2d50635 0x30be1ac835501a2) (w 0xc640368d7119a1 0x35f26b8c1e919be 0x35d2797cd7b05fe 0x2da46bb4d7580da))) (q (q (w 0x3cce08d800a9e63 0x26ac73783d71829 0x3c241eb8b5c982b 0x19a279ac9ab1cde) (w 0x2f74322859107ae 0x3cde2808a1c97bb 0x3b2279cc0ff0295 0x16d45784ec98b8e)) (q (w 0x15a44ba85ef0a02 0x1af44d58e6f0952 0x160c266866c9e77 0x3cfe0ed8db89e7b) (w 0x6a40e380ff063d 0x2e9a7a1c2691e83 0x17ea5d3c6430b32 0x92403c4c17982e)))) (q (q (q (w 0x40408183fd00aa 0x2a7c0c683590d26 0x244c37b86d71342 0xdcc339879f0f2a) (w 0xa7c56e405582ae 0xcac41740798afa 0xff633788ac8493 0x22ba3f0c7e1059d)) (q (w 0x197a7a2c8c50a0e 0x3d1e3ec83890d12 0x14ca7a4c0210295 0x30b442e4f4b890a) (w 0x3d3e3cf89131e9b 0xcac61685690fc9 0x28f443f885d0bfe 0x296c7a7853d082a))) (q (q (w 0x6723f2c8990112 0x12bc44c4dbd9b7a 0x1f9650c87e51e9f 0x992508c2851421) (w 0x23246164a199236 0x284443f4f518e9e 0x296c42e8d211ea2 0x1f944248f539132)) (q (w 0x2b7c5af8d2c8fcb 0x10743b2808b011a 0x14e429e84690a22 0x1df4470895d0cbe) (w 0x1d4c3ab8f511192 0x2d7e195838d0e9e 0x21fa7a8c8f90a79 0x226c13d885d16be))))))) (q (q (q (q (q (q (w 0x3d5664481bc96bf 0x3d525afcb5f1131 0x2b7c17b832706f6 0x244c4d0838d0716) (w 0x19c43cf87950eb2 0x1f947a78b5e85ef 0x71c13047e594b6 0x3fc1b1831f042e)) (q (w 0x244c0d381a902a2 0x19fc3524b5f9332 0x2a7aac5690cb6 0x79c1b18f57845a) (w 0x3d660b989e91aea 0x105451e8f550bfd 0x1e7c3ef85390a7a 0x3d64424828516be))) (q (q (w 0x9d40f38f569eab 0x224690884904ee 0x21fc4f48f4b1eaa 0x3d5652d889b1132) (w 0x2c5d0c22d1741 0x3d6e49289e91eb3 0x2adc18f8e310561 0x2daa718ce37023e)) (q (w 0xe341c58c85066e 0x1444c688c90e9e 0x3aec75a8e310016 0x141c13d89e9115e) (w 0x38c6125836296d7 0x19bc4f24f5d8562 0x2edc18f889701fe 0x2dac0b98f5d0412)))) (q (q (q (w 0x1e7c29c853d083a 0x212413d808f16be 0x226c52d8f551eb6 0x1f947a78b6b90fe) (w 0x1a2429c47e58372 0x1e4c7aac65f0712 0x1bf446488e10e9e 0x1d3c3ec8f549eb7)) (q (w 0x3d5639b817f12ba 0x45456f8b59061d 0x20041958f5b1eaa 0x12bc402881514b6) (w 0x1f963f2880696b3 0x6725accb591025 0x14e27aec363049a 0x25c0054f5f9e9e))) (q (q (w 0x8bc13a8cb904de 0x6241c44f618532 0x25743a78adf0a72 0x3d8e39b817f0daa) (w 0x5d461f8e5f10cd 0x20bc005851506fa 0x30a41b14e5f8656 0x25c2998e5f1eb6)) (q (w 0x88413a80890132 0x31d272fca5b0526 0x4341204f6585b2 0x69c0d2818d0226) (w 0x26a44338f6502a2 0x1e5448986f71342 0xdf463885390f3e 0xcac19b882f0a2a))))) (q (q (q (q (w 0x219a120c2eb095e 0x20bc1be8f65189a 0x2240e38d668def 0x3d6c37b8c2d1d1e) (w 0x20bc5a684af1eaa 0x7141208f5b1596 0x12bc52d84851cbe 0x2264120cf611136)) (q (w 0x5a237bc7e5035a 0x1de4377c6c50dde 0x6940e7809101a2 0x2b2c747830f0352) (w 0xcac08a8f5b1eaa 0x226c0e7c4af10ba 0x54c78c4b4d867e 0x32344898c2d15be))) (q (q (w 0x2b2c29c83230f3e 0x2262626c51518e2 0x21fc37b8849169a 0xd7413a46f794b6) (w 0x69c07f80890636 0x14ca5a6c151034a 0x384c1af4e5f82ee 0x9e413a81db0526)) (q (w 0x27a4005822d012e 0x3fc55e4f61924a 0x3d96637800a957b 0x8cc0054f67956e) (w 0xb7c71b83671ed3 0x3db61148e129ed7 0x6a4498c93104d1 0x71c07f82171edf)))) (q (q (q (w 0x3dc618c831b06ce 0x24404981531409 0xc6c07f81a9034a 0x14cc749831e9ee7) (w 0x2fa44f185fb0ab6 0x384c2e282290e26 0x27a416f88bb1ece 0x3232749c4851ee6)) (q (w 0x244049810d0d96 0x3a4c0a881a7034a 0x1e5448989a11352 0xa0413e83330f3e) (w 0x2b2c29c827b050e 0x20d428a837d18e2 0x12bc7b0884914b6 0x3dce12783629d27))) (q (q (w 0xc7c70981ed13c6 0x226a7bac11f156e 0x47c7b44e939d26 0x3dde4f4831b06ce) (w 0x9ec1438f751179 0x23047bb8f6513a6 0x3d8442489e91ed6 0x6b474988c51082)) (q (w 0x1bec3388b2c93a7 0x3fc0bb81a5115e 0xb7c71b831b0016 0x2c9c05d4b2d82a2) (w 0x105403580650e9e 0x6945cb800b1192 0x54407f813f023e 0x7b427a8c96827f)))))) (q (q (q (q (q (w 0x15b2593c00b02f6 0x5dc45784391526 0xc6c18f835d164e 0x2cb4460866f027e) (w 0x210428a837d13a6 0x6b452d8e93118a 0x19bc541413f93d2 0x274e28a82df1112)) (q (w 0x274c18d8abd06c1 0x12bc29c879f1226 0x222c44688330a2a 0x4fe52d86f7027e) (w 0x3ba37bc7e5035a 0x62c317862d00a6 0x1bcc1be8963031a 0x1dea029ca910ea2))) (q (q (w 0x34c22281690de2 0x1a443138bc281df 0x1bec4d08eaa82d3 0x32aa222c8c90f26) (w 0x1fa40b4462d8daa 0x1bc606886ee82d3 0x21223f2c22f1091 0x2240e3825d04ee)) (q (w 0x3443f0496384f6 0x21141428a068fc3 0x85c400822f1092 0x274e69087e4908b) (w 0x1f92422c845185a 0x14f41de8eb5191a 0xc8c08a8539091a 0x1eda55ec38b0712)))) (q (q (q (w 0x14ec12185e907ea 0x162c2ff46958d2a 0x2af420a82711486 0x2af61c5827b0a7a) (w 0x19b42c589b71485 0x71c13d8abd0952 0x1d3c3c983130716 0x1bf446486d1130e)) (q (w 0x28c44244abd822a 0x211461680891a42 0x211615e81c5157a 0x28c61b0885d175a) (w 0x132c55ec45709f9 0x674456866918ca 0x3dc16c82ff05ae 0x17bc6f44b278386))) (q (q (w 0x12a433685690b16 0xc3c29d8539070a 0x232436889ed0f26 0x30b4596c6fd0dfe) (w 0x7125e1c85d022a 0xd8c4e98bc30452 0x2c9c51886870d0a 0xaf424286710cde)) (q (w 0xe145664b2786c2 0x4544f24c97822a 0xd8c0d689d31bd3 0x32ee2548cba9d27) (w 0x6b45938a5b1d25 0x1f92593ca5b0dee 0xcec47d874f13ea 0x4cc0fc87090e7e))))) (q (q (q (q (w 0x333c352433b8ca6 0x1cfe593885c8e13 0x21240e8828504cd 0x151c4e9822f1152) (w 0x2c9e4058edd06be 0x211434386851659 0x211615e8115038a 0x9ec1428b411091)) (q (w 0x12ac20c8764965b 0x1a1c29c853b095a 0x8dc3678b2d0716 0xc3c42281fd0646) (w 0x2c9c15e835d0626 0x19c4337880b115a 0x1b440b9816b090a 0x1e4c3a786ff12ee))) (q (q (w 0x54456f86fd1192 0xfd43464845822a 0x12ac75d87650a76 0x211459a4e93895a) (w 0x2fc2422c11502a2 0xb645934eab822a 0x3aac338866f115a 0x2b7c37f8977108a)) (q (w 0x5ac0a881ad090a 0x10c43db484582e6 0x270c4d084df0d1a 0x1bec20c841d083e) (w 0x19c428381a5172e 0x2c9c1bd8444964f 0x2c9e3388507034a 0x296c39f884510b9)))) (q (q (q (w 0x27bc749473f8dee 0x67412681c4908b 0x1d2c1bf4eab86c6 0x18642c58df286ff) (w 0x29c23a5c6690cda 0x1cfc44d44d589aa 0x34845af86a48e7f 0x24943378b2d1092)) (q (w 0xb7c4f4800b115a 0x30cc5934b2d86ba 0x10e424384ad0832 0x137c29c853b0862) (w 0x11144e1879306ee 0x141c32986fb1192 0xa5470944318ce2 0x2d3466f81db1e5e))) (q (q (w 0x23c07f8849063e 0xb7c0a881a7034a 0x5442188b2c964f 0x10c652d8807164e) (w 0xc6c596c11f0015 0x6b40b781730862 0x3d74709443193d2 0x5040a1831f041a)) (q (w 0x3aaa5a6c6690cce 0x19c0ce4eab956e 0x3e4755800b06c6 0x27a41688b4d1ca2) (w 0x1bdc2188b4d86c2 0x10e454244318e7e 0x2c9c33a87029d57 0x47c71b831b1186)))))))) (q (q (q (q (q (q (q (w 0x5bc0b9800b1162 0x23c4ac4b2793d2 0x20545938b4c9dbb 0x296c0d6873f0862) (w 0x151c68d44318dee 0x145408a882e8e7f 0x2d365418b27966a 0x2f2c7aec5cb0b5d)) (q (w 0x3d9630c85b29ec3 0xd740e28f610cd2 0x3d8607282e709ea 0x32323a5c1bf0e95) (w 0x28a41c58f6b8646 0x1434343882f0ec6 0x123429c83bd0a2a 0x23244c3874f0f26))) (q (q (w 0x3dd60d28a9d0dfa 0x16bc14385c310c9 0x3dd408a882f18e2 0x12a45e583eb169a) (w 0x3d8413788490e96 0x13d41ae82bd02a2 0xb9c49e80e505ce 0x19bc44b426f81ca)) (q (w 0x2d362548b4c8e97 0xb6417f86690e96 0x3940a8817b04de 0x6e452d84851cbe) (w 0x259a137c6f70862 0x218421c850b1782 0x111456f882f10ce 0xff633883fc8a17)))) (q (q (q (w 0x2d340a5450b8a16 0x259e11481c50086 0x313402184a90295 0x8bc1148849038a) (w 0x2f06338883910c2 0x259a59dc4391675 0x5ec06f80d91782 0x20d24b3c07102a2)) (q (w 0x45459a4bc186fa 0x3dd61be81689ec3 0x3dde5938f61105e 0xdf43428a8f1079) (w 0x3dee34a838a9ef3 0x162c6b988491ef2 0x19b40a585690422 0x14e425484ad0956))) (q (q (w 0x26844f6874f0f26 0x2b7c37d86ff1192 0xdc11481c510ba 0x3df628a88349ef3) (w 0x18e407e8f771ef2 0x3de6311800b0c4e 0x3dda7bfc58b182d 0x13cc0ba8f790e96)) (q (w 0x296c1af807112ce 0x19bc59d496782a2 0x20bc41f883915be 0x39c605850b06fa) (w 0x35841af807102f6 0xc0479c450b82a2 0x2d342228669034a 0x20bc005837d006e))))) (q (q (q (q (w 0x302c3a58b271ec2 0x142c0bb84f302ea 0x1bdc52d826f12ce 0x9be21881b902a2) (w 0x226a285c0430295 0x121c2b6426f84de 0x1d3c4648787034a 0x20bc4308acb1522)) (q (w 0x20e4338892e92cf 0x232436a874f1522 0x3a4a4b3c96715be 0x2684222837b0d9e) (w 0x12a433486270df6 0x2c9e46487930a72 0x19c441c837d1ef5 0x12ac3348627164e))) (q (q (w 0x1e4c29c84a9095a 0xc9c19189a10e9e 0x2b7c4b386fb1192 0x21224b3cd6114b6) (w 0x1afc78c800d1eae 0xdec1bb86c7037a 0x7140b481f91bd2 0xb6417183630452)) (q (w 0x10bc2548ae0964f 0x2cee31d8c0b0cd2 0x20e40b1815f164d 0xc8c3634b2786c2) (w 0x2c9e7ba8b26969b 0x163c1f5c3eb0749 0x19a4336872b0c72 0x313425484ad0956)))) (q (q (q (w 0x7141b1822f1092 0x1afc36581bd046e 0x28a400683270646 0xdf40aa81530016) (w 0x2c9c338883918de 0x2cec1b082bd05c6 0x259c6b0811514b6 0x3a4c19389ee92cf)) (q (w 0x25743f3830f0d22 0x1f3c3e687c70e72 0x19a43138b570c26 0x20e421c877f0952) (w 0x258c56947c7907e 0x12a429c89750f3e 0x4547ba87c68f9b 0x296c6b0896707fa))) (q (q (w 0x1f3e7ba88348f8f 0x12b42558c330d29 0x6341c5853907ee 0x1bcc4d0874f0f26) (w 0x2b7c5cb86fb1192 0x1a52379c37d022a 0x12b425586690c4e 0x1e4c1c585390952)) (q (w 0x1bec46489a10e9e 0x7142c78bc48d2b 0x18e430d84fd175a 0x1f341b086690cda) (w 0x20d41be8695185a 0x45459d8361057a 0x1f343a587ce8f9b 0x296c3e38f7d0f9b)))))) (q (q (q (q (q (w 0x9be37b843104de 0xdf43e3c51502d1 0x2b4e34a81a892cf 0x224a137c26f10b9) (w 0x2cee44a8b278afa 0xe94619c58f0cd9 0x9be137889a9d27 0x259e52d89671069)) (q (w 0x120400580371c95 0x392e4f486691ca2 0x22b479cc0711c69 0x38dc0054f6182f6) (w 0x2b927bbc83f1eeb 0x2fa426684cb156e 0xb441ae8e4b0016 0x1a52572c9e905be))) (q (q (w 0xc6c07f81a50a2a 0x13d47bb837d15ca 0x5440dc8f6102ee 0x19bc33889e914b6) (w 0x2eb4709496792ce 0x27a44b383611ece 0x1bdc218826f1136 0x10c61148f5c84df)) (q (w 0x31d237bc8f71859 0x9bc43f496782a2 0x2b960bb800a84df 0x87a725c2851db9) (w 0x45442e4edd8e36 0x212469089e51ec3 0xbfc70c81c49ecf 0x3dde54184a90cd2)))) (q (q (q (w 0x12a435f80d30915 0xbfc19e86690e76 0x5413b89a705d6 0x22402b81c703fa) (w 0x30b456f8313061e 0x194c15e8383022a 0x21ac28a8f76867b 0x1e0439c833d105e)) (q (w 0x36dc49786a50daa 0x6cc0d781331ece 0x3dde357889a8e77 0x145444d473b8e76) (w 0x3dee7af8f79906a 0x369c0d78f819206 0x243c7b3473b8e76 0x3dfa39dc73b0366))) (q (q (w 0x3ddc39d490f8556 0x28f651e88068e77 0x14e4254866d164e 0x7447be8b278a76) (w 0x232436887930626 0x217408a8c2d0dfa 0x28f27b3c2bd1a42 0x21727c1c53b1376)) (q (w 0x244c39c877d067a 0x3e0a19ec79f0f26 0x3d9c424833d1efa 0xcf644d86a30266) (w 0x162c10b8a7f0389 0x744336866904d2 0x14e45938a3d0952 0x23244bb87930a76))))) (q (q (q (q (w 0x348442e8c2d0dfe 0x274c58a4b27935a 0x244c42e8c2d15be 0x2c9c4248f830f3e) (w 0x6bc19e8f790d46 0xd8a19ec73b0366 0x30b456f89d302a2 0x1e7c489885d162b)) (q (w 0x1cec19e86a31ef6 0x384a19ec1b3035e 0x19b439dcd010b16 0x3d9e7188390964f) (w 0x2c9a7c1cd7f0389 0x14ec29c8a3d0952 0x384c55b8e5c964f 0x212272ec9e91ece))) (q (q (w 0x69c1c88d21134e 0x1e7c4898e5d02a2 0x1abc16881b3164e 0x2c9e44d81af1efa) (w 0x19a41068f830015 0x26b40a0811f0cda 0x27a4593831b0632 0x19d44614b27867a)) (q (w 0x9ba1fec3fd1162 0x369c7c04b27964e 0x1d2e44d82df0e96 0x5444248f5706cd) (w 0x244c0d481a51a42 0xc6c07f8f7b0f3e 0x3d5e0ac8a749cbb 0x1d2c18d811f1cb9)))) (q (q (q (w 0x6cc0d78b271b4e 0x9be137833d13d2 0x22f2593c41f0fdd 0xa143844e5d895e) (w 0x1bba7bec217011e 0x34b464b80d305ee 0x1e7c489885d15be 0x12a429c87930efa)) (q (w 0x14e43ca89a10d22 0x19b433384a90c4e 0x224046808b1b7e 0xdec1bb833a811b) (w 0x212404681691bd2 0xcfc16c81c51efa 0x2f32046c229057a 0x2345b0866908fa))) (q (q (w 0x1a145e1408d8a02 0x274c15e81c51462 0xcee16c889685ef 0x8a4046866f05ee) (w 0x226c40381830a02 0x6441b18a5b10fe 0x30b2046c26f0372 0x3d4c3f242f792c6)) (q (w 0x274e20c875c8fcb 0xd8a518c32b1131 0x9bc0dc81910fca 0x1cc418747e5811a) (w 0x12bc19588fe8e63 0x223443588c5022a 0x2343f28b5891ff 0x6b43e7887e811b))))))) (q (q (q (q (q (q (w 0x163c23e83ea8f9f 0x71433686690eca 0x12a425684ab0452 0x24c7128c4d06c6) (w 0xdf434a8ad315be 0x13a428082d9106a 0x32544248897022a 0x296c43f866f09d2)) (q (w 0x1f3c42e86958a56 0x2340d68a5b0a02 0x21223e7c89b04de 0x21fc19f81cf0482) (w 0x1f3c47f889914b6 0x9bc280808d035a 0xd82046c2bd14b6 0x13a41b041cf8322))) (q (q (w 0x1f3e0e7852b0483 0x3942046c26f011a 0x8347b647e588fa 0x19a43338141063e) (w 0x6441b1808d0fca 0x24947ac48ff84de 0x2d7c3cf8f5e95a7 0x12bc409808f050a)) (q (w 0x2345b5880696b3 0x2d644454bc3835a 0x296c2808bc3095e 0x2340d68ad31092) (w 0x23416e88ff04de 0x8342188e1291ff 0x14bc3338141063e 0x2343f2866908ee)))) (q (q (q (w 0x9bc47f852b09ce 0x23fc09f81b8811b 0x23613787cf011a 0x1cec18f8e5b15e9) (w 0x19a43338141099a 0x13a47b387e50e96 0xcf413781af0a56 0x14ac2748361011a)) (q (w 0x236137808d035e 0x224209fcf211859 0x133a137c5390a0e 0x199c23b833d87ae) (w 0x163c1d2473b8cd2 0x1f3e2838b388e97 0x1bba47fc29304e9 0x31cc40c4ad381a6))) (q (q (w 0x291c40e4b3991fa 0x76c13b48fd91fa 0xa1c46a4a478532 0x6742e3808496b3) (w 0xb9c127800901e6 0x52a5e1cf090d3e 0x190c17389dd01c2 0x314c02186691356)) (q (w 0x30325e6cc53038a 0x1d92626cf0919e6 0x121c26f4c739c4a 0x1efc2f944878f16) (w 0xe942e6869e8f7f 0x190c2c48c9796ba 0x1e426f4c6690cda 0x7444cb4f53883e))))) (q (q (q (q (w 0x3d66773872a932f 0x32f422e83ed0122 0xf0c48984df09c2 0x1fbc3528a831386) (w 0x5642848b350fe2 0xfb40498dd49edb 0x138465e843f08ba 0x270c1e1891309be)) (q (w 0x1fc43f786a51506 0x375633a81590a12 0x257432f8a2d0a71 0x3df63a9875711c2) (w 0xcdc19983790379 0x3e06143892b0716 0x22f27c2c28516bd 0x17044074f878b82))) (q (q (w 0x29144b189e49f13 0xbdc1c64f8b8d4e 0xbde35387591226 0x2a0c49784871669) (w 0x3d5e2848f56890f 0x2cd43c084d70915 0x1a9226bc92f1506 0x12e44e94f8d8cea)) (q (w 0x14e429d8163096a 0x42c464895d034e 0x3aa43a787570222 0x1d724e9c08f1422) (w 0x42c25a84b9082e 0x69429c853b0122 0x1d5c464895d197a 0x564284892b0e9e)))) (q (q (q (w 0x1d3c0888eae9f1f 0x3abe0ac892b1f1e 0x5cc5ef8bc306c1 0x2f0e0dc8c8f0a42) (w 0x13347c7c99b1e11 0x2f2c5e64f919356 0x2340d685c90b8e 0xf8c27e4f938d4e)) (q (w 0x2f342668bcb1336 0xb9c0ba80e9175a 0x6b47c98d93181a 0x23424285331786) (w 0x84405d4bcd8d4e 0x19b44ca80250bea 0x3f45e580430a16 0x2f7c34e81c50c86))) (q (q (w 0x26bc27481751c02 0x383c242853306c2 0x2f0c0d689958b8e 0x1a9c04684850a66) (w 0x90434f4e0f979a 0x162c15685fa8483 0x383c1204f938d4e 0x2342428533179a)) (q (w 0x170444a4bcd8d4e 0x26c64d8853a9c1f 0x1a7c1b18501042e 0x190c79885d09f2b) (w 0x3dcc1b18c0f0496 0x3c147c945d18d4e 0x17442748e0c9e0b 0x314c266899a8ba3)))))) (q (q (q (q (q (w 0x17440e28f3197be 0x1ae444385d19e0a 0xcac4004f978d7a 0x168427e4f999026) (w 0xd8434f874d1f37 0x1d3629081730d3a 0x189c5014f9d991e 0x34b432f842f0c1a)) (q (w 0xbdc15e87830fbe 0x3d8c188830f1f16 0x20d408a832b095e 0x2a0a7b1c85d1132) (w 0x3e7e4808a2d945a 0x3d8a7d0c58d0bfd 0x27247a5887f1f3a 0x2f36353808d179a))) (q (q (w 0x3c2434f8a331f35 0x323c29081730d3a 0x3e8e2c781c49f37 0x171c2e48fa5874a) (w 0x314c33686690c86 0x2c0bb84fc9f4f 0x100c16881c503c2 0xc7c4cd84570ba6)) (q (w 0x13342658bcb0636 0x12147c88fa70282 0x89c668440393d2 0x163c0a58e13023e) (w 0x2f2c1d2866d008a 0x147423e836301fa 0x1a7c34d824109d2 0x364c24289e91f36)))) (q (q (q (w 0x3e9e1f385ae9f23 0x100c7c84fa98d4e 0x2f344f48f9b0372 0x1a9c04684850a66) (w 0xb7c7b98d368807 0x2ea7c8c361038a 0x109c00580371bca 0x94c71a864d0742)) (q (w 0x93c70682550ba6 0x1a7c34e89e90386 0x3eb671d800a9f57 0x5dc7d58b2d063e) (w 0x3da27d5c9e909d2 0xd841688f91156e 0x3e464f48fab06c6 0x2327d5cb1b0015))) (q (q (w 0x3e740dc86a71f22 0x3d2c353808d0806 0x1e4444d4403979a 0x21747b68834979b) (w 0xdf43e74f918792 0xf2444d887f106a 0x386c7b282e69f5f 0x3ec6353835f1972)) (q (w 0x2cea7d9c531111d 0x2cee1428f53132e 0x3d4e40a85071015 0x3eba7dac48113b9) (w 0x26c27d7c6690c4e 0x26c64248a3d0ffe 0x3ede41e837d117d 0x3ee641e81591155))))) (q (q (q (q (w 0x21fc40386711675 0x34841e4889b10ba 0x296c299884912a6 0x27d418582669677) (w 0xa143ac89991226 0x100c7d98b3a8617 0x2cee2648fae93eb 0x1c08e80e71565)) (q (w 0x2cec2994faf82f6 0x27d40d68fb314b6 0xcac4e949f58806 0x2264403850713a7) (w 0xf2444d885d10fe 0xd8c4898c289677 0x26c429d82170f3e 0x2cec29949b1947a))) (q (q (w 0x14a59dcfb314b6 0x69c0d280930216 0x564548874f1192 0x226441a86710656) (w 0xf2444d885d10fe 0x6b444785311ac2 0x100c09989f51676 0x2f0c29940539092)) (q (w 0x170460649f580a6 0x2a463528675112e 0x28f444a8dc91361 0xa1418587c51522) (w 0xf2442e887f100e 0x14c4fa88491a42 0x69c26c86a49363 0x28443a787591192)))) (q (q (q (w 0x21fc44c880713a6 0x14cc69083c910ba 0x26c442481b91f3a 0x1af443f49b180a6) (w 0x1d3a4d8c9b113a7 0x19d47c8471d8e3a 0x26ac4fac3c9112e 0x1a6a548c4c9035a)) (q (w 0x2cee2e482291f62 0x2f0e2fe84230a51 0x303c2e782a70c86 0x223a614c6a71c1a) (w 0x30a40e24a919522 0x221c2648f0518a6 0x1af435c8f971102 0xe32548c1ad1522))) (q (q (w 0x3bd434f4c298e3a 0x1d9277ac5c10d4e 0x3c7a289c5130a1e 0x71429482ad0846) (w 0x1a6c31f847d1676 0x14c44fa85c10d3e 0xcac7578895035a 0x217443f8899106a)) (q (w 0x2cee4e481ad0792 0x173c706847d1785 0x2f0e15386a7181e 0x26c45488b3b111d) (w 0x14e201884900a6 0x2fac07c8f4903e5 0x48c18f820d0992 0x17cc44a49b192a6)))))))))) (q (q (q (q (q (w 0x26c47288de9147a 0x19a42b48b5f0f8a 0x254c14281b91a42 0x21fc4038e090992) (w 0x21240298403111e 0x2cee280853a9523 0x25142ae8de90b21 0x8344d884590946)) (q (w 0x254c0dc82df063e 0x14c470484c90246 0x251435e8880928b 0x27a42018a9114b6) (w 0x100c447494580a6 0x157422c84a28807 0x52c01b81f317d6 0x19a418f820d1f6a))) (q (q (w 0x1324091895305be 0x6b420185311c12 0x251602989e9128a 0x9a24d8ccc3063d) (w 0xb7c7044a91838e 0x3e147c68b5f912e 0x212469088070792 0x100c4a289c900a6)) (q (w 0x330e3c8888297d7 0x32f25f5cbeb10fd 0x37545af4de99226 0x6b442483c9106a) (w 0x14c20189451392 0x19e4243405397d6 0x15a4765440382ca 0xd1c13244878a82)))) (q (q (q (w 0x201c1428e4b128b 0x30b44f286ff12ee 0x21745afcd21022a 0x223c43786bd17d7) (w 0x1f1a757c0531092 0x274444d88350ce6 0x224a7a4c86f0f8f 0x3c445b78667090e)) (q (w 0x19dc3d488970c6e 0x34bc54f8b350dfa 0x21bc42e8115106a 0x6b44248f49090f) (w 0x14c4478eaf0d7a 0x3e1c78a88c096df 0x27247b14f8d917a 0x2dbc75781ad111e))) (q (q (w 0x3fc4d84b6f90fe 0x21ba4d8c9e50d4a 0x7f43834eaf80a6 0xe34133837506f2) (w 0x3e4639287570716 0x19b433485891ce1 0x19dc4d84e718d4e 0xaf449a8a9e9f2f)) (q (w 0x3ec615e8ac4926b 0x3484795836f1135 0x3ef614288069f77 0x6b43e34fbb9f76) (w 0x225a3e3c8491f76 0x34847cb8fbb9e12 0xfec331869c9f2f 0x9ec5218e71099a))))) (q (q (q (q (w 0x1a9c0dc85211f2e 0x3abc3e388490a66 0x17345ff43fb96de 0x3cec2668bcb112a) (w 0xd5c33b88971356 0x2a7c07f831b057a 0x1d54464874113da 0x34bc1b6838b0e9e)) (q (w 0x13345ff45cd906a 0x39c644b89ab0b82 0x22541b68c5b0cee 0xa1c12d88351a5e) (w 0x1c0669787009e77 0x1e4c29c85010d39 0x26ac31b88c90952 0x39c469888bb034e))) (q (q (w 0xa1c79d87010cee 0xfec0d685cd8b9a 0x14c42485330f8e 0xac21fdceaf16de) (w 0x19cc45842b18422 0x34c60f18db88f8f 0x281c3a783511ded 0x2de2738c8d50716)) (q (w 0x1dec2898eaf877a 0x96c49c4f3b8d9a 0x24bc5b98c5b0daa 0x3efe33c816506de) (w 0x144c07f88f90a71 0xcdc0e386cf063e 0xe34133837506f2 0x25146554fc18716)))) (q (q (q (w 0x251637f86d512ee 0x25140d383491361 0x7127e2cd211f87 0x3f147954fc797a6) (w 0x2dbc4378fbd1a42 0x1c227dec0531092 0x25140d38349068a 0x3f161b688348e13)) (q (w 0x3cea7e4cb731135 0x2c74287810d0cee 0x12bc5c48a9f11aa 0x24c0488899106a) (w 0x23243be895d1ce2 0x3f141c5874f0eae 0x225c2e08f149ce3 0x316c33986771136))) (q (w 0x1a9c12d8d2f112a 0x14645e24f1584f6 0x23047c385af16d2 0xd4c4628677042e) (w 0x1c1c1768ee906ae 0x23243a1874f0712 0x22f40ab81a70df6 0x383c6a71082))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(35,954875282531164297),(41,8228112650818930614425),(42,874024357973806524243017670672),(54,1071953480082833547),(58,1094495120404078731),(59,61057026490673648194666635),(60,616566985941803192001534238888),(70,76171108290306255799656535),(74,1697181528371671154694),(78,11678122127),(79,7896075758342134489233),(84,710603879638156710336478191630),(118,1032496701380274194640586121242),(119,282277532887434866873424109578),(150,1657386792527913033),(151,9335146994218279608473),(159,3209981193196400885774),(173,12765561280206010277917),(180,9187055078187324899388),(188,102265051635847),(190,119859250954395),(191,3383607),(222,222104838832168),(228,11437526291494759424041),(231,995398333932773533),(236,30829600828698431366184966),(255,891425031574052344718489616454),(270,1918668573440794230794),(288,9335115473419337425074),(290,100617059377302),(292,6715317470896962609180),(311,1585386924192800856),(313,792729752825872427),(344,8597047526795563597968),(345,4868293345967603203088656224075916),(347,1080969475564880016),(348,1022594995413635990054074892310),(351,17833685210871661313736710),(379,1072123476358341165414244343847),(389,130870942632530693310259214),(406,767614100285683728870908674075),(413,102816485367922),(414,1049458024551973016),(447,37478951172067865624117276),(451,11806479192865622130736),(462,3173218324833016274950),(474,8781690634858845749391),(480,891425031574052344718489354278),(484,14967038042),(501,14228717645),(509,5050872177251402897987292011429953),(510,138554707230843),(513,576511335945920571),(533,16107839632),(534,117112015749264),(536,1071969424813547693),(538,14942254558507151458323),(541,255043154365291878823684554758),(546,86749614612427830610067516),(562,517250467903362317216321232516758247145544),(579,626472922373681966087714562095),(583,1540294300318351379),(618,37177900457423507539836950),(619,4722915972057869770774),(621,103373709668653744152829974),(645,7969754632302258978961),(649,224306613780509),(652,1139544312226996437),(661,138553297944732),(662,193521630511121),(671,36574175471424533738758161),(679,1974494),(682,8892402621749917253808),(694,1558314196654506013),(697,36573880323514957748928556),(699,891350682082563552436161937447),(700,36271648864101102147436584),(701,213858971246598),(703,1085497817962438868),(713,9150670557827942711496),(731,13577380167729594302541),(732,37783101318056363772248104),(734,4132561606655254822952),(735,7464233779847732961745848897241160),(742,344407131987666802739921538663809378902063),(744,626472924403008496419063668881),(758,517290344743235863483545633632387133505593),(762,15906709713),(769,62480977221478982315131242146811019302),(775,7545972485668694533214476157222994),(790,19261243457),(794,8276139231400154668476577471692850),(803,1121531011081502901),(805,9335169527061702672557),(821,136904768684149),(829,14610379820359375077434),(842,2810232853309025040995545972110027871543287863),(850,28992077946),(863,213856219643910),(864,38690090808156164995727385),(865,216055242899462),(866,218254266155014),(867,213308745809960),(868,34456525915544702910005266),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,3449143),(873,3023169),(874,3514655),(875,3547451),(876,86745150486849544346501212),(878,1121530463943147702),(879,9298276039463032750258),(880,126456051392551),(881,3514641),(884,3449113),(885,3514649),(886,3547417),(887,27202970889757340920266758),(888,27202970993340682709581830),(889,174245343485126063179423315936241678262298),(890,3514653),(891,194069641224206),(892,157788509274192),(896,837755301188812814),(897,19261292666),(898,963856087936098331),(899,12455136992920960856594354203579094834077647721149954875654158),(900,38688024579149731916537870),(901,3187043),(902,3187015),(903,1004405532986228875),(904,162181455118376),(905,132506319167658),(907,3186987),(910,1445758287944736782),(913,20335034490),(915,316946806048744545341571121166),(916,34456378341592113233592338),(917,213310893555784),(919,3055923),(920,1589801458478759958),(921,1400645325454360590),(922,1400676665629884454),(924,3547447),(925,1121530462466654360),(926,869293696008708268),(927,1094505566838562986),(928,3383611),(929,3416379),(931,113643749955257344559865881),(933,1121524414548639913),(934,9335169514413695000733),(940,3547457),(941,3252579),(942,3099395317538511470598),(943,37480131907821365445066780),(944,3318091),(945,222656742391880),(946,224306009833544),(947,3318099),(950,378344155174731786),(952,130857722667147),(955,3187027),(956,8389353560),(958,3383639),(959,38689869393186286190911510),(960,3514711),(963,3383643),(964,2842911),(965,3514715),(966,132506319544525),(968,8389353552),(973,4722875446808048959536),(974,309521886523477860438751641665),(976,11806492703664504242205),(977,8892402621749313249456),(979,3383655),(980,3449191),(981,11585073225236054728730),(986,134702725243034),(987,4132561611054912176172),(988,999920078253432971),(990,3088753),(991,4722915984153571360816),(992,14161469587),(995,1135026961119920187),(996,3416435),(997,3449203),(998,22747273319125676108706027602898388477180046221367),(999,576529479565533244),(1001,62476312257366017395436919340032163912),(1003,576527826875285560),(1005,4722911482202406191160),(1006,38689795678261536532955184),(1008,34456525915544701768908806),(1009,38690090862199362336251929),(1010,9298262516566905512115),(1012,25569525882),(1013,133605831188693),(1014,133605831123122),(1015,70376932212816),(1016,27918336122),(1017,28186771578),(1018,28455207034),(1019,4722915970408535080982),(1020,16175128798),(1023,8855301942176215605295),(1032,9298248963432396005392),(1040,117659959230487),(1058,517287686348098951916489873880403361112104),(1059,14832836817),(1067,9298028305192797995054),(1071,8486186851289478258711),(1106,136353804386393),(1123,1360113478899417105),(1124,3383583),(1125,2629919),(1126,132504104575136),(1127,2941231),(1128,1117019161626460249),(1129,8486186887577791701081),(1130,576527826875285552),(1131,1117024659184681049),(1132,157236270161942),(1133,1589841041568497712),(1134,1292603466162044976),(1135,12550815771),(1136,3449209),(1137,3088705),(1138,1117012018828288152),(1139,133606233923782),(1140,119311441690777),(1141,3383599),(1142,194069640986649),(1143,4464621029225822355481),(1144,4722911482202137690168),(1145,13872496542763753201752),(1146,1035947773545725979),(1147,2892063),(1148,23689609230),(1149,27717009530),(1150,1116998270905163831),(1151,8781438404139701903502),(1152,4722915988552423243832),(1153,23690477690),(1154,70376932180048),(1155,1080990364070625361),(1156,3481959),(1157,25301090426),(1158,1445681871819456550),(1159,1121528814339891369),(1160,9150679567226287751366),(1161,3547423),(1162,1071959527396786318),(1163,4575283464424284061736),(1164,11142297321521979711530),(1165,12550619179),(1166,12549709851),(1167,11143121552821555945486),(1168,133603213631638),(1169,100617059221639),(1170,100617059246215),(1171,9335147008512400974026),(1172,316946806196318497931247566862),(1173,11806492730053185962031),(1174,1080983767806247005),(1175,28723642490),(1176,1292558934397468686),(1177,8855139778499468304443),(1178,1288130102701744157),(1179,8191322754810400415879),(1180,157236270161934),(1181,15200662114419358572592),(1182,1094477525801844870),(1183,11437526296992653131814),(1184,109962371203209),(1185,999917328803635350),(1186,86742825908831241611108366),(1187,72846562326922064265871494),(1188,132502896615563),(1189,20334198798),(1190,157233853964302),(1191,2629947),(1192,139104396050640),(1193,136904768675993),(1194,1139547611231568050),(1195,1139543212849643722),(1196,4722659249833994534926),(1197,1121530463808848073),(1198,3514721),(1199,2892097),(1200,4612095889978306289712),(1201,130845172359183),(1202,120407060603014),(1203,102816284008475),(1204,1135026965348048954),(1205,10588980570453130428442),(1206,102814874558598),(1207,1099011913835569335),(1208,3099395317540793450536),(1209,1094495120471548102),(1210,414379548592275504),(1211,3481903),(1212,1445681871819423758),(1213,4464634531777360658488),(1214,2629943),(1215,38688024552122086167093270),(1216,1032536902406541046956813680699),(1217,1544765462205054998),(1218,1292563883072208918),(1219,3449175),(1220,23018520590),(1221,396364600662245398),(1222,1842129483595890698),(1223,252231819058167830),(1224,12953321521),(1225,1292563332980850710),(1226,344407132352841784378443887347054261968983),(1227,38690127697123120131727374),(1228,3547439),(1229,139103053766856),(1230,1117010367546597430),(1231,2892119),(1232,3416445),(1233,136905573982361),(1234,1121529912374952103),(1235,106114953126063),(1236,14020088512500852293692),(1237,139104933011672),(1238,106115422896301),(1239,12550815883),(1240,6752084858803430219790),(1241,1589797059895279630),(1242,8191340775807120490643),(1243,1071959527463968934),(1244,129755929600175),(1245,16174817455),(1246,1139547611231699122),(1247,133606502359210),(1248,38688024574640084908032014),(1249,3416411),(1250,9298280537558256320614),(1251,391843957598208014),(1252,16644571265),(1253,396364600662237198),(1254,1044962120432017583),(1255,1040432130981970062),(1256,1134992872366907451),(1257,1572993),(1258,8486340029205837258813),(1259,8781492448434473517195),(1260,13208413754460270542886),(1261,4722659247634971279374),(1262,116560246309013),(1263,20334166030),(1264,216198623187353614),(1265,74962293218737005958398120),(1266,70376931639310),(1267,16644964481),(1268,102816619372691),(1269,1085498366644265136),(1270,3481969),(1271,1842040971433844776),(1272,1117010367009726510),(1273,1135039063399211180),(1274,73148240302915925442560047),(1275,12765709916036747903002),(1276,6494024117452704669832),(1277,8486484158686758821927),(1278,12549775403),(1279,15200693644016407478328),(1280,38690238463192242145730620),(1281,134154512908402),(1282,1918659564040838266886),(1283,38688024574640084908064782),(1284,100616455241779),(1285,13208332681418425950255),(1286,130857051578507),(1287,130857051480203),(1288,96718788480624496352813073),(1289,139104396001450),(1290,1071952929722843179),(1291,1071952928111419431),(1292,11142675678316504408078),(1293,16980344949),(1294,139104597450972),(1295,1360165705768886314),(1296,9335052420824927125704),(1297,8191340775256492564627),(1298,1117027414004408500),(1299,34154552728568326877552662),(1300,37176867300126197023129622),(1301,139102986346675),(1302,1139481082657153112),(1303,8191345281055680061587),(1304,136343804387383),(1305,1103514963975757970),(1306,111230510447909475455729712),(1307,562985691509047338),(1308,1085497268072218825),(1309,11437445227251558137903),(1310,16107307089),(1311,34457559077345613054541842),(1312,138554706436213),(1313,1080959577744744497),(1314,4722915988549000421424),(1315,8781474434036165386382),(1316,1094495120404332698),(1317,7084252354570109820987),(1318,8191349782456284315798),(1319,113643749955257344492765209),(1320,136903694622889),(1321,4722641234886266380310),(1322,69955552220664109067963232467118645286),(1323,1094477526070411403),(1324,139104395927756),(1325,16913006721),(1326,119311374540934),(1327,1099011914909311159),(1328,8966117539351138853014),(1329,1139532766213939354),(1330,616567590700032063271412637841),(1331,1585334694974251033),(1332,1121530462063894697),(1333,999917328870744214),(1334,8855405545307201470523),(1335,11437765008663691845682),(1336,396364601467551766),(1337,118209782145162),(1338,576511335744094230),(1339,999919527894032538),(1340,157236001456153),(1341,1094498968359362743),(1342,100617461874835),(1343,134702725243050),(1344,563016481593032760),(1345,70376932212824),(1346,4722915972607826870298),(1347,68725584314442),(1348,1071983718934585510),(1349,134156727935186),(1350,20871036942),(1351,13577668391508340703279),(1352,1360178899841269774),(1353,23287824506),(1354,1085497268072095913),(1355,9187564047074940551344),(1356,26901698904263234808791046),(1357,12953297049),(1358,576509136183967766),(1359,157234122432534),(1360,47833453641753),(1361,515043509127709532471063355532),(1362,1558314196654440474),(1363,342314804574240774),(1364,1139541562776838349),(1365,396364601467518990),(1366,1035925232752582790),(1367,70374851567638),(1368,8781668103664690380938),(1369,69521204589670402100478086),(1370,576529479968161821),(1371,100616656593031),(1372,15680308985535077679152),(1373,4722929499901061333084),(1374,599229478014840648822615654546),(1375,193528878596184),(1376,1094477525802115206),(1377,56221766037669437796352171),(1378,4722915955013493080090),(1379,4722915954463133220890),(1380,8486502191785355919560),(1381,4722929481205940682781),(1382,4722915952814201389078),(1383,999917878962176135),(1384,1396163716999209010),(1385,27203893362069565578756102),(1386,23689641998),(1387,13356163207),(1388,4501550553319300980824),(1389,623996742240588306150480822446),(1390,1035928531555958952),(1391,157236001693722),(1392,4722780862419714064406),(1393,136904701575337),(1394,986391133134405766),(1395,1121529913046130869),(1396,1892574),(1397,8966189604093008986312),(1398,8781695141208057913558),(1399,1121530463808970968),(1400,1139547611231781084),(1401,75264598393051414915244183),(1402,1080992019110232231),(1403,1121529911972389045),(1404,1558296054712582203),(1405,999920078253867213),(1406,1121528814205984976),(1407,9298276039463033012434),(1408,9335052420824927150280),(1409,544999333566283856),(1410,8892402629995448893585),(1411,1121528814004240556),(1412,75264118773201901591347400),(1413,136905573965977),(1414,72241693543703085688987858),(1415,999919527893885067),(1416,16980336845),(1417,1071986468854644940),(1418,1288132307429548087),(1419,4464634531777360658457),(1420,11806425149669825175577),(1421,12282380423),(1422,193519952724033),(1423,981904030141407383),(1424,9003105606939157643476),(1425,195164521971718),(1426,576527826875252784),(1427,576527830096773137),(1428,36574175471422335386845231),(1429,596759038729620380977033912376),(1430,824242854582960266),(1431,12282150963),(1432,846818090371742449085144326166),(1433,396364601467551769),(1434,70376931672086),(1435,1589841041568530488),(1436,1116992773347090489),(1437,193528878596176),(1438,7707632599821125204926016757661747),(1439,29058351118),(1440,8781442908838840983698),(1441,12281339927),(1442,544983389170769934),(1443,9335137999664281501900),(1444,4132561611054912176189),(1445,9335174027361318961352),(1446,14314966166514163875880),(1447,999917878961684563),(1448,940909693458729988911954362428),(1449,38689795660247138023440432),(1450,1094504467327066330),(1451,12550619187),(1452,4722915984150953951279),(1453,1071986468854669517),(1454,139103053611165),(1455,43526052264458425603645487),(1456,119305602547804),(1457,132504104468625),(1458,9187550532427432255689),(1459,9335137990867450216649),(1460,1085498367919333552),(1461,23021416404352208192779197081399753612284123602961),(1462,9298276039463368556754),(1463,67405510514770319869485209),(1464,133606502359242),(1465,68723839295536),(1466,1139544311555875029),(1467,1139544311555596466),(1468,846853145309220565352855535686),(1469,1040432130981740683),(1470,16175030487),(1471,176480206946392),(1472,544986136809275417),(1473,999920078253678731),(1474,990912328639144075),(1475,1071983720075436198),(1476,3394597262067853819933),(1477,1585337445967921181),(1478,1085498367919587409),(1479,999919524135018579),(1480,1139544312227061939),(1481,8523395679932774531207),(1482,8191327264457543041159),(1483,576511335207223318),(1484,139104395927753),(1485,1094495120403939467),(1486,1139544311555645621),(1487,76473524280231586459967692),(1488,102816082534539),(1489,12550643851),(1490,63475173277808086433841299),(1491,42041886293353041827052623317985616086),(1492,106114214789265),(1493,2176950012070290743302),(1494,12550774938),(1495,999917878961135639),(1496,13651694112460438921266),(1497,13651540972480922288243),(1498,227057742012475),(1499,133603213631654),(1500,76472675234545558136487992),(1501,121510733349021),(1502,111830139842387967987900435),(1503,71939646596776408078729384),(1504,85770296107069),(1505,76473450425691398586204305),(1507,132505379938449),(1508,136903762043084),(1509,136903761952921),(1510,16912179280),(1511,136905372664009),(1512,9298280542512233480372),(1513,16980345005),(1514,139104127451336),(1515,11806492736650255753272),(1516,8966117539901095518355),(1517,1441220604597854256),(1518,9335174029561080225960),(1519,139104932823221),(1520,16980345037),(1521,15973703895),(1522,1089973926376145066),(1523,8929300622291043270836),(1524,133056746307754),(1525,55011438031267441221787695),(1526,972895730300797011),(1527,102816619602074),(1528,85220742086678),(1529,7969754636150751019153),(1530,139104932995265),(1531,71939646596776410830545111),(1532,136905506881717),(1533,12550815917),(1534,133603213631661),(1535,9335174031210750632136),(1536,157233853972505),(1537,9335174031209609765079),(1538,53199119357155448965939336),(1539,24763383822),(1540,133603213631642),(1541,1121529911972421813),(1542,139104933011692),(1543,139104597450925),(1544,8966153550553756844200),(1545,1121529913381937353),(1546,9335174031211019157681),(1547,1121528814340210864),(1548,139104932790485),(1549,16980541613),(1550,1085498366040055953),(1551,1842129483596013582),(1552,13023977838920902246448),(1553,8191340768109532520602),(1554,995415378108162204),(1555,1842034374364004401),(1556,56522004726231548888997902),(1557,93696068076206599713513494),(1558,157236001693710),(1559,52174673570798058536599606361535627304),(1560,12953297041),(1561,136903694819497),(1562,121510599155912),(1563,1094495118525128843),(1564,8966117537701804040339),(1565,1121529913046376658),(1566,1121529913046393045),(1567,1094477525197996179),(1568,1585337445699477584),(1569,1089990971155439762),(1570,7627057617479473467768582313615416),(1571,38690127778219801946103864),(1572,4722875446808048697361),(1573,12618090910408166268950),(1574,9335174031209542615196),(1575,1094477524124123270),(1576,4243161012903637884942),(1577,139104932790453),(1578,252231819058159630),(1579,139104530170037),(1580,139104530301109),(1581,4722915955013493014554),(1582,1950089428668301334),(1583,1135041812513890484),(1584,1135044011537268916),(1585,508966137426739217),(1586,111611974123661),(1587,13577853047339735449648),(1588,15680781871742624333872),(1589,9298276039463032807607),(1590,2140056523923073073162),(1591,12550619275),(1592,562998336295403549),(1593,3099395317539249807366),(1594,102816284008602),(1595,1094505566838538410),(1596,1116992769119141913),(1597,837769594638655542),(1598,1071980967940710539),(1599,1071953480082661515),(1600,1085498363825234059),(1601,224854087524358),(1602,1441220608355999797),(1603,1747432393037717551),(1604,222657211752454),(1605,11806492703664504217625),(1606,1819489987075645487),(1607,120409073991837),(1608,133605831155925),(1609,8781442908838773792903),(1610,12550791322),(1611,1139543211104600221),(1612,133606166700245),(1613,8892402596458196713614),(1614,188572150399041),(1615,342314804574281734),(1616,8781695141208057569449),(1617,133603213615274),(1618,1071980970759241866),(1619,106114483224721),(1620,133603213394067),(1621,28723593281),(1622,990879889489027212),(1623,70427603630808318149271692),(1624,1049465169229701263),(1625,1094501717608415436),(1626,1121529913046163637),(1627,1040428282691272873),(1628,12550750355),(1629,226513958994012),(1630,157236269916174),(1631,9335052420824927109274),(1632,1360178899908419598),(1633,981890280272298048),(1634,1103514961828012178),(1635,13577871061738244931632),(1636,8191327264457341853834),(1637,39549218670828435062730467063766638614),(1638,1117025214175502509),(1639,1950085030084952078),(1640,98416425255046),(1641,8966135548799832473746),(1642,8486502191235264069766),(1643,69521425968616430548181126),(1644,1094498968963571890),(1645,73450582456316567458594962),(1646,18438037404183536125165574),(1647,127005875363990),(1648,71939609680754869359984774),(1649,589329282504820461436558229638),(1650,1135039063399309484),(1651,139103053766684),(1652,7969889744139572134023),(1653,96218408665227),(1654,1612398074918617126),(1655,8929061901823508660370),(1656,599232499111764944048062873734),(1657,1067474622353146012),(1658,1139544860774793372),(1659,164380478373928),(1660,15385134060407697850418),(1661,4722915948415617941542),(1662,11437499272096421175334),(1663,139104060088499),(1664,16174817453),(1665,1049460773398061206),(1666,1071983720074961031),(1667,113643749973274493660758072),(1668,4908892835657731691631724427624587),(1669,17833574512392270791196678),(1670,113643491678320666228744217),(1671,1089992620221554834),(1672,76473524208164645633589402),(1673,160949434329368972685721288710),(1674,8597079050343285055622),(1675,1139544861110395091),(1676,136905573998793),(1677,130857051988138),(1678,11843949176403585007664),(1679,55012618834602977764950150),(1680,9664061455),(1681,16913219672),(1682,1071959527463968938),(1683,576527826203910158),(1684,105560699969583),(1685,1071959527463968941),(1686,1540279456911474743),(1687,12483526683),(1688,8929264565456209346729),(1689,133055739748507),(1690,139104865894573),(1691,1139547061408858292),(1692,9298240007917234692266),(1693,824256600088977543),(1694,1085464278964977830),(1695,999919527357014163),(1696,8781690634858845749382),(1697,1094505566838505638),(1698,1094505566905884838),(1699,1071952930192801934),(1700,1139541562776576173),(1701,139103388950701),(1702,102816082665626),(1703,138548934844507),(1704,1116978479696125980),(1705,1117012564556595289),(1706,4464621029224211488785),(1707,837755298839748666),(1708,139104396050608),(1709,73450730043779953600913542),(1710,1017933375103950986),(1711,127558852591782),(1712,138553096110173),(1713,435806883542358030672054009992),(1714,8966104026349072146571),(1715,102816082608270),(1716,1071980969685639343),(1717,12550791315),(1718,67103352950441142543122578),(1719,8523413698176957669511),(1720,1071983717189550255),(1721,1004399485672153223),(1722,8781654582419776725158),(1723,139104060317896),(1724,132506319184045),(1725,1121530463741853863),(1726,76171514204273412018700455),(1727,134702725243019),(1728,1067475718978773158),(1729,111225898316026438285582384),(1730,111225640025577860217970735),(1731,134705611301043),(1732,16980517084),(1733,1121528814205984944),(1734,132506990543024),(1735,132506990485680),(1736,914332989407846546),(1737,139104932954293),(1738,67076384030785),(1739,1004422028345139366),(1740,16980541681),(1741,11142657661718971670542),(1742,8191345281055680061597),(1743,133606166700233),(1744,233104854622267),(1745,1121524415823773900),(1746,981896331680506002),(1747,16913465473),(1748,549474892358483993),(1749,14362542169),(1750,117657945710681),(1751,134704335896755),(1752,134702456807590),(1753,8597218688323234226386),(1754,1818799),(1755,12953444525),(1756,1089973376687440038),(1757,7969961806681882173575),(1758,586850075887736166076705276042),(1759,1071984816164249742),(1760,1121518367436062921),(1761,127557711364185),(1762,9298158927726081425501),(1763,134702725243055),(1764,111230510033570062058258480),(1765,132504104632497),(1766,918845935957803149),(1767,819740898048262171),(1768,106114953126033),(1769,7969808679346547925128),(1770,576523980329312285),(1771,75263159357832243644145800),(1772,119311374590104),(1773,119861331779735),(1774,175926223011896),(1775,32946327979816186408239144),(1776,119860794843274),(1777,69521425955105635021537414),(1778,12282093703),(1779,9187577558970112794791),(1780,238050374557710),(1781,9187577558970112794774),(1782,74962256325246109491724454),(1783,9298276032309361516649),(1784,8781713152855103619244),(1785,9298240007917234651306),(1786,9150675058121249792105),(1787,9039904513996642492566),(1788,981870491076845706),(1789,819740354534367366),(1790,1085464278965002406),(1791,1049431082355728518),(1792,1067447680156934282),(1793,102816283811987),(1794,8080516165936191045776),(1795,16174817449),(1796,118209782366361),(1797,8892402627797902033067),(1798,139104395952301),(1799,16980484208),(1800,8966153550553756868782),(1801,842273747646120104),(1802,1135041812513841332),(1803,9298249016208954138736),(1804,12953444521),(1805,981896331747737756),(1806,113643749955257346237980728),(1807,12550799535),(1808,1099011914909573335),(1809,8966117539351138852999),(1810,224852074258438),(1811,1841985993033531402),(1812,8191345281055143190685),(1813,1585337445162647569),(1814,1090001967546941610),(1815,8043622687134687912082),(1816,102816216883354),(1817,7121285486199533084817),(1818,133603213631658),(1819,133603213631623),(1820,842273747176325270),(1821,842273747176317063),(1822,34155253799430815851380785),(1823,9335169527059689398427),(1824,1117012018828206232),(1825,8154375214119725007003),(1826,136905574031573),(1827,139104932831445),(1828,73148719945286189373948059),(1829,4722659249833927426065),(1830,16711819465),(1831,72544257030985172911259788),(1832,9298262511619103187123),(1833,8781474434036232470663),(1834,124258371362986),(1835,118209782366355),(1836,127005875388591),(1837,1040434330542112918),(1838,1117024656500138071),(1839,1004420377198420107),(1840,601692661014597148005957599258),(1841,9298280542513910939817),(1842,118209782268039),(1843,1040437629345456297),(1844,71939166783244619765596315),(1845,11437499272096421175318),(1846,76171366630310925731004551),(1847,139104933011688),(1848,5030423857686818337234993824530479),(1849,100617462005907),(1850,6752256017036995592327),(1851,119857236893723),(1852,1288149350664855566),(1853,626471111014337621271934206097),(1854,67078330220569),(1855,66498447125093785481150608),(1856,67078330187856),(1857,837755298705260571),(1858,963872585039691799),(1859,3357573160184586780686),(1860,569508638730345755353794609199),(1861,9150620988537844391975),(1862,1094495120403939478),(1863,1396163716999208998),(1864,6125438744705404038538038238920710),(1865,1121515068699803817),(1866,9335142503264177053869),(1867,11806492730053185994799),(1868,1085498366778515626),(1869,11806492703664571342873),(1870,842273747176177799),(1871,11437247068317056942099),(1872,1135039063398908045),(1873,118207768879242),(1874,842270996987723910),(1875,1292601818639646749),(1876,4722659247634904170513),(1877,38690127751186659511296026),(1878,9150373284511226986587),(1879,6937420966373134871370592548429897),(1880,157233317101585),(1881,1288079525166833681),(1882,222659493994568),(1883,842273747176202375),(1884,222659225526348),(1885,224308761436232),(1886,1071980970826350731),(1887,127005875183751),(1888,10847144907794660253719),(1889,614090803816416128956676489358),(1890,120410147537030),(1891,842259452384067718),(1892,9335156016812308357286),(1893,13208337187768711438383),(1894,19194372122),(1895,97021019953574441885761584),(1896,2535600816102142037683230346780724),(1897,1585335795895197713),(1898,4612104892776360001542),(1899,136905574195431),(1900,68723839295544),(1901,1837514832891961416),(1902,1819486138248028170),(1903,1035927981732978822),(1904,1071953480082833423),(1905,16175055023),(1906,3283898792024321122314),(1907,213858702778378),(1908,68723436568605),(1909,562999986569568278),(1910,8781717659756285747366),(1911,9335137999660925690013),(1912,34155253821948813988233265),(1913,16980516957),(1914,1139543211842953392),(1915,27716173838),(1916,176475307458585),(1917,1860057018808033302),(1918,1445725853089947670),(1919,67074571862064),(1920,136904768585881),(1921,1121528812057993369),(1922,76473745654664119742308497),(1923,8117288054694580789395),(1924,139104933011676),(1925,563012080190840879),(1926,1010267275345457863256197890086),(1927,67074571862072),(1928,139104933011687),(1929,61479310125936853532365404653599686696),(1930,2486831207897302539313991360484921241388834831),(1931,1360184397399375886),(1932,222654258888719),(1933,1918673077040220094479),(1934,950361788171845811),(1935,139104395854000),(1936,1292559484488859662),(1937,1071986467243679917),(1938,8966189603542111928454),(1939,37782363281649782474809391),(1940,130855441146029),(1941,55313078906619118737547278),(1942,133602945179798),(1943,76171514204273412018692263),(1944,1139547609620717721),(1945,824242854582894726),(1946,139104933011613),(1947,139104597450845),(1948,1094477526070419595),(1950,136904701452441),(1951,8929061901823508865193),(1952,157242444013582),(1953,11143121550622465540110),(1954,1135043460169924701),(1955,8357145077019869316715452056477752),(1956,9298280511721880682561),(1957,14967062615),(1958,157242377297934),(1959,16643727447),(1960,576509136183934990),(1961,1135026962529230864),(1962,93998705404536767759523896),(1963,576510785988304918),(1964,3099395317540994605066),(1965,86745150486848992711286840),(1966,1071969424813433002),(1967,1585403416866947159),(1968,12214525975),(1969,74961628883704785970847809),(1970,9039999101682572484778),(1971,106115422855322),(1972,102815814008966),(1973,14905261976872869568559),(1974,4722915972055654850589),(1975,211692274780913678),(1976,6899906540166051127310),(1977,130304678666394),(1978,1094477526070345866),(1979,2064513),(1980,16912711773),(1981,12987642871347533578327),(1982,11843949176404121944120),(1983,1121528814339752105),(1984,1000352270531067913003795341341),(1985,1103484724587069579),(1986,130873119879761644625207310),(1987,1139547061072363632),(1988,1139541007517220880),(1989,552159947649057796016461635606),(1990,5132063719922524899562982283821168),(1991,1139547611231641800),(1992,71116294220047523079692505256256798734),(1993,9187564045974891733137),(1994,5132033993945379557411759411552270),(1995,5132066190361108972359855689302063),(1996,9150404794861318774800),(1997,76473745555579981345824914),(1998,1139547059864952989),(1999,9334629029127666729016),(2000,8892402614602017669289),(2001,1121524413810245804),(2002,9187528003982458257580),(2003,1071986468384489611),(2004,1062972122304168075),(2005,100617260515466),(2006,6899906536868389470346),(2007,4665494015986939883255092139466890),(2008,6604510906214559211546),(2009,14967070806),(2010,134702188167317),(2011,9298239962829606625341),(2012,1080983767806246939),(2013,139104932823154),(2014,4523507237985996180901407482708033),(2015,4722929482855208149039),(2016,3568530323272827047926885218355822517853331470),(2017,453124742403028330344996003854),(2018,85766269542459),(2019,139102986338472),(2020,138542827659312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22525e2cd2f034d 0x3c7c41e4f3b9e3e 0x3f3620a8f3a9f97 0x9ec4648793163a) (w 0x2cda7e7c4af050e 0x10546438b1d0666 0x44c0ab8fcb0af6 0x226c7e781a9034e)) (q (w 0x1c1c25787010ce6 0x9f41408fc51e2a 0x6b4738827b050e 0x2124099886f1f7a) (w 0x2dbc1828053111e 0xfee29984d307f6 0x1c062e084251cf5 0xfee43f86bd07f5))) (q (q (w 0x201c18586790d49 0x1af4690885d0792 0x128c0178d148617 0x19a418f8daf041a) (w 0xc2c0918e0912a6 0x24e2185c8490992 0xf244038a111196 0x1af4690885d1132)) (q (w 0x28460e3831e8e0f 0xa1437f89771b35 0x34841e488071272 0xd161a28264966f) (w 0xc2c3838123166d 0xfec029884910de 0xe2c12d83588617 0x2a621acc7570e8a)))) (q (q (q (w 0x14e423380c507ee 0x62c0c688d90a76 0xd6437a86d512ba 0x20d433c836d0a12) (w 0x24c04883c91cee 0x32aa062c6bd0a62 0x39e436a83c90cf2 0x14c424886f018a)) (q (w 0xc2c0d683fb0a62 0x3167d88e0880a7 0xc4a029c05310fd 0x62e37e86d116ae) (w 0x21820c6c57d0cd9 0x3caa185c89d022a 0xfde04782850d7a 0x3bb21fdc15f0eb9))) (q (q (w 0x105451e8afd0afa 0xd8c05488991126 0xbd419581c703a2 0x30b47258ea90316) (w 0x1af4353885d022a 0x62e40382851a42 0xb7c44b866f1361 0x27a47cd889b1ee2)) (q (w 0x212414281730d7a 0x3e742578b6a88cf 0x5cc0c584671132 0x14cc4478d21100e) (w 0x14e20c5c8490d4e 0x107428987630956 0x2a436781bd0832 0x1e4c1ba8379064e))))) (q (q (q (q (w 0x4544648e4b1d52 0x20d442e8c2d050a 0x1af44478d21100e 0xd2054c18b1092) (w 0x29436d841d040a 0x55408986c3014e 0x6a46148153030e 0xfdc37186d5034e)) (q (w 0xc1409986531f22 0x212435e8285111e 0x25dc3a78fc0806b 0x144c60f86ff1192) (w 0x3d7c2578b1d083a 0x3e143cf80351132 0x34844038835050a 0x21240c580a9111e))) (q (q (w 0xfd45a440358d7a 0x33ea052c68d0d22 0x29e35e8b35123a 0x24ac054c97d1d1d) (w 0x2b4c69641558d7a 0x244c3be8adf030f 0x62e29c879f0f26 0x1bbc068825b0659)) (q (w 0x2cd405389990e72 0x24c19f86bd0d4a 0x319c33640d18122 0x61a102c4a90a6a) (w 0x61e3f98b35130e 0x13521bac7c50409 0x103c5e5446789b2 0x1ed40cc81950cd2)))) (q (q (q (w 0xdc05b440f81ee 0x32a4113824b0016 0x98a26ac08106c6 0x1b444bb831313fa) (w 0x1d3a29ac6fd0dfe 0x6f41bc838b0572 0x2b7c0a881531e32 0x55419183270a6a)) (q (w 0x54e14381150d7a 0x55635e80a90719 0xae6343867f12f5 0xeb4318848f0d95) (w 0xdec3b587d5037a 0x1df426d453593de 0x136e3cf87931226 0x119e26d84670a71))) (q (q (w 0x136e6438ee70621 0x29141bb873904ba 0x19c42838a010d4a 0x317236dc0910d7a) (w 0x1b8e35e86a51f16 0x232420b83fb0349 0xa1c495874f1a3a 0xfb427043fb8d7a)) (q (w 0x14143f887ef1386 0x24ac20b8d1c8deb 0x69a383c6bd050e 0x2bac62f491d9912) (w 0x1a9c76b866d099a 0x14d4422497b8afa 0x12ac4b181d10716 0x261c4d08793095a)))))) (q (q (q (q (q (w 0x23ec0c380d10eb2 0x1a9c35287f30fe2 0x24c08a833f0d7a 0x61e19383230122) (w 0x2fc05b840b0e95 0x19b433482110c72 0x105464e8d2c8817 0x20c27e80b9085e)) (q (w 0x13345e58bbb07c6 0x714021840b0952 0x61c337889709aa 0x103c0c1865309a6) (w 0x61e044889b02e6 0x1af435282f701a1 0x3b3c44a40d1822a 0xe2420a842304f6))) (q (q (w 0x20c34380b9016e 0x102c2548bcb0316 0x225c26a81c50086 0x2440c380d10cde) (w 0xcfc35e80890126 0x5cc207818309a6 0x7441e040d19136 0x25ec3d985451126)) (q (w 0xc9c64386cf0e16 0x225413e86530646 0x7444494187850e 0x22540c38a651d1e) (w 0x225c50c827b050e 0x19bc36887a912ee 0x30b44f286fd0dfe 0x45435e889b01a2)))) (q (q (q (w 0x3460b9840f111e 0x3442908f071f35 0x1a541b040d182e6 0xc8c37981510f9a) (w 0x145432986bd0d4e 0x237c56f41878cde 0x28a43a782bd1192 0xdf40b481870712)) (q (w 0x45435e889b0a2a 0x26520c3c83510ba 0x5d4784869f05ce 0x28ca0c5cf3109d2) (w 0xf8c52e84fd000e 0x2f2c33385651336 0x3c445718585099a 0x54c0e381d11126))) (q (q (w 0x2eb40e28f05112a 0x3cc4447885d0d4e 0x34441a81870316 0x217402980350a66) (w 0x28620a9c849111e 0x174444a82870316 0x54c61686ff12ee 0x217444780d1030e)) (q (w 0x14c42480350a66 0x24c04886f081a3 0x3d540d48adf061e 0x60c7ce889b1eb6) (w 0x22647b184af0656 0x2174269811501a2 0x1af44248533111e 0x384c56e40d1867e))))) (q (q (q (q (w 0x61e040819a82a7 0x62e002800702f5 0x227441b8dd51145 0x51423d89dc85ef) (w 0xdc08f8b1b029a 0x102e70983608783 0xd8c040824b016d 0x103e01b8de51d6e)) (q (w 0x2fbc1b182270389 0x241420a80c08847 0x19a433384a90422 0x193c240814e88f7) (w 0x108c021847b18be 0x1ec60488970cde 0x2fbc35e840f0016 0x11ee4f4889b02e6))) (q (q (w 0x19bc54185010335 0x2c03d8c09112e 0x11ec44c84af081e 0x5cc44786bd13d2) (w 0xb747cd440f9136 0x5cc2078f9d06c2 0x11ee0ba800a881f 0x2c63784d582ee)) (q (w 0x103c1e0853593d2 0x14c01a80d10a66 0xd845d1893c806b 0xf064f78eba81a3) (w 0x602207c2ff0389 0x19a22e8c005000e 0x375c5e580450c8e 0x1bc60b288588d2b)))) (q (q (q (w 0x24c048815d1a25 0x2cd43eb827d0502 0x19cc5b9836f13ca 0x21bc42e889b022a) (w 0x1bce44786bd1092 0x149434e470b806a 0x3e923a5c6450d2a 0x1ece33686690c86)) (q (w 0x19dc44b47cd9796 0x13cc59a82e512aa 0x2116437815102da 0x61c0cd80830f99) (w 0x2fac3a58115108a 0x14cc437885d0a42 0x1af442480530e16 0x2f2a385c035111e))) (q (q (w 0x94129814d0826 0x104e01b80b90182 0x2f2c3e6cbcf0749 0x228e2c5866c908b) (w 0x10c0418bcb029d 0x53e07981c5032e 0x1a9c2fe82b10bf1 0x3e423e81988563)) (q (w 0x19b43348fa3074a 0x201a4aac6951796 0x21bc1b7884907ee 0x12a448243f79136) (w 0xdc209814d082a 0x13a427a800b023e 0x104e040817102da 0x21bc4248f0b1129))))))) (q (q (q (q (q (q (w 0x146c07c819692c7 0x211642289628a37 0x146c422851f0335 0x19cc35e80810826) (w 0x2adc005441390de 0x25540e2817102da 0x3dc0a2451b8d2a 0x47c55b8037038a)) (q (w 0x66c0b8816d0016 0x104c28d851f0106 0x14c299889b07ee 0x5321fbc70b006a) (w 0x3cf41ed8add062a 0x19b43348643074a 0x174c34f44139796 0x314c3d9451b8a4a))) (q (q (w 0x8346dc45d39796 0x1a560e2866d1356 0xc7c174820d1cdd 0x1fc0cb813d0636) (w 0x1a540e28ab70016 0x36e203fc14f0a4a 0x6fc28d84131e6a 0xa147cb413d8386)) (q (w 0x2a0a7c6bd100e 0x259403f419782da 0x53c3a581c5156e 0x21bc290813d0ba6) (w 0x212402983f70a66 0xc7a03fc70b006a 0x1af47a4413d8416 0x53c35e8486829f)))) (q (q (q (w 0x1fc01a888f1092 0x14cc2e6886e87ef 0x212403f83f7029e 0x1f1a03fc0350d7a) (w 0x19cc44d414f8cf2 0x104e77e8a2887ef 0x121e1958a53071a 0x173635e8a451131)) (q (w 0x1af42e684871131 0xcac3714487822a 0x1a9c7c645cd9132 0x294c20983888ba7) (w 0x173433b85d30656 0x454243827b050e 0x21bc42e86bd16be 0x1bcc44788490a66))) (q (q (w 0x1af47be838c8827 0x106c21a8f18890f 0x69454e8945082e 0x10d61a486bd14e2) (w 0x174e1b68ce70d3d 0x43459a84351c1d 0x1af40498f190af6 0xcdc36381bd1f86)) (q (w 0xdac1b485d3090e 0x224a21ac4af0d7a 0xe9c2b485d391ce 0x11a4244865b11e6) (w 0x12bc20d875f08be 0x362444a469587e6 0x23844ae8b1d0d2a 0x1d4c3ab88970efa))))) (q (q (q (q (w 0xe2c4ba86770e9e 0x3f24290843511aa 0x39c40c18b73095e 0x10d642484d30d7a) (w 0x226a34ac6bd0e11 0x1bce13d836f1dea 0x1a3c1de862916f1 0x32342da87671d6a)) (q (w 0x105428683330bfa 0x28043eb87810fce 0x19cc65588fb120a 0x9ec25786bd0d4e) (w 0x1af47e689048e13 0x1c2e143827b095e 0x19dc44b87011e75 0x1bcc384889b0e16))) (q (q (w 0x9ec2698895100e 0x226421a8285050e 0x1fc209853310de 0xd64248035111e) (w 0x12d42708edb0a75 0x3d6c4e187930972 0x32240d386fb1192 0x141c1bb89ef191a)) (q (w 0xf8203fc2810d7a 0x117454384df00be 0x1e1455d84bf07ea 0x19a44f786270ee6) (w 0x1d641e1838d064e 0x1a943bc87910f16 0x121435e81331956 0x226c283885d0992)))) (q (q (q (w 0x162c44a405f8792 0x8dc12381c5151e 0xc8c4a9837f0ad2 0x1d643dd838d064e) (w 0x1af435288fb1eda 0x17c33e8c530792 0x2174264833f1092 0x17e35e88d5006a)) (q (w 0x226c209c9ab112d 0x108221ac6710cea 0x1e441e184bf0736 0x27bc3c287750ef2) (w 0x5a635e850702d2 0x314c7828eef0389 0x3db441a81691136 0xa141408895100e))) (q (q (w 0x217402f827b050e 0x1af442481330d4e 0x13241e48435090a 0x5bc211405f806a) (w 0x847da81698016 0x27a44a98669041a 0xc7c18d814d0292 0x1324029805f0246)) (q (w 0x266448f405f806a 0x1af465586a50daa 0x10d646782688737 0x32ac08886d51239) (w 0x17c44c44bf8b9a 0xdfc177893e80bf 0xcac3eb86db04ba 0x2914140827d1eda)))))) (q (q (q (q (q (w 0x173635e86a50e72 0x197418684b90aed 0x226c17d82ef1f3e 0x12fc03f87b1191a) (w 0x44439c87d90b9a 0x1a9447d82870502 0x1af452287d70dc6 0xfea03fc32b0ca6)) (q (w 0x24404987071eb2 0x14ec2b48b8c85f7 0x1a7c31385010cba 0xbec44a85c10d36) (w 0x1a9c24384b9096a 0xcfc03f86711136 0x1d5c4ae875311c2 0x30a435e832b071a))) (q (q (w 0x35da17dc32b0d7a 0x225440384250b82 0x9ec14382851e76 0x1fc338889b05f6) (w 0x27dc1bf407f867e 0x37540d0823b019e 0x225c0538cfb1d22 0x382418f82df038e)) (q (w 0x26641c68333066e 0x32ac352878b0eb2 0x48c1e4833f0d7a 0x1af446a839b0126) (w 0x19d44908896814f 0x108217dc1230792 0x1dd425c8c890dea 0x27bc3bc8791191a)))) (q (q (q (w 0xa1414386bd06ee 0x3bbc5e1439b8502 0x2fcc71c43fb8d4e 0x226c7cf84a907f6) (w 0x1fc42e86bd0736 0x201c143889504f6 0x226a1cdc385050a 0x141c31383fb8d3a)) (q (w 0x33c26f86130a02 0x32243658897166a 0x382464682bd05be 0x1f5c3c587cb0666) (w 0xf2435e8cab0fe6 0x246c134448785f6 0x27940d3801902a2 0x32ac36a839b0126))) (q (q (w 0xe6e35e86a51332 0x121e0498091090d 0x69c1348163043d 0x321c0e38717090e) (w 0xe6c3eb8333063e 0x32ac35286d51332 0x48c17d80a704fa 0x1af41e4807f10ba)) (q (w 0x9a203fc33f0a62 0x1fc02f40a78e46 0x17e01a884900a6 0x8340108d150945) (w 0x19a418f814d1b5e 0xe3203fc9531c12 0x3b9c64386c7064e 0x1af43528b350eb2))))) (q (q (q (q (w 0x24e21cdc09105f7 0xda41cd84878c5a 0x19e442e884906d6 0x3dac1c4439b82ca) (w 0x42c3a78f190716 0xd6436a88d911f6 0x121c0b286790d7a 0x21bc42e86790736)) (q (w 0xd402f83c91092 0x121e33c886e8737 0x1fe09184c900fd 0x22622bbc2d51c11) (w 0xd4029839b00fe 0x24425f405380be 0xda452282fb191a 0x21bc42e816506d6))) (q (q (w 0x1fe1e486530d7a 0x1af442e832b0fad 0x121c1e4407f80fe 0x1fe424807f05f7) (w 0x3c6406783e109c5 0xe3419b81bd0ec2 0x1bd43c587590122 0x32ac3528695166a)) (q (w 0xda41b581650d7a 0x1bd475c8f9e8737 0x226c1cd8385191a 0x21241e481650d7a) (w 0x14c437836f06d2 0x3121cdc03500be 0xe6c43781650d7a 0x17c029807f0792)))) (q (q (q (w 0xd402f82fb006a 0x1adc1438a44806b 0x17e4d78faa80a7 0xc4a03fc6a71839) (w 0x1ac47df40c58e66 0xe6e35d8b5885f7 0x16ba243ce510cd1 0x146c11485c907d2)) (q (w 0xd7a25fc5310d4e 0xb1c562451b8b3e 0xed635383b48b9b 0x34da316c6a71949) (w 0x170c582469599fe 0x19c445546db8d4e 0xf4c6bb46e3917e 0x1bce6ac8f1f0b82))) (q (q (w 0x2102380c7bb18cd 0x28c442e42498492 0x132c07c81488e0f 0x1c26290869e81f3) (w 0x1882385c5030ec9 0x1a7a38bc61f1e3a 0x1c8e35385ab0802 0x532399cb9106bd)) (q (w 0x2a941c0413d827a 0x1a9c3918b128703 0x1d2e60c8e928e47 0x199a3b0c2bd0625) (w 0x1d841af47678c76 0x1e1621784fc8ee7 0x1d723d9cac11a35 0x1bd43b244338866)))))))) (q (q (q (q (q (q (q (w 0x24404981a10d9a 0x211630c86668f8f 0x16ac467c4e70d3d 0xea4247491b8d4e) (w 0x140c282876d154e 0x19d421c84df09c6 0x122c21d848c891f 0x2476170800a8877)) (q (w 0x21fa391c91b0e45 0x92c0e24035806a 0x34845e2491b8422 0x1a9448981af0366) (w 0x14c47a6888e928b 0x348435289131122 0x142437c8cbc92ab 0x25ee65e889092c7))) (q (q (w 0x265635c86af117d 0xad24d8c93910f9 0x1a7a4fbc1c10386 0x48c44749fd9676) (w 0x225414488069433 0x294e33989e49463 0x1a944aa8de91069 0xe4c01a4a5d9a42)) (q (w 0x173633b85cc94cb 0x2a220a7c14f12d1 0x8d451c800503de 0x266c31f85af0a92) (w 0x1a7c34d81c509ce 0x1a9c1c882ab054a 0x204a391c5c10e46 0x27d435a887b1d66)))) (q (q (q (w 0x99439286d51122 0x14a420085af042e 0x1a6c0e286490c7e 0x9ec15582a50d3e) (w 0x170439185330722 0x212469086a717ea 0x25a61fb886e8e47 0x27d629984d312aa)) (q (w 0x27d4298814f14b9 0x1c8c42481b3035e 0xd453281af0366 0x6cc0d787231eee) (w 0x355a391c03514ca 0x1fbc36a88911cf2 0x25ec41849f5925e 0x19e44484a399cf2))) (q (q (w 0x2a261c8803494bb 0x14ec2808a351259 0x1bfc46489ed0f26 0x27d629889f4946b) (w 0x2a662da85f11129 0x1e4c29d85010d3e 0x28f437f88c913da 0x2c1613d81b315a7)) (q (w 0x30b40d38dcf10b1 0x6cc69081af160a 0x28d451c4b379092 0x6bc59b888f0a62) (w 0x6cc51e88491a42 0x225259bc03504f6 0x2a2459b8b3b8d72 0x2552544ca650e46))))) (q (q (q (q (w 0x34844fa853309a6 0x25564ca8a3d12d2 0x2552102c2051129 0x6cc0d787231512) (w 0x1c8e01a884914ca 0x230a4aac1b316c5 0x21e24fac6770ce6 0x29964fa887d0cde)) (q (w 0x21ba544ca3d0fdd 0x19c41e44a5d94ba 0x19c44054b379136 0x16247d783609693) (w 0x132417f8d7f0afa 0x14cc0e289a312a6 0x2344474b599536 0x2d64298839316bf))) (q (q (w 0xaac15286a717ea 0x1ad444c4b598722 0x333c3cf853916c7 0x380c025814b0952) (w 0x62c294817b073e 0xbfc10b83610482 0x29fc6bf86490602 0x1a7c34d81c50a02)) (q (w 0xa94690827b0b82 0x2a6c4aa83910556 0xd4424872316b2 0x18a43bb84428097) (w 0x1db4052872b0002 0x2a9426f853908ba 0x23244e189a10f26 0x56420c841d0df6)))) (q (q (q (w 0x201c1e48963197a 0x348444c889b106a 0x369c2998d61166e 0x12c1c9808d1f66) (w 0x178c3538a9b16b2 0xd4424872312aa 0x3ca427a8e1a8003 0x6cc15a8bad0452)) (q (w 0x1a9c54d83930722 0x12e0008723006a 0x2052046c6711151 0x6cc5d444199692) (w 0x85c2da89288887 0x5447dc83631f2a 0x247a324ca35034e 0x1db63cf89991226))) (q (q (w 0x28f43248d610a76 0x14cc4a989e71a42 0x19261c8827b1536 0x21944508b051629) (w 0x13d47b2869c923f 0xd8c5f2835f09d2 0x16d47ca49298d4e 0x247c0d385f102a2)) (q (w 0x1b5451e85310726 0x99447587bb0e4a 0x21246908929042e 0x228248fc39104f6) (w 0x247c35c8865162a 0x85c13287250daa 0x9ec4248d211252 0x1a9c5af85310722)))))) (q (q (q (q (q (w 0x192429883930382 0x12c22183910422 0xd442487230002 0xc6c58d8f328003) (w 0xc7c73a8cd08097 0x1b544bd88348c93 0x20d2391cd210e4a 0x99a48fc89b1dd2)) (q (w 0xc7c0e38d210e46 0x2a6c42485330246 0xe4413d83930366 0x982391c0350002) (w 0x85c07f81c713be 0xbfc2d7831b0632 0x1a7c34d81c509ce 0x9ec42486a70b82))) (q (q (w 0x2782130c391054a 0xc6c18c80ff038e 0x6cc690839104f6 0xd400088490726) (w 0x1a944fa88709253 0xb543368da71ef6 0x85c7d481c50bee 0xa94298827b04ca)) (q (w 0x232448989770f26 0x6cc69081a90dfe 0xc7c32480ff0282 0x15243c645f78366) (w 0x255676b86691796 0x2552382c70510e1 0x25560e282ff05aa 0x25740d38f7b0e09)))) (q (q (q (w 0x1c94133497b8daa 0x25546d38d2112f6 0x98449485f7038e 0xe4413d8a9b054a) (w 0x41c981b31a42 0x1c8c2988849006a 0x14f4102897a84c3 0x348451e89950a76)) (q (w 0x23ac3dd895d0366 0x1a7c0e382670e4a 0x3ea4273804b0c92 0xad412582531e52) (w 0x3484391853104c2 0x2a6c1c881b304f6 0x435388490726 0x386c7944205806a))) (q (q (w 0x382416881c50452 0xd82130c6a70a66 0x3ca22fbcb1b09aa 0x17dc7098bad09ea) (w 0x81454d839104c2 0x81601a80010d4e 0x9863fe89631015 0x192641e89631155)) (q (w 0x224473c8d570a75 0x99c39286d512ba 0x28f413086490512 0x16ba130c9e71a42) (w 0x25dc13282171532 0x28f40d486ff13da 0x19b44f38d210d4e 0x46c0a085331d8a))))) (q (q (q (q (w 0x82418f80ff0246 0xe4413d82ab0422 0x110c55b88490726 0x601a8001040a) (w 0xc7c01ac2090721 0x192672e88a0840b 0xc7a391ce2f06c1 0x1cec34e47fd8282)) (q (w 0x21e24aac6451253 0x22b24b1c6750cf2 0x258e4b188730cee 0x277e41186791035) (w 0x28d63538bf715c5 0x41c26b84b108cd 0x39bc6dc44678962 0x71226bc1e30b0a))) (q (q (w 0x6d415482a312aa 0xc6a54cc3910726 0x38cc1b089af1bf2 0x2c161c88393036a) (w 0x6d254ac5c11529 0x2c561c98391055e 0x174a55fc793157d 0x143c3e985690ad6)) (q (w 0x23843c9889714ce 0x106c20b8677074e 0x2cd455086fd1192 0x22646978a9f153a) (w 0x2254083886f106a 0x17da550c81f0ba7 0x223a2fbc3911c66 0xe4c0da85f71542)))) (q (q (q (w 0x95c00088a5162a 0x14f2550c5330cfa 0x2a645504b4995aa 0x226254cc2570002) (w 0x2d6640f8aa1897a 0x3d5c44b80ff1e59 0x2d6441a83c91baa 0x6d415182a9038a)) (q (w 0x95c00083930722 0x13046794b5f9532 0x1914334869d0d36 0x6d415182a9038a) (w 0x2d7c29883930722 0x2a6612b80011532 0x3bba5afc1b1194d 0x15d40ec4b6b854a))) (q (q (w 0x76614485f304ce 0x15d6457816510f5 0x21ea5b5c6a716d5 0x64434f4b6f897a) (w 0x244c7a0826696f3 0x28f44fe4b8d9332 0x14e24fecb6b04a6 0x2fd47798b6b96b2)) (q (w 0x27f412b8001056a 0xe441c981b10f3e 0x1a7c66388d693fb 0x14ec25485010cda) (w 0xaac1088a3d0a7a 0x2e343cf87c513fa 0xe440d8827b1a42 0x2a6412b80010726))))))) (q (q (q (q (q (q (w 0x93c5b849fd90fe 0x141c44d4a9998ee 0x23125c8c53916e3 0x2daa5e1c82d097a) (w 0x2dbc40d4bc59206 0x95c0008b5896df 0x2fce1e4888e97d7 0x2fde45285311aa5)) (q (w 0x307640f8d2f14f1 0x2fcc60fc79f1226 0x2102614c2570002 0x53c4814c678a2a) (w 0x32a65c88ca589a6 0x2f0c652850716d5 0x329612b80011952 0x9ec654cd211719))) (q (q (w 0x103c03c4cc78f3e 0x1e6334866d054a 0x141c45f8b8d06e9 0x12a403c8a3d0a76) (w 0x1e613d8d211722 0x1e7a1bacca5198e 0x41c5294cc79952 0x95c000881f10de)) (q (w 0x6c4690889b17e6 0xe4c0d883750726 0x3de429c43758722 0x95c0008dab199f) (w 0x30a66148bf3090a 0x226c1b9844511b1 0x53c6a7886f106a 0xbfc18d80ff09a6)))) (q (q (q (w 0x12a45f58669038a 0x226a222cd4f0a72 0x207c437883500aa 0xa8c61484451a9e) (w 0xe441ba81b50146 0x15612b80010726 0x12a43368ca517ed 0x14f21bac2570002)) (q (w 0x8441ba8cc7147a 0xe4413d82a90556 0x5cc205405580aa 0xa945f984850a66) (w 0x5cc7a58bf286eb 0x6d41ba82b51ece 0x2c121bac2570002 0xdd40d8840b8bee))) (q (q (w 0xe4c02a82570002 0x141c5e143758722 0x2e4403c844596d6 0x2c1203cc2570002) (w 0xdd426980790362 0xe4c02a82570002 0x12c445340798722 0x319c4624375905a)) (q (w 0x11162228b908bef 0xe4c0d880010815 0xe4413d8ca904ae 0x2c1675888088817) (w 0x1e7a5c8ccbd1069 0x1e602a80790816 0x45fb876d0a79 0x2e343cf440b84ae))))) (q (q (q (q (w 0x348451e840b088a 0x2edc63082570002 0xaa415582090422 0x1e40e0839104f6) (w 0x6c41cb405580aa 0x3182205c2a900f3 0x7041048211176e 0x22546aa88928edb)) (q (w 0x2e3640f8899100e 0x1564fe805510fd 0xe441578d2113c9 0x24c0ae8ed493fb) (w 0x279459a841b0122 0x27f45f5c673112a 0x14f443781070ce6 0x21bc33988fa93fb))) (q (q (w 0x27f64fe8c298f26 0x1fcc59a89871661 0x30a429c4b31820e 0x179432d49fd93fa) (w 0x17963f988e11576 0x3d424fec9fd1135 0x712614cd21147a 0x30444d6855f15ce)) (q (w 0x319e35482df176e 0x30fc652c5a514f5 0x4ac654c7c101be 0x27f625889fc998f) (w 0x339e31b873b1e11 0x21ba679cd2f1669 0x225c6798cff8cee 0x2fd46148c3119ce)))) (q (q (q (w 0x12c4242813313fa 0x14045984ce7820e 0x1545744b319506 0x12c45984d138706) (w 0x30a461885d29663 0x339c08384b10a9e 0x27f41c180550cfa 0x94c38481b48ba7)) (q (w 0x27f61c983910546 0x3142673c4690fa5 0x70c3254d15811e 0x175c2e08df08c97) (w 0x30442a38c6a9a9f 0x1542e98c6704ae 0x348a633c2570706 0x19bc5984c6b8962))) (q (q (w 0xe0c02a889b112e 0x3292598cc6b18ce 0xd840a88b33085e 0x12c416f86a91c6a) (w 0xd840b98b149667 0x319e5fa864b1c26 0xe44635ce3315b9 0x15412b8ae9194b)) (q (w 0x41c2588c290706 0xe0c02a8b3318ce 0x174e09985d31662 0x36241c981911629) (w 0x2fd43258e1306c2 0x174c2338890962b 0xe0c02a854e8ba7 0xaa41558c289663)))))) (q (q (q (q (q (w 0x12c408385d30722 0x129c0178cd48ba7 0x23dc5b54b33863e 0x13dc0a88501034a) (w 0x34bc0d248f789fe 0x348e6488afe98cf 0x5442808ad50a75 0x355627f84f715ab)) (q (w 0x25ca6bfc5d3111d 0x6941db88c91976 0x23dc0a885011b82 0x4947628a4909ee) (w 0x2ba459980ff024e 0x1546bf8973889a 0x6d265dc1330706 0x35fe1c983910552))) (q (q (w 0x19a433384c50b21 0x21bc46c88909b37 0x375e3cf89131b9f 0x30a40d88d610a72) (w 0x164407f866d0952 0x366c6d78dc11666 0x175c12b8add0726 0x37a61c1805515d2)) (q (w 0x8ac2d882530721 0x383e00581c51bf3 0x38be1c882510339 0x6d2725c2a30721) (w 0xe4c72585271c5e 0x1294268839f038a 0x1744093831f005e 0x35846eb8b6a9cbb)))) (q (q (q (w 0x149c0e28e2f1baf 0xc7c1f28da501fe 0x39740f9800b1c1e 0x2b7416a861d01f6) (w 0x1aa46f48ae904ae 0x1124228838300aa 0x32ec2e9888f0266 0x2f0c7758d529c1f)) (q (w 0x6c451e8c2916de 0x2ccc07f83931bae 0x37a4707838300aa 0x223c09985d715d2) (w 0x15435485d31976 0x354c1374de98706 0x22c2137c4451162 0x23e413744459362))) (q (q (w 0x102c61448f99a42 0x26c65718d7f0952 0x23e647c840b1bad 0xe0c02a87f91362) (w 0x26c60f1831f01fe 0x269425485d71851 0x15435481bf0632 0x19a26ebc0ff0706)) (q (w 0x852707cdaf1bb6 0x12a461482ab0b16 0x37041db8049093e 0x49c6eb83151c1e) (w 0x1261c1805501fe 0x2ccc1068daf0ccd 0x1246e0c31b063e 0xe0c02a8d7f0816))))) (q (q (q (q (w 0x1e46bf40499362 0x3fc47c49b18552 0x153c51848f98092 0x9bc3cf899904ce) (w 0xc7c0e389b11a42 0x1241c1805511f2 0x174c099888f1bd2 0x59445840499976)) (q (w 0x101c29348f990fa 0x2ba470883909463 0xe0c02a82570092 0x70c15a83908093) (w 0x95c6898adc9977 0x6c42a78cba9aff 0x229c4388ee9106e 0x153c6cd4dd784ae))) (q (q (w 0x1546eb8d9b95d2 0xba417f83930706 0x174c6bf82bd01c2 0x294c5e14dd78092) (w 0x4cc6148d2116de 0x1e4c7bc8b6a94a7 0x6c40998c671192 0x15412b854f1976)) (q (w 0xe4c6eb80ff0706 0x35fc02480e105d2 0x231477488409aff 0x35fc18f4dd790f6) (w 0x22943bc889c9bd3 0x2a0445d489d914e 0x247c4374e0f917e 0xaf41c981b1123f)))) (q (q (q (w 0x32ee12b8cbb0636 0x33ba4fac9f511f5 0x344c0f980071976 0x1246bf82571bd2) (w 0x2fac44d4cbb9662 0x2fae29c853d10de 0x2fac3c989f510dd 0x106c76a889a93eb)) (q (w 0x1740d34beb912a 0x1a9436a899904d2 0x2fac5088091125e 0x241454181010206) (w 0x33c24faca6513ea 0x28463e0831f005e 0x17fa5f5c1c11a61 0x1e4c29e84150bae))) (q (q (w 0x223a677c1a91192 0x3fc67887c11666 0x15412b8d2119de 0x26c45f585d30706) (w 0x8340f081330556 0x12465d81c11b72 0x27d407f8a5299df 0x33bc09989b11afa)) (q (w 0x1240e08db917d6 0x1f0425049f59976 0x23c4f280ff19e2 0x8346e1866d1026) (w 0x70412b8db903c2 0x29944d884a917d6 0x15465d89f5097a 0x27d602481330706))))))))) (q (q (q (q (q (q (q (q (w 0xe420a9cd0102a5 0x26b40e24a539c66 0x32ee78b839097d7 0x28f429e879f1332) (w 0x383c45e4cef9a42 0x30a412b8ca49a63 0x2cc468989f501fe 0x7147258cee994b)) (q (w 0x2b7418f82d1038e 0x2cc468989f504ae 0xf5c5e84ca5994a 0xb4463085910742) (w 0x7047314bd195ba 0x37a67bc8a829aff 0x30a4707c2a90721 0x32941028b3101fe))) (q (q (w 0x38be337889a994b 0x1e4c47d8e4b912e 0x30a41548079199e 0x344c5e88aa080f3) (w 0x27d402482571662 0x2b8c44c49f5994a 0x36cc6d54e5d8952 0x19a432784730952)) (q (w 0x12a41c180550cda 0x27d472e8aa10382 0x4cc0248ca5097a 0x11ce47d89fe8093) (w 0x20d2327ce071629 0x22424fac8911eae 0x27d24ffc86f02ca 0x223c6148c3112e6)))) (q (q (q (w 0x4cc07f838300aa 0x24ba4b9cb310ba6 0x2a866e786d514ba 0x712536ca6d10ed) (w 0x2ccc6d78c1b006a 0xe0c02a85d3111e 0xb5418f8d130092 0x129a01ac9730636)) (q (w 0x35ea4b9c4a11c82 0x15ac2394b158c6e 0x12a44d58b589837 0xd60248133006a) (w 0x27d66148c3113e9 0x2b746cd82ff05d1 0x834249866c994b 0x7047628db909ee))) (q (q (w 0x1e4c29c8501194a 0x27d46188c671192 0x3fc09381251852 0x124e1c1805504ae) (w 0x370459987c11949 0xe0c02a82570926 0x329651582e88927 0x13ec03580650175)) (q (w 0x82c104800b1d8a 0x1054652831915ba 0x1e4c29c853d0a02 0x27d46188c671192) (w 0x3fc09381251852 0x27d61c1805504ae 0x17bc43786771be9 0x16d43cc8a6d13da))))) (q (q (q (q (w 0x1a6c13d85391506 0x36bc65283910a02 0x27d418d8b330f82 0x223c249838300aa) (w 0x2b7400382e88927 0x19146dc820d03e6 0x12a45ac866d0cd2 0x174c09982570926)) (q (w 0x344c01a8b310092 0x22b47ab883e806b 0x124e6ab887285d3 0x174e5128df70c99) (w 0x169453d87c11ee9 0x38d416f836100e2 0x71c677464d8d52 0x20fe18d831f1c66))) (q (q (w 0x3fc61482a918d5 0x20fe12b8391107e 0x6445d648ad9a26 0x38cc70981b517a6) (w 0xe4c336821115ba 0x82470949f58722 0x28961c8831b063e 0x22b425489f516b1)) (q (w 0x2cc409982571a26 0x14da01ac049006a 0x126497895d0bca 0x1f6420b841b19cd) (w 0x23ec7408a8315b2 0x35fc0a941338ad6 0x14b414489b28a6f 0x94c15a45e5811e)))) (q (q (q (w 0x21dc774883c915b 0x1c1458249b3917e 0x27d60ac88728e0b 0x141c0244a6d9062) (w 0x209c41488230c52 0x29f2024c82d1056 0x23c7a14a7d8236 0x76600c81d8960b)) (q (w 0x2794133821b0196 0x107c1448b05034e 0x1eec2a58305011e 0x266449786d511f6) (w 0x27dc1c84b058d4a 0x17dc593881298d7 0xd440f45f7917a 0xc6c15e891e964f))) (q (q (w 0x2a6c48fcc2901fe 0x1e4c6e2853a994b 0x319c6fc88c900e6 0x52c07f811f19a2) (w 0x36bc6c38fb507b6 0x28f456e81c50b22 0x19b454d8bf90cd2 0x1542a78ca50952)) (q (w 0x344c59382570706 0x339c108839099cf 0x153c65284a90cda 0x32961c18055164e) (w 0x31ac673cd7d1b71 0x15412b854f194a 0x205a652cd130706 0x2b7415e8ee91862)))))) (q (q (q (q (q (w 0x26c640d882d1362 0x26c4677c1b30725 0x344c01a8257194a 0x107c14485f29363) (w 0x153c4134ca58ad6 0x19cc47d87bb194a 0x20b441587fb104a 0xd41c180551036)) (q (w 0xbc0748cf09aaf 0x382425284a1063e 0x2a6c6ab402f8246 0x247a678cd131362) (w 0x329248fccf11662 0x25ec404889f0f86 0x71c0f982611c46 0x375c2578a19063e))) (q (q (w 0x95c56e82bd1366 0x12a4689838300aa 0x12bc6eb47c39a42 0xc7c18c8a19057a) (w 0x355c3e183910412 0x33c45988d131362 0x12bc2fb47c3923e 0x12a40178a9b0e0a)) (q (w 0x299449786d5123e 0x15412b8b310f86 0x344c4d88d570706 0x17de6908264805f) (w 0x30c440b89351dd1 0x20b4339892f0daa 0x1c1601780351036 0x1c123e1c56b0f7d)))) (q (q (q (w 0x762017c02f19de 0x69c133816102ba 0x23c144841f13ca 0x1fea0ecc92f0daa) (w 0xe44618827b118e 0x20943dd8ca48e0b 0x13da48fcb0511f6 0x82418c85991b5e)) (q (w 0x148415a869d0d3e 0x20ac48f89df13fa 0x15412b86a91e6a 0x2cc4413881b0706) (w 0x2a6c61887fb0722 0x19b249ac035005e 0x99c25488eb0e02 0x23c6dc81c70bca))) (q (q (w 0x247c41545e5883e 0x24d441486770bca 0x30c413d87fb13ee 0x209c40d82570722) (w 0x179601a8a9b1662 0x1eec4cc8ca503b1 0xe5a0ecc8fb0d4a 0x26ac60a8b150ffa)) (q (w 0x13247c78b208e03 0x1c042c185570996 0x226473789ab0c6e 0x1543548b270a9e) (w 0x2d22017c02f0706 0x34bc6778a3d1a42 0x132e5988b270bca 0xbc26584af111d))))) (q (q (q (q (w 0xaa401b81f28997 0x9840d98397028a 0x71c224844d13ba 0x48c704831f1666) (w 0xe0c02a84cb04ae 0xbc3298b270bca 0x3122017cd131662 0x236441c42618512)) (q (w 0x25141c944cb953e 0x33fc44b4557964e 0xbe01785570bcb 0xe5c0a0866d1131) (w 0x3044708831b041a 0x344c12b82df176e 0xe422abc02f164e 0x95c29b8bd10eda))) (q (q (w 0x344c2ab8899005e 0x155e21e86ee8a6f 0xff45c18d0f161d 0x1e625780788e03) (w 0x6cc50c84af1851 0xc6c1cb80ff0bae 0x95c16f8e110d52 0x344c29b838300aa)) (q (w 0x33023b6c02f164e 0x2c37f8e7512ee 0x5446908073034e 0x294c13d825317d2) (w 0xe4c1c88229175a 0xb444f48a9b038a 0x1db4689825715ba 0x28623fec02f164e)))) (q (q (q (w 0x14dc10280ff00f2 0x2cc459387fd0eda 0x8164a5826480f3 0x38442af8b7717d5) (w 0xe4435482df176e 0x1a7c0c883628a6f 0x193c15a88ad0496 0xe4c0da83910a6e)) (q (w 0x19b4254883e8abf 0x32c377464f805e 0x6a433a81d300ba 0x23ec1338705034e) (w 0x1f143dd89991226 0x2094327882b194a 0x2edc41388291a26 0x157c10482110556))) (q (q (w 0x6d43fd8183011e 0xd41c1805504ae 0xe4c1c8827b067e 0xd8a2afc02f00f2) (w 0x3484125869f15aa 0x1fe415a88ad147a 0xe441c1805504ae 0xd8a327c02f00f2)) (q (w 0x92c34f87059c92 0x193c0a982b5115a 0xe0c02a82570a6e 0x1e42af8a9b0722) (w 0x2ae44964153805e 0x2e5c0d38d550dfe 0x28f469081511c7e 0x16d42cd859906c6))))))) (q (q (q (q (q (q (w 0x3fc0a0866d1a6e 0x9ec3548a250632 0x6fc0e08a9b0726 0x157c1048bb70422) (w 0x54c155838300aa 0xbe03c802f0722 0xe4c01781b3103d 0x12c4450402f806a)) (q (w 0x12c44384035904e 0x12c441b40799036 0x18a456c4153902e 0x25cc5868c90856b) (w 0x13229bc44d1c46 0xf5605b80bd07aa 0x38022afc2131bfd 0x954750464f84aa))) (q (q (w 0x1ff62988e228edb 0x31da3ffc2570ffd 0x177454c48378bba 0x247e2c28a34907f) (w 0x380a496c5dd15d5 0x1aec495493581c2 0x16de35685b69257 0x360a4a2c5e11ae1)) (q (w 0x1a9c6ba494b8d66 0x12fe5d184be92f7 0x1c024d8cbf51afd 0x1ad447847018012) (w 0x26ce35c8c4891e3 0x2b2a3e7c6af0f9d 0x390c1b149dd8d5e 0x28d635d8f8093fb)))) (q (q (q (w 0x2992529c6b91a39 0x70426b47018e02 0x291635b8a4489af 0x10b24c0c6af1301) (w 0x2904479442d8742 0x71254cc8951126 0x15ac4d94ab9849e 0x113429b8cd49597)) (q (w 0x2b560b983608a6f 0x20a4575c6771035 0x200c33c880a960b 0x11cc5408dee961b) (w 0xc641048adc9503 0x2c560478cbc95bb 0x22644498d0d103d 0x1ef44794b27912a))) (q (q (w 0xb7400547bd9296 0x2dde25788709663 0x37d25c1cdb51091 0x16b2540c4731502) (w 0x2a046984bd18bbe 0x229e25788a69503 0x122a5f5c1331171 0x22fa608c8711d0a)) (q (w 0x3d4a614c8bb0cde 0xbc5c14c49883e 0x32460e08f3e98ef 0x21222f6c5b90bd9) (w 0x113427b4ca5805e 0x33060ab8356997b 0x21cc4188b151005 0x21d433c88a8962b))))) (q (q (q (q (w 0x144c04586cc99e3 0x343e33b887a9a1b 0x2ddc43d4d139182 0x34766db81c496ef) (w 0x395a698c8e10fa5 0x1b547594d5585ba 0xc64135835e9aaf 0x9ac6f94d719c26)) (q (w 0x11341f388f69aeb 0x2e6e0b88b9a9aff 0x21dc43a82b510f1 0x395a6c1ca6510fa) (w 0x2d046b24d9b85c2 0x341a6b2c07504ea 0x235c3ec88290ad6 0x23ec25e88d11786))) (q (q (w 0x11e44b94d079502 0x30e417081250c46 0x4944da497388a2 0x370619c8b289b5f) (w 0x2fc05d807b036d 0x375e4528a989b8b 0x22226f7c20b03e5 0x375a6fac88d056a)) (q (w 0x2c38088fb0fb2 0xce423388828e03 0x126452889d0092 0x2a04024817506c1) (w 0x31dc38088a505ba 0x22764708a988093 0x28bc28085390f2e 0x98a071c3fd01c6)))) (q (q (q (w 0x22743904a2f9a52 0x38c18b81c7145e 0x30a40ba8367042e 0xb7463b804907fa) (w 0x12645287011092 0x209c4168f0b1039 0x22146fa888681c7 0x209415a8828862f)) (q (w 0xc5c19c8827105a 0x1c0653282b59502 0x1264528c770092 0xce441687791045) (w 0x22941fe83171a0e 0x2c1f38d08913b 0x2b9444e4d09913a 0x18a44794ae59a12))) (q (q (w 0x209c41688251052 0x5d444e4d098fb2 0x31dc57282dd18ea 0xce468440498092) (w 0xc5c4528d0711f6 0x1245328c77114a 0x1aa466389208093 0x3c2c441489d8092)) (q (w 0x53c5f5877910e6 0x226c785887e95cb 0x14e43c9877d1822 0x13fc27d842f0a02) (w 0x31dc3008ae507ce 0x3b62608c849114a 0x22fc43b88270672 0x227463b8c11110e)))))) (q (q (q (q (q (w 0x23b440f4c118092 0x22945728171199e 0x544424888f0c02 0x1434317857291db) (w 0x11cc13e8e8107e6 0x2dcc3398d951202 0x22cc43b88270672 0x11ce4248887117e)) (q (w 0x227423988ed1821 0x15ce63b88a50092 0x14e43cb88e1164d 0x188c31384f90a02) (w 0x333a3cbc2e108a6 0x2c3cb816d183e 0x21242398ae50ae6 0x227463b888f0c02))) (q (q (w 0x1266da88a50092 0xff42b9c17718dd 0xad615a800b0f2f 0x341c3ce82f51da1) (w 0x207433786290736 0x2f0c46b88d31052 0xad425e84b50972 0x12463b88491aaa)) (q (w 0x358453a42b59b6a 0x295c0a8817702de 0x19c46a9479d8016 0x295c0a88177166a) (w 0x3fc3ce8bc30016 0xad416f89730636 0x38c5b742b58092 0x36d43808849097a)))) (q (q (q (w 0x3fc47b40e398ee 0x25cc005853707ce 0x11cc5728be3089a 0x124071860118ee) (w 0x1266da82b51092 0x1d945b98c85184d 0x23ec4f6874f0b6e 0x234c40e8da10ce6)) (q (w 0x12e45b78bc311ae 0xad402484bd096a 0x19bc18b404998ee 0x2a62071c88d1112) (w 0x2c3cb88fb0fb2 0x235215ac04913d2 0x3aec75a89ef191a 0x196c2b883179506))) (q (q (w 0x12845d9831a88e7 0x220431485378246 0x17ba32dc88d1112 0x105c32c83371bbe) (w 0xe6c49d892b05ea 0x12a432d82870e03 0x212425c84b5095e 0x1f2447d87bb0e9e)) (q (w 0x14d41fe465b8fe2 0x14d663b865a87fb 0x385c45d85370c91 0xff43f887c90a6a) (w 0x36d415a84a90092 0x1a0433f8974856b 0x14d679c8a5687fb 0x12415a89e90016))))) (q (q (q (q (w 0x2b643158762856b 0x105c20d836b037a 0x3a041cd88b91186 0x385c23945379e16) (w 0xccc29b88bf1166 0x360c0718a81066e 0x31dc47d87d91092 0x2822071c2b514ca)) (q (w 0x27643148613038e 0x11ce442888d1112 0x23ec3dd874f0e01 0x14de14384b9096a) (w 0x1ea43f887c908e6 0x3c9a239ca650fe6 0x184c1c589a90586 0x21dc70b88bb06de))) (q (q (w 0x10bc2398887117e 0x48c25284a1074e 0x12a425784b9111e 0x1d3c3f387c901c6) (w 0x31dc42488fb0fe2 0x36d415a8a650092 0x1a2c6c2887481c7 0x2a0c3dd8beb1e16)) (q (w 0x21fc30088fb0736 0x25d2239c84918ee 0x21d43de86850d06 0x21f21fec67307fa) (w 0x21fc14383fd07ee 0x38c63b84731092 0x308a1fbcdb5056a 0x2c1dd83e702e2)))) (q (q (q (w 0x22ac1408bd9062e 0x2dcc6428501107a 0x1d3c5418ab50ef2 0x212443b867311f6) (w 0x25c03d80bc862f 0x2f640058a3d035a 0x105441e88ab04f6 0x2ad43bc8b730a02)) (q (w 0xc5c3398a831d02 0xfdc44388bf10ee 0x38c15a804918ee 0x74c0b386be817b) (w 0x16dc4ec84df0e56 0x24bc4f689090f16 0x15ac6d080510a0e 0x2234436800b1106))) (q (q (w 0x212429b814f110a 0x10bc61c84b9096a 0x11340a784a5074e 0x12bc44781230942) (w 0xad407180bd0952 0x59e6da8c770092 0x90c1f881cb12e1 0x18bc3498553070e)) (q (w 0x1f9c3d486550cae 0x23ec3f987cf0e9e 0x12e425a8849150e 0x141c43b836f1166) (w 0x221c45f88ab1b6a 0x11341d3814f02ce 0x48c25084a5085e 0x2f425484af111e)))))))) (q (q (q (q (q (q (w 0x31dc02482b501c6 0x2f663b887e8093 0x224c5948339103d 0x36142da86a081c7) (w 0x2f4071884882cf 0x22a46ea88b481c7 0x2d6407141cb9076 0x74e33a889081c7)) (q (w 0x2a15acb3106c1 0x38c637831793d2 0xba40e98b34870f 0xfc607f8e3505d3) (w 0x1eec313850102cd 0x59e47d8ad91506 0x44c44b848f1121 0x14442482f705d2))) (q (q (w 0xba471f8b3285d3 0x36143dd877d0f0e 0x5444248be90b6a 0xd7c039817702de) (w 0xfc449081cb00e2 0x21240b7817700e2 0xe1c0a880bd0092 0x14e423487628397)) (q (w 0x1d3c3c988f3146a 0x232420b841b11c2 0xba60d28a9d0dfa 0x72e07181cb062d) (w 0x6e218bc1d3112d 0xad209ec13d0a16 0x7cc18f41b998de 0x128422c8475027a)))) (q (q (q (w 0x5dc50c892105ee 0x212463b800902de 0x5d40b582f6827b 0x3ccc490800b1aaa) (w 0x12a425781b9027a 0x225407188490396 0x5ae486838a827b 0x13ec217850115c1)) (q (w 0x2a841f3816f89fe 0x38c091888f095e 0x1c2a071c13d01fe 0x14e436681b98836) (w 0x72e25e81010a7a 0x6b403d81870565 0x105428085091066 0x2b1a0c3c53d0a72))) (q (q (w 0x1f1c4ec80cd04be 0x12bc25a84b9073a 0x24c0e5881d030e 0x1ea440289390112) (w 0x76437a87930daa 0x2abc47d892f0fe6 0x21b4441867902ca 0x61e0288849110a)) (q (w 0x377a0b3ca5d02cd 0x361420b83370666 0x1d3c3dd893b1256 0x76614388fb0736) (w 0x59c25a84b914ba 0xa1c47d893a82cf 0x61c0b3889285ef 0x4f44248c77060a))))) (q (q (q (q (w 0x2e2441a41878092 0xf9c27d85010a42 0x17921c3c28710de 0x223c0ec84a1089a) (w 0x12a425784b50972 0x25d21c3c849070e 0xe76280852113aa 0x61c43f83871125)) (q (w 0x4f40248c7701c6 0x100c0dc853c81c7 0xc3738119095e 0x24c04881cb0d9a) (w 0x1bd43c986d51272 0x59455788fb125e 0x48c4da40038cf2 0x4cc3158ad88233))) (q (q (w 0x1f0c20d81d9096a 0x3c641334187850e 0xde43cf81bd1332 0x124c418853912ea) (w 0x3cc0d681448373 0x143c10c8970828b 0x20e41b68b8902d6 0x37bc0a281b90cf2)) (q (w 0xb8408d831d038e 0x2c344ef800b0186 0x2fa0dcc84912c6 0x83455683dd0286) (w 0xee4075804503e6 0xb842298d11063a 0x19dc44b8a631d1a 0x2c050886f100e)))) (q (q (q (w 0x106c0dc881f1e66 0xcdc1998415082e 0x2ca4130879b0672 0x21240c3856b050e) (w 0x30e400540458cfa 0x36bc00540eb92c6 0x12a4257888f01d6 0x212433e8187008a)) (q (w 0x21d41828002808b 0x2092001c8a90186 0x24ac0cc8339035a 0x3a043a789d5120e) (w 0x13e406e88fb0736 0x223a075c287073a 0x12a425788d10232 0x223a001c00301d6))) (q (q (w 0xe7425484af1872 0x22a445a845309f2 0x2c00186790cee 0x4f4024804510ea) (w 0x212405e828701c6 0x12bc250888e8007 0x61c44940458952 0x12443f88490cfa)) (q (w 0x59c67840bd98ee 0xce4174881681c7 0x2afc27b40eb9652 0x29c40d2842f1192) (w 0x3fc0758123111e 0x2ab46f780ba81d7 0x10540758807063e 0x5442b582610f36)))))) (q (q (q (w 0x5c40328073050e 0x21fc03580bd01c6 0x31dc0248849027a 0x2c12075c8930006) (w 0x46607f81231afe 0x1284252844d1421 0x12bc25e888f0232 0x2f407180eb0952)) (q (w 0x12409e887f1092 0xccc0dc40e398ee 0x105c20d8339066e 0x114130879b1652) (w 0x33c406f80e70ad6 0x3ae42482870016 0x1d4a08cc0df0015 0x2e241c5850f1a62))) (w 0x21bc41a867706da 0x105c20d81970ad6 0xa1c33e856b0f36 0xa1c8491126)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(1,337599989490948412763958039068999634854001),(23,106115154051119),(26,1080981568514555993),(34,999914576064487513),(35,954875282531164297),(36,5111781310923742174502445749633145),(37,100617260572810),(41,4501550551666811920431),(42,1004403330808021039),(47,102816619577490),(54,1071953480082833547),(58,1094495120404078731),(59,61057026490673648194666635),(60,963872585039945786),(63,1085490119702847633),(70,1035947769452257382),(74,1697181528371671154694),(78,11678122127),(79,7896075758342134489233),(82,63140926257734657715737494368144728136),(83,4722915947865526550542),(84,1445703312900284454),(94,337599989490948412763957948993708149907569),(98,16624574905800796888285198),(104,1094477524325580934),(113,337599989490948412763957971515005224296561),(117,172126713578339521056103029326044516125064367468060737),(118,1032496701380274194640586121242),(119,282277532887434866873424109578),(124,9187437903399454187670),(140,85222285721734),(150,1657386792527913033),(151,9335146994218279608473),(153,316950131259015956098381045848),(158,41210936217156788815089842547479019641),(159,3209981193196400885774),(161,189338087621517270375827132197625460581536738778480705),(162,5792966772361025167496),(167,138553096355963),(169,963856092365529116),(170,3210026233591258021926),(173,12765561280206010277917),(180,6899906534668695126150),(181,38688024574640084908064806),(183,549711573584510973498450698262),(188,102265051635847),(190,119859250954395),(191,3383607),(197,119857237680263),(198,136905372786904),(222,222104838832168),(228,11437526291494759424041),(231,995398333932773533),(233,14630740083),(255,891425031574052344718489616454),(258,216198623455821838),(270,1918668573440794230794),(288,9335115473419337425074),(290,100617059377302),(292,9150404801458388541468),(311,12987642871351694524544),(313,792729752825872427),(344,596758433787095266784433242256),(345,4868293345967603203088656224075916),(346,842273745968119942),(347,1080969475564880016),(348,37783470306985982367899704),(351,17833685210871661313736710),(379,38690127778219801409232943),(381,562999985562935343),(389,981902378725490711),(395,16242131067),(406,767614100285683728870908674075),(413,102816485367922),(414,1049458024551973016),(418,91276150149420264703877134),(428,8681188259887607844023986186043407),(442,1135024764043100249),(447,37478951172067865624117276),(448,57495520284459820070003692962251505690),(461,549501281308737583),(474,8523413698179507732623),(480,4612104892779514535976),(484,14967038042),(490,435805674616520401644369838214),(501,14228717645),(509,16376365180),(513,576511335945920571),(517,106114214764689),(519,134702188298408),(521,139104932790386),(524,1135026962529476624),(529,842273746907775115),(533,16107839632),(534,14295900304),(536,1071969424813547693),(537,284752506234715910802440798214),(538,1616818107568144398),(541,6936839127603273488371326264623110),(545,106114214731921),(546,10552672637127211581454),(562,517250467903362317216321232516758247145544),(563,70374851797017),(573,986391133134340230),(579,76171514087164425658622131),(607,9335056922223987499165),(613,1288149350664855574),(618,120409073868934),(619,9335174024610325127337),(621,6287707926264115781526423093952522),(649,224306613780509),(652,1139544312226996437),(653,130307363135666),(661,138553297944732),(662,193521630511121),(666,133603213631627),(671,36574175471424533738758161),(679,1974494),(682,8892402621749917253808),(683,2332699959924212464562009437978630),(687,128103306305670),(694,1558314196654506013),(697,14698373259),(698,1117012566838542363),(699,1094492919233421465),(700,36271648864101102147436584),(701,213858971246598),(703,1085497817962438868),(713,9150670557827942711496),(732,37783101318056363772248104),(734,4132561606655254822952),(735,7464233779847732961745848897241160),(742,4722884429816101527578),(744,119859250946183),(745,74962440810696296556298390),(754,16241868923),(758,34714767393886930482439828955750449676341016428584),(762,15906709713),(763,1360166255524700202),(769,62480977221478982315131242146811019302),(775,7545972485668694533214476157222994),(790,1017936125963354250),(794,8276139231400154668476577471692850),(803,1121531011081502901),(804,1117024663345430617),(805,1139547061408899245),(806,133605562474679),(807,130302598029450),(821,136904768684149),(829,14610379820359375077434),(842,1139547061408858291),(850,28992077946),(863,213856219643910),(864,38690090808156164995727385),(865,216055242899462),(866,218254266155014),(867,213308745809960),(868,34456525915544702910005266),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,3449143),(873,3023169),(874,3514655),(875,3547451),(876,86745150486849544346501212),(877,1085490119501545617),(878,1121530463943147702),(879,9298276039463032750258),(880,126456051392551),(881,1135039062123438192),(884,3449113),(885,3514649),(886,3547417),(887,27202970889757340920266758),(888,837769592356388891),(889,16980517040),(890,576527828620255258),(891,194069641224206),(892,157788509274192),(897,19261292666),(898,8929287102696068038812),(899,136351656190009),(900,139104060399773),(902,3187015),(903,1004405532986228875),(904,162181455118376),(905,132506319167658),(907,9003105606937009897652),(910,1445758287944736782),(913,981887535050621074),(915,316946806048744545341571121166),(916,34456378341592113233592338),(917,213310893555784),(919,3055923),(920,1589801458478759958),(921,9335147005764091469994),(922,1400676665629884454),(924,3547447),(925,1121530462466654360),(926,869293696008708268),(927,1094505566838562986),(928,3383611),(929,3416379),(931,113643749955257344559865881),(933,1139547609419579561),(934,9335169514413695000733),(940,3547457),(941,3252579),(942,3099395317538511470598),(943,37480131907821365445066780),(944,1396214294466838550),(946,224306009833544),(947,136905507012789),(950,138554573168781),(952,130857722667147),(953,11437823592292419944470),(955,3187027),(956,8389353560),(958,3383639),(959,38689869393186286190911510),(960,3514711),(962,990912328102002771),(963,3383643),(964,2842911),(965,3514715),(966,132506319544525),(968,8389353552),(976,11806492703664504242205),(977,8892402621749313249456),(979,3383655),(980,3449191),(981,11585073225236054728730),(985,73451025209694036388372614),(986,134702725243034),(987,4132561611054912176172),(988,999920078253432971),(990,36574286196933771584536624),(991,4722915984153571360816),(992,14161469587),(996,3416435),(997,3449203),(998,1121528812863652044),(1001,62476312257366017395436919340032163912),(1003,576527826875285560),(1005,4722911482202406191160),(1006,38689795678261536532955184),(1008,34456525915544701768908806),(1009,38690090862199362336251929),(1010,9298262516566905512115),(1012,25569525882),(1013,133605831188693),(1014,133605831123122),(1015,70376932212816),(1016,27918336122),(1017,28186771578),(1018,28455207034),(1019,4722915970408535080982),(1020,16175128798),(1022,1094495120471548039),(1023,1080969473349263407),(1032,9298248963432396005392),(1040,117659959230487),(1051,133606166577322),(1055,133606166577325),(1058,1121529913449144499),(1059,14832836817),(1067,9298028305192797995054),(1071,8486186851289478258711),(1105,136905372663977),(1106,136353804386393),(1107,1135024762164027481),(1110,8855504605810728960144),(1123,1360113478899417105),(1124,3383583),(1125,2629919),(1126,132504104575136),(1127,1139540463063883979),(1131,1117024659184681049),(1132,157236270161942),(1133,1589841041568497712),(1134,1292603466162044976),(1135,12550815771),(1136,3449209),(1137,3088705),(1138,1117012018828288152),(1139,133606233923782),(1140,119311441690777),(1141,3383599),(1143,4464621029225822355481),(1144,544999332492476472),(1145,13872496542763753201752),(1146,1035947773545725979),(1148,1135026965348057115),(1149,27717009530),(1150,1116998270905163831),(1151,8781438404139701903502),(1152,4722915988552423243832),(1153,23690477690),(1154,70376932180048),(1156,3481959),(1157,25301090426),(1159,1121528814339891369),(1160,9150679567226287751366),(1161,3547423),(1162,1071959527396786318),(1163,4575283464424284061736),(1164,11142297321521979711530),(1165,128105185681579),(1166,1094475326778589318),(1167,9187519004481060266153),(1168,133603213631638),(1169,100617059221639),(1170,100617059246215),(1171,9335147008512400974026),(1172,1139547611298709656),(1173,1441214007528063023),(1174,1094502268303753416),(1175,28723642490),(1176,1292558934397468686),(1177,8855139778499468304443),(1178,12550594707),(1179,8191322754810400415879),(1180,157236270161934),(1181,15200662114419358572592),(1182,1094477525801844870),(1183,11437526296992653131814),(1184,109962371203209),(1185,999917328803635350),(1186,127005875372207),(1187,72846562326922064265871494),(1188,132502896615563),(1189,13577348635934797389872),(1190,157233853964302),(1191,2629947),(1192,139104396050640),(1193,136904768675993),(1194,1139547609285173400),(1195,1139543212849643722),(1196,4722659249833994534926),(1197,1121530463808848073),(1198,3514721),(1199,2892097),(1200,4612095889978306289712),(1202,120407060603014),(1203,102816284008475),(1204,16912957563),(1205,10588980570453130428442),(1206,102814874558598),(1207,1099011913835569335),(1210,414379548592275504),(1211,3481903),(1212,1445681871819423758),(1213,1004403334030155942),(1214,2629943),(1215,38688024552122086167093270),(1216,126042102344546816096698427),(1217,1544765462205054998),(1218,1292563883072208918),(1219,3449175),(1220,23018520590),(1221,396364600662245398),(1222,1842129483595890698),(1223,252231819058167830),(1224,12953321521),(1225,1292563332980850710),(1226,16913399937),(1227,38690127697123120131727374),(1228,3547439),(1229,139103053766856),(1230,1117010367546597430),(1231,2892119),(1232,3416445),(1233,136905573982361),(1234,1121529912374952103),(1235,106114953126063),(1237,139104933011672),(1238,106115422896301),(1239,12550815883),(1240,1121529364297031849),(1241,508963938403483665),(1243,1071959527463968934),(1244,129755929600175),(1245,16174817455),(1246,1139547611231699122),(1247,133606502359210),(1248,38688024574640084908032014),(1249,3416411),(1250,9298280537558256320614),(1251,391843957598208014),(1252,16644571265),(1253,396364600662237198),(1254,1044962120432017583),(1255,1040432130981970062),(1256,1134992872366907451),(1257,1572993),(1259,8781492448434473517195),(1260,13208413754460270542886),(1261,4722659247634971279374),(1262,562998336295469085),(1264,216198623187353614),(1265,74962293218737005958398120),(1266,70376931639310),(1267,16644964481),(1269,1085498366644265136),(1270,3481969),(1271,1842040971433844776),(1272,1117010367009726510),(1273,1135039063399211180),(1274,981886977240703003),(1275,1080963428250927248),(1276,6494024117452704669832),(1277,8486484158686758821927),(1278,995407130629849244),(1279,14631256091),(1280,38690238463192242145730620),(1281,134154512908402),(1282,1918659564040838266886),(1283,38688024574640084908064782),(1285,13208332681418425950255),(1286,130857051578507),(1287,130857051480203),(1289,139104396001450),(1290,1071952929722843179),(1291,1071952928111419431),(1293,16980344949),(1294,139104597450972),(1295,1360165705768886314),(1296,9335052420824927125704),(1297,8191340775256492564627),(1298,869297544702034070),(1299,34154552728568326877552662),(1300,37176867300126197023129622),(1301,139102986346675),(1302,1139481082657153112),(1303,11142698173774585741350),(1304,1135028616763703505),(1305,1103514963975757970),(1307,562985691509047338),(1308,1288149352678916110),(1309,11437445227251558137903),(1310,16107307089),(1311,34457559077345613054541842),(1312,138554706436213),(1313,1080959577744744497),(1314,549505679355207728),(1315,8781474434036165386382),(1316,1094495120404332698),(1317,7084252354570109820987),(1318,8191349782456284315798),(1319,113643749955257344492765209),(1320,136903694622889),(1321,1445794576190799920),(1322,69955552220664109067963232467118645286),(1323,1094477526070411403),(1324,139104395927756),(1325,16913006721),(1326,14631256187),(1327,1099011914909311159),(1328,8966117539351138853014),(1329,1139532766213939354),(1330,138554706968699),(1331,1585334694974251033),(1332,1121530462063894697),(1333,999917328870744214),(1334,981886983817609243),(1335,11437765008663691845682),(1336,396364601467551766),(1337,118209782145162),(1338,576511335744094230),(1339,999919527894032538),(1340,157236001456153),(1341,1094498968359362743),(1342,100617461899411),(1343,134702725243050),(1345,70376932212824),(1346,4722915972607826870298),(1348,1080943083997053020),(1349,134156727935186),(1350,20871036942),(1351,13577668391508340703279),(1352,1360178899841269774),(1353,23287824506),(1354,1139543212379611305),(1355,9187564047074940551344),(1357,12953297049),(1358,576509136183967766),(1359,157234122432534),(1360,119859250724886),(1361,515043509127709532471063355532),(1362,1558314196654440474),(1363,342314804574240774),(1364,1139541562776838349),(1365,396364601467518990),(1367,70374851567638),(1368,8781668103664690380938),(1369,69521204589670402100478086),(1370,576529479968161821),(1371,100616656593031),(1372,130304208887976),(1373,4722929499901061333084),(1374,599229478014840648822615654546),(1376,1094477525802115206),(1377,56221766037669437796352171),(1378,4722915955013493080090),(1379,4722915954463133220890),(1380,8486502191785355919560),(1381,4464621029226359160849),(1382,4722915952814201389078),(1383,999917878962176135),(1384,1396163716999209010),(1385,10589570640966067421232),(1386,120409074057373),(1387,13356163207),(1388,4501550553319300980824),(1389,623996742240588306150480822446),(1390,1035928531555983534),(1391,157236001693722),(1393,136904701575337),(1395,1121529913046130869),(1396,1892574),(1397,837753101829955608),(1398,8781695141208057913558),(1399,1121530463808970968),(1400,1139547611231781084),(1401,75264598393051414915244183),(1402,1080992019110232231),(1403,1121529911972389045),(1404,1558296054712582203),(1405,999920078253867213),(1406,1121528814205984976),(1407,9298276039463033012434),(1408,9335052420824927150280),(1409,544999333566283856),(1411,1121528814004240556),(1412,75264118773201901591347400),(1413,136905573965977),(1414,981886983012835344),(1415,999919527893885067),(1416,16980336845),(1417,1071986468854644940),(1418,86446239720617425618026543),(1419,4464634531777360658457),(1420,11806425149669825175577),(1421,12282380423),(1422,193519952724033),(1423,981904030141407383),(1424,9003105606939157643476),(1425,195164521971718),(1426,576527826875252784),(1428,36574175471422335386845231),(1429,596759038729620380977033912376),(1430,824242854582960266),(1431,12282150963),(1432,842273747645841542),(1433,8486502191235264340118),(1434,70376931672086),(1435,138553432137851),(1436,1116992773347090489),(1437,1966209),(1438,7707632599821125204926016757661747),(1439,29058351118),(1440,8781442908838840983698),(1441,12281339927),(1442,544983389170769934),(1443,9335137999664281501900),(1444,576509136183967758),(1445,9335174027361318961352),(1446,14314966166514163875880),(1447,999917878961684563),(1448,940909693458729988911954362428),(1449,38689795660247138023440432),(1450,1094504467327066330),(1451,12550619187),(1452,16644243545),(1453,1071986468854669517),(1454,139103053611165),(1455,106114483200145),(1456,119305602547804),(1457,2031745),(1458,9187550532427432255689),(1459,9335137990867450216649),(1460,1085498367919333552),(1461,1585403418477854812),(1462,9298276039463368556754),(1463,1116994972370542650),(1464,16912195675),(1465,68723839295536),(1466,1139544311555875029),(1467,1117010367815032890),(1468,1139540458902626459),(1469,1040432130981740683),(1470,16175030487),(1471,176480206946392),(1472,544986136809275417),(1473,1818670),(1474,990912328639144075),(1475,1071983720075436198),(1477,1585337445967921181),(1478,9150666050924545441848),(1479,999919524135018579),(1480,157240632500238),(1481,8523395679932774531207),(1482,8191327264457543041159),(1483,576511335207223318),(1484,139104395927753),(1485,1094495120403964043),(1486,1139544311555645621),(1487,76473524280231586459967692),(1488,102816082534539),(1489,12550643851),(1490,63475173277808086433841299),(1491,42041886293353041827052623317985616086),(1492,106114214789265),(1493,2176950012070290743302),(1494,12550774938),(1495,999917878961135639),(1496,13651694112460438921266),(1498,227057742012475),(1499,133603213631654),(1500,76472675234545558136487992),(1501,121510733349021),(1502,111830139842387967987900435),(1503,71939646596776408078729384),(1504,85770296107069),(1505,1135043455740772441),(1506,1116976279062528092),(1507,132505379938449),(1508,136903762043084),(1509,136903761952921),(1510,16912179280),(1511,136905372664009),(1512,129757540114602),(1513,16980345005),(1514,139104127451336),(1515,11806492736650255753272),(1516,8966117539901095518355),(1517,1441220604597854256),(1518,9335174029561080225960),(1519,139104932823221),(1520,16980345037),(1521,15973703895),(1522,1089973926376145066),(1523,8929300622291043270836),(1524,133056746307754),(1526,972895730300797011),(1527,102816619602074),(1528,85220742086678),(1529,14966014038),(1530,139104932995265),(1531,1117015313335664729),(1532,136905506881717),(1533,12550815917),(1534,133603213631661),(1535,9335174031210750632136),(1536,157233853972505),(1537,9335174031209609765079),(1538,53199119357155448965939336),(1539,24763383822),(1540,133603213631642),(1541,1121529911972421813),(1542,139104933011692),(1543,139104597450925),(1545,1121529913381937353),(1546,9335174031211019157681),(1547,1121528814340210864),(1548,139104932790485),(1549,38690127778219802952925240),(1550,1288131758479573079),(1551,1589872933513396311),(1552,13023977838920902246448),(1554,995415378108162204),(1555,1842034374364004401),(1556,1135040163111460976),(1557,93696068076206599713513494),(1558,157236001693710),(1559,52174673570798058536599606361535627304),(1560,12953297041),(1561,136903694819497),(1562,121510599155912),(1563,1094495118525128843),(1564,8966117537701804040339),(1565,1121529913046376658),(1566,1121529913046393045),(1567,1094477525197996179),(1568,1585337445699477584),(1569,1089990971155439762),(1570,7627057617479473467768582313615416),(1571,38690127778219801946103864),(1572,9298140877040802046033),(1573,12618090910408166268950),(1574,9335174031209542615196),(1575,1094477524124123270),(1576,4243161012903637884942),(1577,139104932790453),(1578,252231819058159630),(1579,139104530170037),(1580,139104530301109),(1581,4722915955013493014554),(1582,1950089428668301334),(1583,1135041812513890484),(1584,1135044011537268916),(1585,508966137426739217),(1586,111611974123661),(1587,157242646298646),(1588,15680781871742624333872),(1589,1080970025589129360),(1590,2140056523923073073162),(1592,562998336295403549),(1593,3099395317539249807366),(1594,102816284008602),(1595,122058744193152),(1596,1116992769119141913),(1597,837769594638655542),(1598,1071980967940710539),(1599,1071953480082661515),(1600,1085498363825234059),(1601,224854087524358),(1602,1441220608355999797),(1603,1747432393037717551),(1604,222657211752454),(1605,11806492703664504217625),(1606,1819489987075645487),(1607,120409073991837),(1608,1089973376687399081),(1609,8781442908838773792903),(1610,12550791322),(1611,1139543211104600221),(1612,133606166700245),(1613,8892402596458196713614),(1614,188572150399041),(1615,342314804574281734),(1616,8781695141208057569449),(1617,133603213615274),(1618,106115154428032),(1619,106114483224721),(1620,8966194082950402990227),(1621,28723593281),(1622,990879889489027212),(1623,70427603630808318149271692),(1624,1049465169229701263),(1625,1094501717608415436),(1626,1121529913046163637),(1627,1040428282691272873),(1628,12550750355),(1629,1360193193492398094),(1630,8966117539901095993546),(1631,9335052420824927109274),(1632,11585104750433446281245),(1633,981890280272298048),(1634,1103514961828012178),(1636,8191327264457341853834),(1637,39549218670828435062730467063766638614),(1638,1117025214175502509),(1640,98416425255046),(1641,8966135548799832473746),(1642,8486502191235264069766),(1643,69521425968616430548181126),(1644,1094498968963571890),(1645,73450582456316567458594962),(1646,18438037404183536125165574),(1647,127005875363990),(1648,71939609680754869359984774),(1649,589329282504820461436558229638),(1650,1135039063399309484),(1651,623997044361407791257596911796),(1652,7969889744139572134023),(1653,96218408665227),(1654,1612398074918617126),(1655,12953264273),(1656,1035947773545898086),(1657,837755301188812822),(1658,1139544860774793372),(1659,164380478373928),(1660,15385134060407697850418),(1661,4722915948415617941542),(1662,11437499272096421175334),(1663,12483256435),(1664,16174817453),(1665,1049460773398061206),(1666,1071983720074961031),(1669,17833574512392270791196678),(1670,28110181767801028426719238),(1671,1116994970424639603),(1672,76473524208164645633589402),(1673,1117025760978100344),(1674,34759975017706603029930001),(1675,1139544861110395091),(1676,136905573998793),(1677,130857051988138),(1678,106114953109672),(1679,55012618834602977764950150),(1680,9664061455),(1681,9298276039463033053394),(1682,1071959527463968938),(1683,576527826203910158),(1684,105560699969583),(1685,1071959527463968941),(1686,1540279456911474743),(1687,12483526683),(1689,133055739748507),(1690,139104865894573),(1691,1139547061408858292),(1692,9298240007917234692266),(1693,824256600088977543),(1694,1085464278964977830),(1695,999919527357014163),(1696,8781690634858845749382),(1697,1094505566838505638),(1698,1094505566905884838),(1699,1071952930192801934),(1700,1139541562776576173),(1701,139103388950701),(1702,102816082665626),(1703,9335137993064527020204),(1704,1116978479696125980),(1705,1117012564556595289),(1706,118210050842771),(1707,1932094271880814609),(1708,139104396050608),(1709,73450730043779953600913542),(1710,1017933375103950986),(1711,127558852591782),(1712,138553096110173),(1713,435806883542358030672054009992),(1714,601710798259604159010306146443),(1715,102816082608270),(1716,1071980969685639343),(1717,12550791315),(1718,67103352950441142543122578),(1719,8523413698176957669511),(1720,6899906539617705623720),(1721,1004399485672153223),(1722,623994324130676626219697799335),(1723,139104060317896),(1724,132506319184045),(1725,1121530463741853863),(1726,76171514204273412018700455),(1728,1067475718978773158),(1730,111225640025577860217970735),(1731,134705611301043),(1732,16980517084),(1733,1121528814205984944),(1734,132506990543024),(1735,132506990485680),(1736,914332989407846546),(1737,139104932954293),(1738,67076384030785),(1739,1004422028345139366),(1740,16980541681),(1741,133605092679827),(1742,8191345281055680061597),(1743,133606166700233),(1744,233104854622267),(1745,1121524415823773900),(1746,981896331680506002),(1747,16913465473),(1748,549474892358483993),(1749,14362542169),(1750,117657945710681),(1752,134702456807590),(1753,8597218688323234226386),(1754,1818799),(1755,12953444525),(1756,1089973376687440038),(1757,7969961806681882173575),(1758,586850075887736166076705276042),(1759,1071984816164249742),(1760,36574175471422335386771481),(1761,127557711364185),(1762,515041091275998237371667669128),(1763,134702725243055),(1764,111230510033570062058258480),(1765,132504104632497),(1766,918845935957803149),(1767,157244794028054),(1768,106114953126033),(1769,7969808679346547925128),(1772,119311374590104),(1773,119861331779735),(1774,175926223011896),(1776,119860794843274),(1777,69521425955105635021537414),(1778,12282093703),(1779,9187577558970112794791),(1780,1134992876595265624),(1781,9187577558970112794774),(1782,74962256325246109491724454),(1784,8781713152855103619244),(1785,9298240007917234651306),(1789,819740354534367366),(1790,1085464278965002406),(1794,8080516165936191045776),(1795,16174817449),(1796,118209782366361),(1797,8892402627797902033067),(1798,139104395952301),(1799,12953395345),(1800,8966153550553756868782),(1801,842273747646120104),(1802,1135041812513841332),(1803,9298249016208954138736),(1804,12953444521),(1805,981896331747737756),(1806,113643749955257346237980728),(1807,12550799535),(1808,1099011914909573335),(1810,224852074258438),(1811,1841985993033531402),(1812,8191345281055143190685),(1813,1585337445162647569),(1814,1090001967546941610),(1815,16912441459),(1816,102816216883354),(1817,7121285486199533084817),(1818,133603213631658),(1819,133603213631623),(1820,842273747176325270),(1821,842273747176317063),(1822,34155253799430815851380785),(1826,136905574031573),(1827,139104932831445),(1829,16913416315),(1830,16711819465),(1831,72544257030985172911259788),(1832,9298262511619103187123),(1833,8781474434036232470663),(1834,124258371362986),(1835,118209782366355),(1836,127005875388591),(1837,1040434330542112918),(1839,1004420377198420107),(1840,601692661014597148005957599258),(1841,9298280542513910939817),(1842,118209782268039),(1843,1040437629345456297),(1844,71939166783244619765596315),(1845,11437499272096421175318),(1846,76171366630310925731004551),(1849,100617462005907),(1851,119857236893723),(1852,1288149350664855566),(1854,67078330220569),(1855,66498447125093785481150608),(1856,67078330187856),(1857,837755298705260571),(1859,3357573160184586780686),(1860,569508638730345755353794609199),(1861,9150620988537844391975),(1862,1094495120403939478),(1863,1396163716999208998),(1864,6125438744705404038538038238920710),(1865,1121515068699803817),(1866,9335142503264177053869),(1867,11806492730053185994799),(1868,1085498366778515626),(1869,11806492703664571342873),(1870,842273747176177799),(1871,11437247068317056942099),(1873,118207768879242),(1874,842270996987723910),(1875,1292601818639646749),(1877,38690127751186659511296026),(1878,9150373284511226986587),(1879,6937420966373134871370592548429897),(1880,157233317101585),(1882,222659493994568),(1885,224308761436232),(1886,1071980970826350731),(1887,127005875183751),(1888,10847144907794660253719),(1889,614090803816416128956676489358),(1890,120410147537030),(1891,842259452384067718),(1892,9335156016812308357286),(1893,13208337187768711438383),(1894,19194372122),(1897,1585335795895197713),(1899,136905574195431),(1902,1819486138248028170),(1903,1035927981732978822),(1904,1071953480082833423),(1905,16175055023),(1906,3283898792024321122314),(1907,213858702778378),(1912,34155253821948813988233265),(1913,16980516957),(1915,27716173838),(1916,176475307458585),(1917,1860057018808033302),(1919,67074571862064),(1920,136904768585881),(1921,1121528812057993369),(1924,139104933011676),(1925,563012080190840879),(1926,1010267275345457863256197890086),(1927,67074571862072),(1928,139104933011687),(1929,61479310125936853532365404653599686696),(1932,222654258888719),(1933,1918673077040220094479),(1935,139104395854000),(1936,1292559484488859662),(1937,1071986467243679917),(1938,8966189603542111928454),(1940,130855441146029),(1942,133602945179798),(1943,76171514204273412018692263),(1945,824242854582894726),(1946,139104933011613),(1947,139104597450845),(1954,1135043460169924701),(1955,8357145077019869316715452056477752),(1958,157242377297934),(1959,16643727447),(1963,576510785988304918),(1966,1071969424813433002),(1968,12214525975),(1971,106115422855322),(1972,102815814008966),(1975,211692274780913678),(1977,130304678666394),(1979,2064513),(1980,16912711773),(1981,12987642871347533578327),(1983,1121528814339752105),(1985,1103484724587069579),(1987,1139547061072363632),(1988,1139541007517220880),(1993,9187564045974891733137),(1996,9150404794861318774800),(1998,1139547059864952989),(2000,8892402614602017669289),(2002,9187528003982458257580),(2003,1071986468384489611),(2006,6899906536868389470346),(2008,6604510906214559211546),(2010,134702188167317),(2011,9298239962829606625341),(2013,139104932823154),(2019,139102986338472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46402280e70015 0x38c05e80eb0286 0x12409e800310fe 0x3af2001c89518ee) (w 0x1262ef80458462 0x188a001cdb50005 0xb741b340bd8892 0x148427c40e3845e)) (q (w 0x21dc33c88aa81d7 0xe0018898827b 0x378a0a1c5df18fd 0x59e22c83a108de) (w 0x2a0b8c54f0005 0x59c66a40e381c6 0x61e3258d4e82cf 0xf720cbc40107d1))) (q (q (w 0x1ca2023c58d008e 0x6ec73f41b98472 0x39407386248397 0x76623b8ac881cb) (w 0x10ca130c7eb0a4d 0xdbc4c042e9887a 0x494746431d8e86 0x1d145978356870f)) (q (w 0xee60b9819c873b 0xfc611485cb17d1 0x2f21fbc22d06cd 0x114431240bd8c7a) (w 0x335a219c2e107fb 0xf3c1db443d824a 0x24ac143897888b3 0x11d6128808688e7)))) (q (q (q (w 0x216a247c0b9017e 0x1ab445e449391fa 0x59426f450b8d56 0x14de46c87890a1f) (w 0x332a2dbc42d1461 0x3ec473045cb865e 0x192e77c8e9a8c5f 0x19561cf83a10a4d)) (q (w 0x2472053c1d1014d 0x103413046578132 0x18ba130cb550a8e 0x53c280865b82ca) (w 0x19fe1b78a5b067e 0x21fa341c0010d51 0x26845a8467f8cfe 0x101c3d1468b8fe2))) (q (q (w 0x1ab6549850e8d57 0x101e203840d0b25 0x1e443bc86f51dc9 0x188c15e8ac700c2) (w 0x116c238847d15f2 0x101c3f885271386 0x195419f814f0a02 0x1aaa030c26102ca)) (q (w 0x1eda22dc4011e52 0xf0c287846508ba 0x1bd44e189a106e2 0x1fc431787910ef2) (w 0x194c2f181650c02 0xcfc0a7850100c2 0xa945fc81c480c3 0xdc62eb86ab0556))))) (q (q (q (q (w 0x2aca030c6af00c1 0x2242232c00701c2 0x19a2030c89b00c2 0xdbc43f462f88fa) (w 0x142c19f814f0cb6 0x2f1232dc0610a02 0x1b9e2808393035e 0xcfc0a7850b0a56)) (q (w 0x142e44880610cb6 0x1bec32dc7431301 0x2b2421786ac8e03 0x1ca652883968e17) (w 0xe523a2c1b11511 0x1d1439481c51e52 0x18ec200870b0d4e 0x1954334862f074a))) (q (q (w 0x53c28082610a56 0x142c33f8061067e 0x18644d88910d5e 0x2a0a1cac5011505) (w 0x53c28084a90d5e 0x18644d833f00c2 0x2a7a285c3b1126d 0x19fe41a8a3f019e)) (q (w 0x51a385c9850349 0x363a0a3c0f3023a 0x2dd429447458b82 0x1d8e5aa8547081a) (w 0x2e523c4c39f1849 0x117433f4797824e 0xf0c4e186d509be 0x1fbc3f8892f0dea)))) (q (q (q (w 0x121433c81651506 0x143a33fc6010a02 0x33c553450f8cf2 0x2be437a805b0026) (w 0x59455789390a1e 0x272449786d50f16 0x18fc0e2479b8cf2 0x2244280879a8f3b)) (q (w 0x24ac3698a8e8f37 0x1844d5879a8da7 0x12940158ce08f37 0x17742a383af170e) (w 0x2e7c5b383a48f47 0xb923dbc5c10bae 0x35dc2c947c39ba6 0x1843b187c78b82))) (q (q (w 0x279c33f47cf8f12 0x20163e788910cff 0x1e7240bc9e716d5 0x1d1434d82ab054a) (w 0x240c40b42a58b82 0x2a6c33c89e70a02 0x22440308b5d054a 0x19fa3cdc79b100a)) (q (w 0xa945ae467f8f9e 0x1844d5879a854b 0x1e243b184068f37 0x1f3e6ca887e8f3b) (w 0xe32402c933110d 0x279c54148179672 0x19e433f852514b2 0x1e6c25480610a02)))))) (q (q (q (q (q (w 0x11dc67a467f9122 0x1e6c33f80610c6e 0x1e6c33f84c516ba 0xb7c56d406180c2) (w 0x2f0444d467f94be 0x20a60ac8c008f37 0x21f44188ea71629 0x744400483390e6)) (q (w 0x2e84627483b901a 0x22d65ac87ce913b 0x3b1a468c4b5147d 0x1c671a8c0900e2) (w 0x21fc42e8da9103d 0x23566ed831a91a7 0x23b642e8d27103d 0x17841d981eb0acd))) (q (q (w 0x2e84763889c91ef 0x207c5bf8b18913b 0x23f643f889510ba 0x240e16f88d514f5) (w 0x241e564861b0cd1 0x206a486c21104e1 0x184437491d929a 0x24de13d8d249267)) (q (w 0x10044dc4963948a 0x258c42e4971881a 0x258e59b889910fe 0xb644b189a71a49) (w 0x11dc4b786231592 0x25c4293847108fa 0x8bc2ef865504c2 0xcac52a44779266)))) (q (q (q (w 0x76623881d892c7 0x10bc30e88df09bd 0x1fc44e185011592 0x25e63bc886a92e7) (w 0x369c2808b6112e5 0x2606338889a92e7 0x103420085ab12e6 0x195449981d90a4e)) (q (w 0xc324b9c2610bae 0x1fcc3688acd10be 0x206463c8d9490bf 0x28ea40ccb3910be) (w 0x2064442885b0926 0x2cdc40cc7f30da2 0x11c423e8623057a 0x25cc00084070a4e))) (q (q (w 0x195423b85011092 0x164a42dc2611b4e 0x6c41b185b70b3e 0x149c3f583930322) (w 0x24cc295885b080e 0x2bfa203c2610caa 0x137c1af842f0b4a 0x16de280836102a2)) (q (w 0xf46dd81930295 0x8a456081c51d46 0x2b2430e85b10466 0x311c459403d85b2) (w 0x21241868a6f1d16 0x1b4401e87070952 0x212415e88190fe6 0x270c35485b70a02))))) (q (q (q (q (w 0x7646d3885d0fe2 0x1034200898110fe 0x24cc29581d90a4e 0x11dc20382610caa) (w 0x459b88b4807b 0xf623b8501007a 0xf44c08da70dcd 0x29cc490403d8a56)) (q (w 0x38d2203c5af0466 0x100420385b78b4a 0x764293867f081a 0x25ba33fc2610caa) (w 0x812373c47108fa 0x126c49048199a42 0x1b9c56d896f0cfe 0x11dc01e82df04c2))) (q (q (w 0xa1c67d403d9266 0x11de43f88950dc2 0x19a430b85b1042e 0x219233fca5b1592) (w 0x23f242dc8b303a2 0x140433f84a90992 0x19a233fc84914b6 0x19fa42fcac90c2e)) (q (w 0x103401e854f1302 0x149c49989710802 0x19fe32a826103b2 0x8a40c887290389) (w 0x241c31d835f06c2 0x260454148b58cd2 0x153c45a84a9132a 0x14ac280867f1266)))) (q (q (q (w 0x19fe1308655007a 0x22d62938bc90c5d 0x41462e48fd92e2 0x207c352868b070a) (w 0x21fc42e86e111a6 0x1a2e2808a5b1136 0x302c1588f930389 0x211c2488431081a)) (q (w 0xac63538c351792 0x744469c10512fd 0x22e4435882d04f6 0x149c33886ab111a) (w 0x2124158862f0d16 0x296c32a88fd0002 0x98433f86a710de 0x11da158c061007a))) (q (q (w 0x16bc4248217166e 0x22d4206840112e2 0x18452d886f0562 0x19fc3538261007a) (w 0x2eb40c888cc80c3 0xdc431785268563 0x302c15581c486e3 0xdc442384910aaa)) (q (w 0x1ca2158c6a70562 0x18ec6c381c5039e 0x2cdc54184a90cd2 0x103420085ab0862) (w 0x24cc1588995116a 0x140433f86a700c2 0x186130803d0a56 0x16c2158c5d708b5))))))) (q (q (q (q (q (q (w 0x217c61c81271ed2 0x16dc48143719242 0x103432a86a906e2 0x18437385270802) (w 0x101a01ec03d04c2 0x1034200803d0d4e 0x18449986e70a4e 0x18621a8550807b)) (q (w 0x1e8a01ec03d1121 0x4147ab42619b3e 0xf21b8c81f16b2 0x258c3a944358ec6) (w 0x15ac42e86e11256 0x226438388951126 0x14a4424879d08b7 0x10d401e81d91b6a))) (q (q (w 0xfa223bc7891392 0x164c4dc842d1902 0x23745c845278b82 0x359c138808904f6) (w 0x1cd449f452b845e 0x22542b5852b038e 0x2f42a082bd0a4e 0x44b885290fd6)) (q (w 0x1c1c42e889306e2 0x1e244488899106a 0x24dc1c643718d4e 0xf41b884768a4f) (w 0x21fc4e484351266 0x2124130845a86e3 0x148c29287b71b6a 0xf41b88b5d1392)))) (q (q (q (w 0x3bdc3a7426190fe 0x224263881708ef 0x83c215827907ba 0x71414c82090422) (w 0x170413d815105b2 0x34941b1835f0762 0x2724117889d1372 0x2e742c381c48a57)) (q (w 0x161e1d7854711ce 0x1d14082827b12fd 0x217422d86e1103e 0x14ac42480010b0e) (w 0x14945d184bf07d2 0x9845ae86a71392 0x21fc01e83711266 0x16942cb873284c3))) (q (q (w 0x207c29f880686e3 0x226442e8893112a 0x114430d872288b7 0x1c944ae85388a57) (w 0x9ec1548d2104ca 0x14ac56484a90722 0x16c410b8229038a 0x14a467a840d0802)) (q (w 0x2e745ba878913ce 0x36d42a7884906e2 0x24cc3548501086a 0x116a1b8c03d04c2) (w 0x17742a783930362 0x140435483711536 0xb644d3437184c2 0x1a9c117835f1a4a))))) (q (q (q (q (w 0x114449a8ab288b7 0xd8439184d10316 0x167c34d40bd817a 0x37441c8452b8c32) (w 0xb641c981b50a7f 0x116c0008789017a 0xf44998261086a 0xb6439e40bd86e2)) (q (w 0x10d6117835f1a4a 0xc20e7c1cf0725 0x124424d83dd041a 0x14ac58986970c3e) (w 0x6c41b1842b013a 0xe4c1d880410322 0x73c16c893d038a 0x2e8c1528b5d0a4a))) (q (q (w 0x1a9c05e84bf086a 0xf4499826106e2 0x175c2c585f8817b 0x98660781c4839f) (w 0x2f431b8e451899 0xf405e8f35007a 0xa1c19c88da817b 0x226444a881f16d6)) (q (w 0x3a5a152c9c910fe 0xa9442443719196 0x140429489711c12 0x24cc2a786e705be) (w 0x38dc03842a5817a 0x2f449982a5086b 0x10342008406854b 0x1a9c05e86e70a52)))) (q (q (q (w 0x24cc1528435080f 0x49c51242a5817a 0x2ff4326840700e2 0x1c605e82a51266) (w 0xb7c4b788d51355 0x2f403889330c6e 0x290444c403d807a 0x2f61228e3880e3)) (q (w 0xc54005802504f1 0x9472942a585ba 0x22ec5fa88c2880f 0x71221ac6b90d5e) (w 0x3a2442c445b85aa 0x14960e880c4897f 0x2172295c6390cd1 0x7d22c3c88f138e))) (q (q (w 0x32c413a4593804e 0x236474145a59a7a 0x24d409545b7834a 0x384c18d83191c76) (w 0x1d92317cd011362 0x19a2326c4b70976 0xb4c72b467f9b62 0x2ec04081b68d17)) (q (w 0x14ec1fc85f08d57 0xfe620b87930f76 0x109a373ce090369 0x340c2c8472987fe) (w 0x1cf612a819c8e67 0x69a3b1ca530719 0x404366479d82ae 0x10f6298843c8f47)))))) (q (q (q (q (q (w 0x6a23dbc5db1935 0x2276047885f9e42 0x22d600280090255 0x34e22f80d30eb9) (w 0x11ae23580c70eb9 0x17400c81fd19b9 0x69c13382650196 0xbd448989990352)) (q (w 0x32e2ec8a968033 0x335205fc6ab017d 0x15e2355c0070f82 0x641c54207840e) (w 0x69200cc759071a 0x31e0808135018e 0x19b41e78af5063d 0x15e600084c9094a))) (q (q (w 0x2fa2058c0b1033d 0x168434f47c18812 0x18cc39782ce9187 0x18ce35c8466859f) (w 0x2302397c289118d 0x3ca2463c6b5086a 0x233635385c9119e 0x359a203c4070255)) (q (w 0x17842b348d5804a 0x237633a8eaa91b7 0x34247ec1750a65 0x8943db40d192da) (w 0x10e445547b7838a 0x2ce424949039142 0x241e16383128927 0x1992499cd671091)))) (q (q (q (w 0x25ce57789379b66 0x21ca4bfc99b0d39 0x2c4a265c4cb0b6e 0x9822dbc5ab07fe) (w 0x1a7a130c8a318a6 0x16241d285cf0562 0x71413086430cda 0x234a130c8a318a6)) (q (w 0x30cc0e242b1850e 0x22445888b4b1b26 0x173e4d588970cea 0x2f4c2d884ef06c5) (w 0x19d444885cf0452 0x26ac44b867710de 0x234e34b86688b9f 0x2f7c3218e930389))) (q (q (w 0x172458888d30d3a 0x26ac44b86751122 0x26ac2a445cf8b9e 0x2b8c0e245cf8b9e) (w 0x19942c1897e91a7 0x139c57449858c8a 0x17241148bd317d2 0x19dc43786751122)) (q (w 0x234c2e789ab112e 0x225c33a8891130a 0x22e22e7c5cf1356 0x76c4bd408d811a) (w 0x234e383887e8ceb 0x25ee25981070915 0x224452e86ad10dd 0xed46df85628d5b))))) (q (q (q (q (w 0x23fa1dac6a71bda 0x1a9c39f48ff844a 0x244c46f8a788e7f 0x26a62c1866c930b) (w 0xe424d8ccf90fe1 0x26d66db8e191ae2 0x31124e3c5070a71 0x2324470874f0f26)) (q (w 0x11fc07e49c98dfa 0x15662ac866493ab 0x277e11082911a49 0x16144f4caed15c5) (w 0x97612e83109413 0x1fb407384f308a9 0x1fb616c83610c4a 0x9c2508c2531c3d))) (q (q (w 0x7da2c9c2750b26 0x3a41734027804e 0xbbc06686c883ef 0x1ce41c4830d0622) (w 0x1a94146828b0eb2 0x177c29346c9964a 0xf8c4dc4527845e 0x372471549b98b8e)) (q (w 0x397c6da4a19883e 0x28d653f869a9463 0x13f251dc32f1201 0x317c0c64a4182e6) (w 0x2f1c2ff4a519dae 0x13b4073845494a7 0xf8c71440e788e2 0x11c63f4869288ab)))) (q (q (q (w 0x33c22e805b0eb9 0x1e2c37a815b15f2 0x24bc36a81a70026 0x2a0c1e18157166a) (w 0x12b43b2415b8fde 0x267c62544ed8956 0x2812349c4b10a7a 0x80c007823f05f2)) (q (w 0x4dc1c680c7026a 0x19cc23842038352 0xe4c4e942f986de 0x1d762a3862c88e3) (w 0x13de27b8d9109f1 0xaea101c2030711 0x1fa60368279012e 0xc5413c806b0549))) (q (q (w 0x267e4e987f0854b 0x9d252ac70f1b69 0xcac4364a5b8bbe 0x2be44184a6f90f6) (w 0x59443b48399072 0xb1c5634a819156 0x98e1438262950f 0x32da549c5210369)) (q (w 0x29641304a978536 0x39ac4be8bd69533 0x1a3c234863092fb 0x23ec3f3836f05f2) (w 0xd5c1b486c68c63 0x2d32556c1a11dce 0x2ab459a8acd0af6 0x274c35286d7057e)))))))) (q (q (q (q (q (q (q (w 0xd245034aad8706 0xe2a559c6a3040a 0xd1c1b8447788ee 0xa1c3518ab3034e) (w 0x2afe0828aae86e3 0x254201fc03f0295 0x3024a8cf1f0422 0xe7c28540398072)) (q (w 0x9d41048d668183 0x2f92285c22f0bbe 0x3cca563c69d14fe 0x2ac0a44ae1823e) (w 0x85c10240ab8296 0xa1c1b0835f02a2 0x1816302848a8293 0x14ea572c5b518c5))) (q (q (w 0x4145134aed9842 0x2c605a80b0944f 0x180a05ac3290621 0x180e35187af0fbe) (w 0x193c04383e317d1 0x155642385548c9f 0x121a577c9951949 0x31842c883a107ae)) (q (w 0x35a2243c2d105be 0xc546b34af98bbe 0x662582cb311bca 0x2e423a852102e6) (w 0x2bc29083b88173 0x2be15480b9036e 0x2bc0178a99056d 0x2e635183171092)))) (q (q (q (w 0x184a1dccb99056d 0x323c21a86b91206 0x217c37d82170f92 0xbc5fa8d210352) (w 0xee41c981b51092 0x14ca1dcc27b0c4e 0x85405c83b9015e 0x199c726839f1bca)) (q (w 0x2de40da40af87ae 0x3d9c1c88393115a 0x35240e240b997ea 0x357c6308549015e) (w 0x3fc16f82bd07ae 0xb400f8127062a 0xe8407d8b050d4e 0xb4416e8b31023e))) (q (q (w 0x160c74a81c4815f 0x19a43368e510b1e 0xe8435382df015e 0x1ffc2fb40af85a2) (w 0x1a9c4f985b68773 0x2442ab848a886b 0x1fcc4f28b35130e 0x11d633786af156a)) (q (w 0x155e1d2864312fd 0x36ac23a889b1552 0xcfc2698bf3112e 0x2bc353800d01fe) (w 0xb7c0938549023e 0x2cc409385331662 0x227c233882488eb 0x11d4424458f9152))))) (q (q (q (q (w 0x2d740bd4475960a 0x17de5e98bad1336 0x14ca309c7e50e75 0x12a46f447e5824e) (w 0x225c30886270cd2 0x323c72587f30f96 0x8a42fb89950fca 0x16142a081c50afa)) (q (w 0x2bc23a85671abe 0xb7416f82bd0d4e 0x2cc4016831505a2 0x115c2378668815f) (w 0x28f42f944759c2a 0x27b405b87ff0bef 0x69461486ff0c9e 0x6fc10881b7166a))) (q (q (w 0x265401785dd090e 0x1aa400f8de501fe 0x5446ce8c610ad2 0xb4423a84f906ba) (w 0x49c30982df05ba 0x153c0578b31023e 0x166434c40b7815e 0x11d627c84fb1466)) (q (w 0x115c1b185a709fd 0x2fa222bc4751c8e 0x11d639d869709de 0x11d434f8ba70d39) (w 0x1aa405b845706ba 0x49c08f82dd05be 0x122a05bcb31015e 0x1fcc4c38a83171e)))) (q (q (q (w 0x379418a893288af 0x220205bc0b71662 0x2224441881d0d26 0xd42b485f3050e) (w 0x11d64e9853d1b86 0x223c04884170875 0x279444a8dab1122 0x261c4ae854f08ea)) (q (w 0x1fd43f9892f13da 0x17744e983170b1e 0x2dc08f86a9001a 0x3fc5988127015e) (w 0x379418a893305be 0x269c1c840af9662 0x11d64ca802e8877 0x228401a8d15101d))) (q (q (w 0x231c35c88271156 0x21241c88e33005e 0x49c16f862f016e 0x2cc4057843b023e) (w 0x10146e640af85a2 0x10ee1ff87c0816f 0x15240e282270e25 0x89e6308a510b16)) (q (w 0x15241f28a590319 0x8cc50985c117d2 0x4aa2c7c0af05be 0x89a309cbc91796) (w 0x2bc16882df0b1e 0x163e4e9892e844f 0x2124057831514a9 0x10341198be88c5f)))))) (q (q (q (q (q (w 0x143098be10802 0x2f4c2e38fa48803 0x19a4321866d0d3e 0xb7405782d10802) (w 0x8cc382461385be 0x1c1635c802e8c9f 0x19a430986970c9d 0xb7416f8ba30802)) (q (w 0x12742b342dd815e 0x2562200c6a71a82 0x22fa309c87f0f36 0x26844f6868d0bde) (w 0x189c0d186fb0dfe 0x2fc33487ff1a42 0x3ca42af84970722 0x17740e280010a66))) (q (q (w 0x95c07f858515d2 0x68e6b08569132a 0x2ec3ff8d210c25 0x121c10882130722) (w 0xc5c2da85f50346 0x1cc0bb806517d2 0x2e8c1b1815100d6 0xb7463089950466)) (q (w 0x1407f82d105be 0x2be113862f015e 0x17bc4438fb70715 0x1bfc46489ed0e9e) (w 0x89e69488948347 0xb7641e8f571155 0x1ca2243c0ff1669 0x28341b1461387a6)))) (q (q (q (w 0x193e35382330c5f 0x1f6002807d07a9 0x398c18f8a5103e5 0xb4416f80af000a) (w 0x1ca44a480bc8e53 0x7a46be4729815e 0x1f0616882df0e1e 0xc7a3f2c2871649)) (q (w 0x396c7974825815e 0x2bc16f883d904a 0x22264e980549103 0x7cc630855b0c9d) (w 0x6fc00282d105be 0xc7c39487c11102 0x398c41e455b815e 0x2bc16882df038a))) (q (q (w 0x36dc6808aee8e53 0x20f66d3802e8f83 0x94c71980b91a6d 0x6fc16882df0722) (w 0x2e63e08db70002 0x215442887bd109d 0xb46e18d5f005e 0x43138cd1024e)) (q (w 0x27c43bf47bd93ce 0x214c539884d1096 0x1ef434e8501005e 0x279c7ce85b51746) (w 0x3fc05781b50d2a 0x9ec10482111c66 0x41c98391144a 0xb7c0e28e191c0e))))) (q (q (q (q (w 0x20f4168c0b905a2 0x1a544da88488d2b 0x1ef61178bd08d2b 0x2e416887290d29) (w 0xb4649a800a8173 0x2e458d831b135e 0x39641358e2c8173 0x18fc1c882ff0632)) (q (w 0xf234ac69b0d4e 0x1f6a394c6a717c6 0x1a5468e47c18d6a 0x139459046959c32) (w 0x19d23edc7eb0c3e 0x2bb23f5c1c5052e 0x16d435a883d947a 0x26ec1c8829d04f6))) (q (q (w 0xc6451585010d2a 0x28f437c81a89097 0x22aa37ccceb0112 0x19244508a930efe) (w 0x1be40058a73023e 0xa7435a884b1176 0xc7c07f8e730722 0x14044dd82d50726)) (q (w 0x36f2324c3191456 0x37c06b83030d2e 0xb4c53e831b036a 0x67437340d78016) (w 0x3954506853300d2 0x18fc1808549008a 0x6d2022c6a70d3a 0x1a5c18181930272)))) (q (q (q (w 0x20f2022c31b008a 0x1ad40228a2b0a02 0x9ac06b81e904f6 0xa7432481e71376) (w 0x38640e283930722 0x2a2209cc6950b6a 0x28ac45d85010cee 0x4e443b804505aa)) (q (w 0x79c0f4826b01ae 0xe444dd829d0c92 0x386435a81c50726 0x1a542e480b90d2a) (w 0x116c5da88c0808b 0x1e4c4898ecd0636 0x22f44098e2b0f3e 0xe444dd829d13ce))) (q (q (w 0x2e4022887b1c32 0x121c18d40d79b6e 0x279c06b85011456 0x36dc70c81c51376) (w 0x21ec33c81650273 0x1a7a0c9c0450172 0x2a6c2908bf715ca 0x140462b8d1285a7)) (q (w 0x21040ab80d70272 0x204c0c988af05a6 0x26ec13d829d117a 0x36dc70c81c50722) (w 0x11605c804510f6 0x35e49786d51271 0x35d209cc8ef1035 0x37ac1c88549008a))))))) (q (q (q (q (q (q (w 0x337c4dd82ff05aa 0x36dc353831f0636 0x22542b585f68327 0xb4e44987f513da) (w 0xc0e43a86731171 0x229c45f8acb1029 0x200c5bb8aca88b7 0xc0c22d867310ee)) (q (w 0x279c169814f0a62 0x9ec05c80451132 0xcf2169c29d053e 0x1d9c298844b0282) (w 0x53c181caf717f2 0x368219ec0b914ca 0xd403c8dc318d2 0x19fa01ac99506ea))) (q (q (w 0x152448284a91aea 0x36dc3538a3d0606 0xcf414f8995053a 0x20c203cc19305a6) (w 0x206c3c38a9b0ada 0x107c76986930f26 0x21cc40188710872 0xc0e43b887910fa)) (q (w 0x24146b08a9b0069 0x202201ac9950fde 0x107c624880b0806 0x14da01ac995006a) (w 0x22ec45084390a0e 0xc0c01a88571156 0x2fe201ac99504f6 0x2e401a8af7163e)))) (q (q (q (w 0xa7414f80ff04ae 0x35d201ac193067a 0x125c57b867f0a92 0x1a9c03c80350936) (w 0x64c169829f1b6e 0x125c0a08928806b 0xb4c01a8c530c8a 0x2af201ac3910326)) (q (w 0x16bc2ea83a3081a 0x114136806f0a66 0x2c33f8b7b00d6 0x36dc49281230282) (w 0x251414f8e730326 0x396416a81e90d4e 0x26cc70b4079806a 0x229451e8b031022))) (q (q (w 0x21ba0a0c5691132 0x14f43cf86d706b6 0x2140ce8a3d02a2 0x160c25484cf0746) (w 0x29940a086690e76 0x159c2cf869b132a 0x101c0168217139a 0x36dc05c812b116a)) (q (w 0xaf414f827b1ce6 0x396416a82fd05fe 0xa740c98079036a 0xd40f486a7128a) (w 0x1954031819c805b 0x1142ca8b7b00d6 0x49c4e6867f0016 0xb4298849d092e))))) (q (q (q (q (w 0xa7417e8079036a 0x251472c8e73053e 0x7040c9803503d2 0x36dc3f5402d8726) (w 0x243c23a402d805a 0xb40e288490d4e 0x82460a8db8806b 0xd45fa839109ae)) (q (w 0x340401ac0b9038a 0x22ac6ab8724808b 0x23c29081c704ce 0x1a7c40781b51b72) (w 0x9ec12982a3181a 0x1144ca88770722 0xbc23887050002 0xd405c802d1092))) (q (q (w 0x21245b1802e806b 0x329201ac035005a 0x2fd47bb4045805a 0x116022806396c6) (w 0x1cec72385310a51 0x1a6c34e8c310b8e 0x279c4ca864518d6 0x11401a802d0002)) (q (w 0x1162838402806b 0x351a035c3c5040d 0x7a42f08d411a0a 0x12c4084848c80f3) (w 0x28ac0c889fc8173 0x31da095c35f06c6 0xdcc45841419676 0x270c1ab84e11072)))) (q (q (q (w 0x39dc73c86fb0e86 0x2124031802e8327 0x2d0c562402f8282 0x3b8c0174207966a) (w 0xd4652402f8282 0x2aea016c02f005a 0x157457a402f8a0e 0x9b665489208283)) (q (w 0x248429a8e3705a1 0xb4e0e18be485a3 0x14e2181c4af11e5 0x209418c433d895e) (w 0xdd63be860486e7 0xf161d08447197d 0x101e1d28bc90f2d 0x1bba0f0c1e106e5))) (q (q (w 0xd2402b800f030a 0x6a40638137026a 0x1d6448986ed0712 0x1a8c538848b0f06) (w 0xd44e94185820e 0x10362988cbc806b 0x1f6a225c5dd1a89 0x18c4e9445b8e52)) (q (w 0x11c63578b8a80c7 0x2f5a21ec0070879 0x1aec74b44758d62 0x14d635c8e2a8a53) (w 0x3a6229bc6af138d 0x1784650456d8bae 0x5c635a81708bef 0x1ef21fcc6b907f1)))))) (q (q (q (q (q (w 0x6fc03e46499422 0x7661d081d880fb 0x11922d2c5db0b49 0x1aec15840e981d2) (w 0xa961ae82a48563 0x2ad2232c6b112f9 0x1aec5a946558d5e 0x11e1d080468cff)) (q (w 0x311a349c3830da5 0x1adc4e446958d7a 0x1aee35e8a008d2f 0x2ee2369c6b712c5) (w 0x1af43b146b78d6e 0xe0c4e9838a8d7b 0x6a4464874f0717 0x1be61178a5a8dcf))) (q (q (w 0xf120b8c65302e1 0x1acc60d43c58a62 0x1c162eb8b468d67 0x359217cc6b105f1) (w 0x109402346b18012 0x109609286aa808f 0x11da2bcc1230af1 0x1ff223bc08f050a)) (q (w 0x15c61646ab8992 0x15f460b47258dde 0x1a8e35187468ec7 0xbcc23680c9059d) (w 0xcbc3518135061e 0x1ce437684b30212 0x3263be87d90f06 0xd8434e80e70c45)))) (q (q (q (w 0xb3e25787c081cf 0xfda0c2c4b30309 0x27401842f382ee 0x8fc0fd837e87ef) (w 0x3b820fdc38d05de 0x7ec187446d84f6 0x1bf446486d10e9e 0x41432581a50e16)) (q (w 0x1bb673b89f483f7 0x65a0a0c3cf0281 0x17643b143cf89de 0x1d8e507850a8e8f) (w 0x34e43bfca2b0389 0x26fc68f857f04a6 0x7a40ef8231141e 0x23dc47388db0016))) (q (q (w 0x114424c84490c42 0x1a9c3948a8b0a8e 0x1d8e3b18d5c8aff 0xa542fe8de10b5d) (w 0x1e1e2e282251292 0x1c061b787011271 0x2c4a3cbc64f1ab9 0x34e413a45d58baa)) (q (w 0x17e23edca0f0f7b 0x170c2db85fd1236 0xbc44d47eb9a36 0x369c2988891166e) (w 0x187c3138b75187a 0x14c458985b50892 0x21aa017c6a70746 0x41443048038ce2))))) (q (q (q (q (w 0x41443548099046 0x18bc3164811905a 0x8c0a5462f8d4e 0x3492011c1210946) (w 0x8b4353870f1dbe 0x5f4032819e845b 0xce443d417d8302 0xcac787470f9036)) (q (w 0x12642bf8ce09037 0xbc3538aff0ca2 0x1a9c3d9457f85be 0x338a412c3a50f67) (w 0x1ecc0e283a50ec6 0xbc29886a71a92 0x128a2bfc57f05be 0x20923d9c61f0cc6))) (q (q (w 0xbc353857f16ca 0x17dc1088cb68aff 0x544040819c904b 0x20a40d28d21106a) (w 0x1d8439b86d5129a 0x1ca429881051122 0x21743538567038e 0xbc07d881f05be)) (q (w 0x159c0f281c505c6 0x442486a70766 0x1d72040c57f11ee 0xd843538a0d0452) (w 0x15842b3820d038a 0x1a9c04086250932 0x94c72740818a62 0x88c0328b410526)))) (q (q (q (w 0x17446d2818119c2 0x2244743883280cb 0x2fc0ce8a431a42 0x341401080fb10fe) (w 0x2c00088490722 0xf9410b82250496 0x20fc39f83ff080a 0xc6c03289bd085e)) (q (w 0xbc5b283a50936 0x158410681c50afa 0x189422884990ace 0x1a9c29887290102) (w 0x845e986de8043 0x15842b3820d038a 0x1ca435386250932 0x20cc69081928043))) (q (q (w 0x67405d8d6100cb 0x172412985f5029e 0x8ac1ef8069137e 0x157c41f8a0d141e) (w 0x7b4005802f01f6 0x442481e3038a 0x1144172856703d2 0xaf421784990ac2)) (q (w 0x14c439480810042 0x1ca45e942238d4e 0x159c24e831e85cb 0x19b22bfc6a70abf) (w 0x15822fac4950aba 0x15fc18a85f50f66 0x78c2af43158d4e 0xc5432882e5038a))))))))) (q (q (q (q (q (q (q (q (w 0x187c010802f0d4e 0x25ac73c43158446 0x3b2434f455f9cee 0x1586111861f0e52) (w 0x6fc0ef82350eb9 0x7146a581ee8aff 0x1c29885610afe 0x88c18a8cd30012)) (q (w 0x8943ae45618102 0x7be29881ef0aff 0x3484102819314d9 0x13405f8d610ffe) (w 0x21240508391033a 0x101410b824b0002 0x1d742bf83df0c26 0x7bc2b1857d107e))) (q (q (w 0x247c5b281c5074a 0x36c2b08aff029e 0x334c003800901ca 0x8415e8223062a) (w 0x1ca429886a70102 0x68c73c4021805e 0x6743ff8d21097e 0x28345078dc501f6)) (q (w 0xe4431680090c9e 0x16d41298ab904aa 0xe7c72683db1626 0x265435381bf0b22) (w 0x20642480010ad2 0x81440481591069 0x2fe3ff8d2110be 0x2dc04384110b55)))) (q (q (q (w 0x6dc05f8caf13f2 0xe441088213042e 0x37cc21a88490002 0x2040e282110d4e) (w 0x14c4394802f0042 0x2fe59b88ec816f 0x1db45894193932a 0x348405d81a38106)) (q (w 0x84405b81930112 0x20421a81c50426 0x14c435380011092 0x206010802f0e52) (w 0x71405bc2250b25 0x1a9c48d8d3883df 0x7be35381ee8447 0x9567da83fd01f9))) (q (q (w 0x28f418acbcd1121 0x52c0a68255035a 0x1b7401781931d46 0x36fc03680890a62) (w 0x88c0f7820d0426 0x1a9c01086630102 0x28f448240818dba 0x104420285aa829b)) (q (w 0x2ec0a641938d4e 0xa640a642238112 0x71421a81930446 0x12a45e48d1b044a) (w 0x53c4ca86a70cda 0x712111c5310f2e 0x346c13b8225041e 0x88c5e484c51282))))) (q (q (q (q (w 0x1a9c044866d12a6 0x536254814c8447 0x9564ca8953017d 0x104622880e90c49) (w 0x95225fcd610fdd 0xe41dc42238446 0x6dc29c879f1332 0x266450f40398722)) (q (w 0x824107879f0062 0x358401c853904f6 0x2b041ae80fb033a 0x12543128ac305c6) (w 0x19b42548491092e 0x10d42ea82170326 0x14c435381bf1be6 0x44ca802f0e52))) (q (q (w 0x1ab201cc2231092 0x334c0ce842f1ac2 0x1c2e8825581f6 0x265401787290a62) (w 0x53420845618002 0x284026800b0176 0x16dc589839f0ac2 0x8ac126824f029e)) (q (w 0x8435382290496 0x14c40e28001132a 0x28340348254809b 0x18b42d980090c9e) (w 0x88c0008039009a 0x14c401787290102 0x23ea01cc9950d4e 0x35845b58793166e)))) (q (q (q (w 0x17540c98081833a 0x4114835d01f6 0x114432787970c5a 0x1b7c3288aff0e2e) (w 0x1ca429886a70072 0x71201cc995005e 0x2c56d822903c2 0x193c16f8a5f0c5a)) (q (w 0x268434688f88143 0xee43ff871f040a 0x35840db82b31a42 0x16d45068a0f033a) (w 0x17546f882350326 0x265439486a7086a 0x407d802d1092 0xe421980a1029e))) (q (q (w 0x85c298802f0042 0x270c3768838829b 0xee43ff871f040a 0x6dc1cf8aa31a42) (w 0x16dc58983df1ac2 0x93c5588181033a 0x6fc125822b049a 0x1ca43538217029a)) (q (w 0x407d802d1092 0x8401c84330142 0x226a0a6c531005e 0x34844ff81a70db2) (w 0x6746b081b707aa 0x283450780690b6a 0x16b469c81bf000a 0x5346f9862d0b66)))))) (q (q (q (q (q (w 0x212407d80a1029e 0x1ca429886a70002 0x10cc4ca8021005e 0x1c0a050c039005a) (w 0x14c43cb814f132a 0x71411287bc829b 0x28e407f8089048a 0xe4353814d0996)) (q (w 0x53629880a10f2e 0x6720c0ca0d0301 0x68e0cc81bb0346 0xbc39480fb029a) (w 0x1e5c35384330302 0xe401680a10a62 0x6063ed862c829b 0x81612281c5044a))) (q (q (w 0xe4050814d0246 0x1c5a01cc5310d4e 0x1a9c0008797040a 0x53635381808143) (w 0x53411282450389 0x14c424d87970e2e 0x60601c86270c3e 0x14c411a835d0101)) (q (w 0xee2040c9950e52 0x2dac159879f1332 0xb40d18d61036e 0x193c5068a0f0e2e) (w 0x85c33481930102 0x1a9c6f984350baa 0x3ec2488621132a 0xbc298849b0142)))) (q (q (q (w 0x604424861f08a2 0x20639480390c4e 0x193c0f9831f0e2d 0x187c24d8021000a) (w 0x6fc01c86270302 0x2a8c03241938102 0xf7c1cf8d61036e 0xb42db8b13033a)) (q (w 0x9342e8814f1562 0x8a4026824f0496 0x6fc0c9862d0016 0x3ec0c088490102) (w 0x10bc24d84510142 0x189c310861f057a 0x1ca429886a70072 0x7843284039805e))) (q (q (w 0x1362198a5f0016 0x11c040cd21017d 0xe945e489d30762 0x1344248001121e) (w 0x714017862d046a 0x1a9c3f58b130b8a 0x1892026c5310072 0x2a42050c45105c6)) (q (w 0x34843cf80311332 0x126c023826f013a 0x369c02083b10922 0x2c02683a515fe) (w 0x18b411a82170142 0x2c4c2e281c5005e 0x429886a70fd6 0x157a020c0391092))))) (q (q (q (q (w 0x136690883313a2 0x243c02381cb10fe 0x194421784910932 0x714394871719a6) (w 0xe944248b130b8a 0x3ec35380390fd6 0x85c000802f0012 0x14c40208233029e)) (q (w 0x1264023804c8303 0x14c40a7842f0922 0x64e5e4866c809b 0x67402681a395fe) (w 0x19c0c0802d1112 0x212439482170466 0x400480fb141a 0xbc02083a50b1a))) (q (q (w 0x1fac58985c5038a 0x13601c85310d4e 0x124424c804700c9 0x1b7c57f82bd085e) (w 0x53c0ce8d610326 0x2834424872914ae 0x1634000800901f6 0x17140e2802f074a)) (q (w 0xe429887eb1626 0x1342d9806907be 0x2fa020c0410d4e 0x2fa026cd211b4e) (w 0x3484026890f13a6 0x21242488499008e 0x71401783a50002 0x14c43f58b130b8a)))) (q (q (q (w 0x68c02086a70072 0x71401783a50b1a 0x1a9c3f58b130b8a 0x19b2020c5310072) (w 0xe94328858d13d6 0x1d8c14d802f0e2e 0x2c4c2e281c50082 0x1a9c29880390fd6)) (q (w 0x714020829b0cea 0x14c43f58b130b8a 0x365a01cc6a70072 0xc7a020c8a30412) (w 0x2afc40f40478412 0x19640489e4809b 0x19e00380090135 0x2fe07d80db07f9))) (q (q (w 0x209c43281051669 0x68e17687e08303 0x369a0e5c3130622 0x1a9c4e98995121e) (w 0x1694529806683e7 0x3e82102c29b04ea 0x88e35383a5178e 0x8ae00081230489)) (q (w 0x22f211aca6f10b1 0x93643288870656 0x93e4498e1d1131 0x20d40adc50902b5) (w 0x238412788d31536 0x226456c87f316b2 0x224c437889514ba 0x35a127c9e71122))))))) (q (q (q (q (q (q (w 0x3ab445740d78cf2 0x84298824e84ab 0x1c12127c7170c4e 0x361444a42b38fd6) (w 0x1eec12288491112 0x19e455788fb01fe 0x279c448886f005a 0xee619c88ee85db)) (q (w 0x71444c82ed1125 0xacc58985b50b92 0x93c5f086a70a62 0xe415980210e52) (w 0x1ca478486a70a62 0x1ca4784424f8072 0x20aa1eac03905db 0x21a445e888b144e))) (q (q (w 0xe4394869c87bf 0x93c3b1800087fb 0x1c8a208c6a70a62 0x10ce12780a10a62) (w 0x21fc42e81fb103d 0x7ee24989d30cfa 0xd840a88183067e 0x82410783f6886b)) (q (w 0xf745ea420f852e 0x83c1c843f78856 0x2c21a83930362 0xe42088433135e) (w 0x126c1ea824f0142 0xc6c1fe861b0932 0x83e24d83fd0c36 0x2f521fec2330c5d)))) (q (q (q (w 0xbc1fe893d0762 0x1a4c44a43fd8a62 0x1a7c2da82b310fe 0x85424988490ad2) (w 0x1ca4353839104ee 0xac1ea85310072 0x1044094801f004a 0x93c050820f14f6)) (q (w 0x1af446b82dc804b 0xf7443f84150162 0xacc2e382b7074a 0xbc05f85310d4e) (w 0x1ca401c869f04f6 0x2c61ea849313a6 0x2c415582a907ed 0xe401787290d3e))) (q (q (w 0x4a400f849d01fe 0x93c0508a7b0822 0x1d8c10780250422 0x9612785310d4e) (w 0x93c29886a70ec5 0x1a7c1fe824e8163 0x128c31287290072 0x8b2012c20f004a)) (q (w 0x2e3205fc17b0316 0x1364448417b8926 0xf7c0fd89010f82 0x21c0c1849313ce) (w 0x854013817b0176 0xe444248001037e 0x1a9c4f5862f0466 0xaf4254833f0a62))))) (q (q (q (q (w 0x93c53d861f0c4e 0x124431280390042 0xf641eb839f11ca 0xbc058800109a2) (w 0x21fa010c02507aa 0xaa4475874f102e 0xc4044809d04ca 0x279c31782171582)) (q (w 0x82413d88490002 0xe7c1ec802114b2 0x29ec058800109a2 0x124424b84950c4a) (w 0x14c401c802f004a 0xe47e383d5049e 0x6ec0cf40218e52 0x2cdc482402581f6))) (q (q (w 0x33a2013cda7147a 0x12a401184a3031e 0xe8c0128121004e 0x3ca45d180d107d2) (w 0x277c05f829304a2 0x14c435387871a56 0x1a74171861d038a 0xb7c01087290c32)) (q (w 0x21fc59b8b248047 0x202013cda70926 0x3ca470d802716be 0x369c29886a704f6) (w 0xa1c3718180805f 0x369c298802710fe 0x9c2e289e2804f 0x4424802f0722)))) (q (q (q (w 0xb7c0e286a70046 0x1ca401086190d3a 0x842a3836302a2 0x19a426480248047) (w 0x2fc03983e90746 0xa4c12885471e52 0x14c43538d2b13be 0x186416f82e3038a)) (q (w 0x8c1b187290042 0x386c03f8024804f 0x3d741ff8591080a 0x199c5e484c1098a) (w 0x9629886a70cd2 0x13c24b84950061 0xe7c5af8669013a 0x1cc1f48e1b0016))) (q (q (w 0xbe00083630a62 0xbc2188bc90cd1 0x1a9c2a381f1004a 0x8c16f82e3038a) (w 0x8430c80270002 0x1e445fb40238e52 0x8a40114025920a 0x8e0e28bfb038a)) (q (w 0x7ba013c4790ca1 0x840e282910a8e 0x247442c402f805a 0xe649780d70daa) (w 0x3ddc026c04d10dd 0xbc000889110ba 0x2f4c01680230a62 0x22ba017c1c50e52)))))) (q (q (q (q (q (w 0xc7443f404f9036 0x11d2039c89b10de 0xdbc325407f8656 0x27fc437887f103e) (w 0x27644d89d310ba 0x136448804d10b9 0x1ce4cf80731121 0xbc29882e5029e)) (q (w 0x50a011c023038a 0x195c190402f8526 0x1a9c0ed8a4714e6 0x1a9c64940b18046) (w 0x167c34f40bf8532 0x8439486a704e2 0x512068c0230532 0x274c02640fb823a))) (q (q (w 0x33c467684a2828b 0x171c3d4892f11d2 0x28e434f86fd0daa 0x5ee4e9811d01f6) (w 0x22434f859f04e9 0x1a9c2a0814502f6 0x2c22887290a62 0x34410581c7017e)) (q (w 0x50c05880210a8e 0xa6470f80230532 0x1c0c51c40d18046 0x5ee4e98e1f029e) (w 0x606117896d187d 0x1964e980d700c9 0x274c032803910e5 0x23a201cc531029e)))) (q (q (q (w 0x6b465681470106 0x5ec0c080390086 0x2c05887290a62 0x8c14c8143017e) (w 0x3ec0a2403981a2 0x10e011820b0a62 0xedc25184a90f9d 0x14c46b0814f073e)) (q (w 0x128c1e5842680cb 0x19404388e90176 0x10c6b181b7023a 0x22437c82770416) (w 0x151c0df86a70072 0x2fc00584510162 0x8c14c81430042 0x167c2d2403981a2))) (q (q (w 0x10e3538d8d0bfe 0x12a447c84870945 0x1960a789050f22 0x11d408e86390925) (w 0x21cc44184a30906 0x241403284a91162 0x1d3c07a84510e52 0x274c298814f11f6)) (q (w 0xa6411183a1076e 0x14aa032c023017e 0x19425f40838982 0x128c06f8c75029e) (w 0x11444e9853101d2 0xe841db80d10016 0x88c0218415017e 0x842a380390db6))))) (q (q (q (q (w 0x8c14c81430162 0xb8c0a7890480cb 0x19425484790c46 0x1b6c1118043082a) (w 0x151c4e985310072 0x2fc00584510162 0x8c14c81430042 0x15ac33f403981a2)) (q (w 0x20c5348bd480cb 0x8c394863715e2 0xe2436987528107 0x20347cc81c70ad6) (w 0xa3c13888011026 0x274c44a87dd04f6 0x8d414786bc8163 0x2ab442e40d190ee))) (q (q (w 0x2a8406b80130116 0xcac032408b8cf2 0x22a445588af051e 0x3441b5808b10c2) (w 0x3872032c87f13a6 0x203c7cc8b0d1216 0x2c40328813101a 0x16d42cf835f10fe)) (q (w 0x1864313854713a6 0x1a9c041869d0d3e 0x8c0fc87290a62 0x2232032c0390042) (w 0x19418a408b9986 0x76c5db40658a62 0x20c5ac89048163 0x274c33c89611136)))) (q (q (q (w 0x84442240d1851e 0x3a60ed86750632 0x22a441183b9115d 0x20341dc87fa81eb) (w 0x14c407a80d11026 0x3a02068c0210a8e 0x22ac45e88d70cf2 0x34651e853101a2)) (q (w 0x1c3c43a813910ed 0x3a443f80d110f6 0x28f4032822b0162 0xe401085470046) (w 0x2c614d867480cb 0xcac3c8847510e5 0x249c42e8f45088a 0x1d3c36a84a90946))) (q (q (w 0x23ec49789050fde 0x3464e987290a62 0x128c2548b0304a9 0x53c50e89270c4e) (w 0x8bc394853101a2 0x17ec6b980290ad2 0x16a404d808910fe 0x34f403682770b3e)) (q (w 0x2a3418940298d4e 0xaf430e84a301fe 0x53c24d80d080db 0x21740368c750c46) (w 0x10a45a0808907a2 0x16742e1820504ea 0x251c04586510b3e 0x8340ee8d590bf6)))))))) (q (q (q (q (q (q (w 0x14c43538029038e 0xa6c0588043085a 0x842a3802300ca 0x1a9c7bf40298072) (w 0xa201cc0230536 0x2c40218039082a 0x151c01180650536 0x945e140298042)) (q (w 0x274c59b8025920a 0x10e6ac80398002 0x19640487911021 0x10c2c687c70071) (w 0xa401085470046 0x28740a780248073 0x274c7088add0c32 0x276a012c0010a8e))) (q (q (w 0x36244e9808b00ca 0xab469080250926 0x1ca4298803904f6 0x212400080210046) (w 0xab404040258052 0x305c04180230073 0x442489d30d4e 0x94011858b0052)) (q (w 0x10c0208f7e8087 0x9601186a7004a 0x162c0e785c30325 0x226c1b7870e8083) (w 0x348407f89db0dce 0x9ec15680471c22 0x1c0c6e740438002 0x38d418f814f01fe)))) (q (q (q (w 0x167c02185ff041a 0x151c4e985310d4e 0xa4424888912a2 0x8c01284150082) (w 0x8442fc40418042 0x1de2021c6a70bfa 0x11e448889b16b2 0xa4000858b0a62)) (q (w 0x8c012841512a2 0x19401c85fe80cb 0x10544a880430082 0x274c01186a7004a) (w 0x9601480011092 0x1b8440f83290d91 0x274c42e8b37112a 0x180404e833f10fe))) (q (q (w 0x2d646e040398a62 0x224c44a881f1132 0x20c021c87f0083 0x212401085470072) (w 0xe601280290002 0x365a032c0411111 0xc62036c6691af6 0x1b430c831b15e6)) (q (w 0x1b601181bf0042 0xa4424800100c9 0x151c012803900da 0x381c01140258042) (w 0x38640004029804a 0x13201cc0250046 0xa44f380390a62 0xe60418025005a))))) (q (q (q (q (w 0x1a7434f86190a35 0x8601087290072 0x141c3f78e0f1479 0x7cc01280290ce2) (w 0x224444d80230042 0x215a010c0210a62 0x187c1c885411d96 0x21ac2488569138a)) (q (w 0x841768bf90ece 0x2312011c6b90d5e 0x1ebc01140258d3a 0x21f408288d91226) (w 0x94176886b105a 0x8e35a86af0e52 0xa631d863f1189 0x132460580231161))) (q (q (w 0x941768bf90922 0x14c435786b50052 0xfea011c0210e52 0x18fc44d40258e52) (w 0x11a012c021004a 0x202455040298cfa 0x12a42488c0b0ef2 0x84298802917f2)) (q (w 0x1c8a014c0250046 0x28fa01cc2d91ad6 0x1bd426f845d019e 0x1b542658a390342) (w 0x1fbc1e1892f0f16 0x12141e487790ce2 0xe433e8d610c02 0x14c401080011536)))) (q (q (q (w 0x8e01480250046 0x2a012c2310015 0xdf443e40298286 0x27ea01cc9d11062) (w 0x13604681d11006 0x1ca40108c57166d 0x13e027886080cb 0x315c011853100e5)) (q (w 0x8416c80650e52 0x1ce0be819880db 0x1bd4542810b11a1 0x2cd4448885d1132) (w 0x20654187ef0786 0x2dc44484083890a 0x274c30080830117 0x544298802300ca))) (q (q (w 0x841b0872918ae 0x1244334408380da 0x84041863b1816 0x8462b808a8107) (w 0x208a04ec5310e52 0x13c74d863b1346 0x220c458887306de 0x315c03289d310c2)) (q (w 0x14c401080230e52 0x10bc356404f8106 0x59404040d18c46 0x274c300863b10de) (w 0x1d3c027809d01a2 0x1b44e9848511f6 0x14c4010802300ca 0x126c18d40238106)))))) (q (q (q (q (q (w 0x13e010802305aa 0x1cc3cf89130995 0x3b2032c1bb04de 0x2fdc5b78bc302b2) (w 0x23243c985391aa2 0x1b66b084cb0df6 0x1b403d8bf10339 0x3fc539814f00ca)) (q (w 0x18fc6cd831b00be 0x13c3118af70602 0xb401a82d50aee 0x14c439480210046) (w 0x16ac55c85b28043 0x29f4492800a8047 0x13e08a8862806b 0x19642c867710cd))) (q (q (w 0x33d2036cc7b10d5 0x18dc4cd8b5d1c8e 0x131439d40738bca 0x179431b85cf099a) (w 0x1cea039c96900e6 0x1b7203dc9ab1796 0x13e2040c63b15ce 0x2b3c1f384a10232)) (q (w 0x20e010840d089a 0x27641886731085 0x25a2068c0810045 0x1ce2f280731e12) (w 0x2262074cd2d10b9 0x22ba076c8931296 0x3d6039887b0cf2 0x87208cc2310fd1)))) (q (q (q (w 0xd5c1aa805d0472 0x12bc3fe888e8273 0xdc60241458952 0x157418f40378132) (w 0x1f8a091c123094a 0xdb443f41478872 0x3d8459a414f906a 0x5f60ef83b482f7)) (q (w 0x60641183291105 0xdca0c7c6f110c1 0x62c1b1419383c6 0xeb438686e4833f) (w 0x118c178803301e2 0x3543748135026e 0x12cc0d48b450dfa 0x4437481368067))) (q (q (w 0x31540d480330dfa 0xce19784b3020a 0x356a06aca490079 0x3a7a078c0070042) (w 0x1024065410f821e 0x130c25040cb9b16 0x2e1a0ddc0210892 0x841d78d9f1992)) (q (w 0x24120e7c5dd0a8e 0xf1c23541ef895e 0x7e62ee8d4283e7 0x175c2e08b5b0e09) (w 0x14c4010831683f7 0x83e60a8390840b 0xe9203dc63700f5 0x138a10acc991b3e))))) (q (w 0x6210ec43902ca 0x203a111c285011e 0xc5c482422b811e 0x227c62088b6845b) (w 0x88e11186a4849f 0x2c5a128c7810915 0x17a417c42559b5a 0x137cb730fde))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,74962256289212361784475776),(12,15975456864322124636174),(16,16309280983),(17,1071980969685581992),(18,96218744242310),(19,1135043461982658740),(20,792729751483719814),(22,1581239),(23,96218878451851),(25,2454424128106622600863722479165454),(26,824258249356419210),(27,435807790716356108556700885127),(28,1135009371148263485),(30,133605495619799),(31,7969898747490334834823),(32,9150666050924544794671),(33,9150666050927229861935),(34,576529477887778875),(35,138555109884056),(36,124259512213643),(37,100617260572810),(38,76170813119880326979903527),(39,1035927976699158551),(41,4501550551666811920431),(42,1004403330808021039),(47,102816619577490),(48,31435871780638147534438414),(49,1974401),(50,1089973376619864118),(51,9866182799),(53,36271648864106050285371436),(54,1135009372893569078),(56,138555110080629),(57,16711630971),(58,1094495120404078731),(59,61057026490673648194666635),(60,8523413693229625106605),(61,9335174031209743958220),(62,53199119357152700186869899),(63,11806479223652350386231),(64,136905506963637),(65,1094495670428696791),(69,16913219677),(70,1135033564565299302),(74,1697181528371671154694),(78,1135009371148738588),(79,7896075758342134489233),(80,1094498968694907027),(82,63140926257734657715737494368144728136),(83,38690127697123120064577550),(84,1445703312900284454),(85,7969682573058819367055),(87,1121499123834839191),(88,1085490118025142441),(90,11437274089914821189654),(91,71939572589096243238903976),(92,1540278906014588953),(94,842273747377684630),(95,1004398935513636999),(96,999917328266371207),(98,16624574905800796888285198),(99,10552798666439797186579),(100,6957173540361199308395957176426521),(101,1121528813870227632),(104,9187573054273859698856),(105,28110587807869520008265734),(106,1094496219915960474),(107,70374851567630),(113,6899906538516784431238),(114,133605830647955),(115,9335151513211137122482),(116,1540331134025130066),(117,9335052420824926757018),(118,13577920657409239253040),(119,282277532887434866873424109578),(120,1094501167717859475),(122,119859250684024),(124,9187437903399454187670),(125,7932807100959110078600),(135,11437373171306787553299),(140,594283157027587551196007940235),(145,70428452388232082201436313),(149,9334966834837874622625),(150,1657386792527913033),(151,9335146994218279608473),(153,316950131259015956098381045848),(156,6368978691052274390141319340474408),(158,1080983769819603056),(159,3209981193196400885774),(160,131957033328807),(161,96768768483467),(162,1094495115034959961),(163,316949224343263281998092230681),(164,6899883986427813683214),(166,76171182090813144554660010),(167,105563585749051),(169,963856092365529116),(170,3210026233591258021926),(173,576527828620107805),(179,599232500440088165882096926854),(180,6899906534668695126150),(181,38688024574640084908064806),(183,549711573584510973498450698262),(184,1035949972367917177),(188,102265051635847),(189,819725509113602074),(190,614090803558139192279955792041),(191,3383607),(192,8043645190834743615543),(194,304569822991052681677359218713),(195,76473708765689471380701358),(197,119857237680263),(198,136905372786904),(199,981886985562406939),(201,1121523313359118505),(203,121510666264714),(207,981887534513750151),(209,34456525938062699905761286),(220,282266651374322594358569009170),(221,1094492921246458006),(222,222104838832168),(228,11437526291494759424041),(229,6287829244992428595538186706436102),(231,1094501717474091146),(233,14630740083),(236,1035949974918717653),(240,1121499123834757255),(247,576527830633603152),(249,230281330858954635311359008774),(251,1089987120515678387),(252,133606166544550),(253,1139543212044296410),(255,891425031574052344718489616454),(257,53174921293828390166853875138845392906),(258,14967038075),(259,6752084858804235624474),(263,9335174031211019157697),(266,133606166700236),(270,104576584920183399508426811),(273,576527826875179025),(275,131954280636463),(277,1080943082922696719),(278,1089990965181743184),(282,9150449853955188408377),(288,9335115473419337425074),(290,100617059377302),(292,9150404801458388541468),(294,9150666030035837517881),(295,106394622747093497941901392),(296,1932092624492707862),(298,64683139704580399499280409),(302,93693817303194937204064271),(304,139104932995288),(305,11142342363015744405542),(310,1094506113641406611),(311,38690238463187844099219515),(313,792729752825872427),(338,71937986173611153112129687),(344,4169256924873861939225),(346,842273745968119942),(348,37783470306985982367899704),(351,17833685210871661313736710),(359,544999332760969272),(360,16308986039),(361,1089973926376087722),(372,34759827421229969580310534),(377,986391134678147211),(379,38690127778219801409232943),(381,562999985562935343),(385,13872496542763753201751),(389,981902378725490711),(395,16242131067),(406,767614100285683728870908674075),(413,102816485367922),(414,1585337445699518551),(418,91276150149420264703877134),(428,8681188259887607844023986186043407),(440,37178638210076920007311374),(441,136901748514982),(442,124826129301236979065348118),(447,37478951172067865624117276),(448,57495520284459820070003692962251505690),(451,8966104026351018393747),(453,175926223011888),(458,121504625803352),(461,549501281308737583),(462,129361814882703317731336218),(474,614090803558139192279955792038),(480,4612104892779514535976),(482,1139531116678127770),(484,14967038042),(487,121509659238538),(501,14228717645),(504,1089983823323029677),(508,226506979254320),(512,8523413698176286384262),(513,576511335945920571),(515,75263823593769874975285383),(517,106114214764689),(518,1094495670428688586),(519,134702188298408),(521,139104932790386),(524,1135026962529476624),(529,842273746907775115),(530,1035949974515802259),(541,133054934393002),(542,1035948325248360595),(545,106114214731921),(549,133606233923750),(554,8191345281055344517277),(555,549711571813506445533487226902),(556,128108541304966),(557,1099011914909606109),(562,37783174906860530037088278),(563,70374851797017),(566,1071952929722081295),(568,193522435817501),(569,4169256925423617753102),(570,1441220604597854264),(571,4722659249833927458833),(573,986391133134340230),(583,515044717463179285298995609736),(585,1116998272919207993),(618,120409073868934),(619,9335174024610325127337),(621,6287707926264115781526423093952522),(630,224306345467980),(635,67103500542408130997485714),(645,102816082632846),(647,1558296054712647739),(649,224306613780509),(652,1139544312226996437),(658,31131869222130632009891854),(659,11806758476520289214520),(660,1441214007528095791),(661,136905506881749),(662,193521630511121),(666,193521630543889),(667,193522435842136),(671,12953485457),(679,1974494),(682,1085498366912831664),(683,1139547609620906184),(684,9187577554025263595719),(685,76171514118675878886400139),(694,132505849667754),(697,14698373259),(698,1117012566838542363),(700,75264487744112170787782809),(701,213858971246598),(707,963870379573919758),(711,28724166778),(713,71939572589096243238879400),(732,37783101318056363772248104),(734,4132561606655254822952),(735,7464233779847732961745848897241160),(741,39549218670828435062730467063699283990),(742,4722884429816101527578),(743,139104932790395),(745,74962440810696296556298390),(746,76171182144857989350785196),(754,16241868923),(758,34714767393886930482439828955750449676341016428584),(763,1044962122311000233),(769,1069617372876151744336341958694),(770,103367696003077311214313494),(775,7545972485668694533214476157222994),(792,61811698261949741990416655891613311028),(793,62128514588697),(794,8276139231400154668476577471692850),(803,1121531011081502901),(804,124257364730029),(806,224306345377817),(810,68727664738333),(813,15385679000908801212475),(821,136904768684149),(826,1004403334030155945),(829,14610379820359375077434),(833,15973335193),(837,118209782390931),(842,4501550551668355506232),(843,10588976095992507539512),(849,113643565487816607464349721),(850,28992077946),(853,9187573043827760636039),(856,73451025178174335816687755),(857,4501550551669362327608),(859,76472675207523408401670200),(861,4612235524108555132988),(863,213856219643910),(864,38690090808156164995727385),(865,216055242899462),(866,218254266155014),(867,213308745809960),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,3449143),(874,3514655),(875,3547451),(878,1121530463943147702),(879,9298276039463032750258),(880,126456051392551),(884,3449113),(885,3514649),(887,27202970889757340920266758),(889,16980517040),(890,576527828620255258),(891,194069641224206),(892,102816149790862),(896,8965680619808405020686),(899,136351656190009),(900,139104060399773),(901,252231818252861462),(904,162181455118376),(905,132506319167658),(907,9003105606937009897652),(910,1445758287944736782),(914,5800992002147725756342505048260614),(915,316946806048744545341571121166),(917,213310893555784),(919,1360149213027319825),(920,1589801458478759958),(921,72544146395566073649102998),(922,1400676665629884454),(924,3547447),(925,1121530462466654360),(926,8744747577974642131092),(928,3383611),(929,3416379),(930,139104395796656),(931,136905372786864),(933,1139547609419579561),(934,9335169514413695000733),(940,3547457),(941,3252579),(943,37480131907821365445066780),(946,224306009833544),(952,130857722667147),(953,11437823592292419944470),(955,3187027),(956,8389353560),(958,3383639),(959,1139531664017686696),(960,3514711),(962,990912328102002771),(963,1085498366711161005),(964,121510666248348),(965,3514715),(966,132506319544525),(968,8389353552),(971,1017936125963493551),(973,138548934615101),(974,157234122432526),(976,11806492703664504242205),(977,1841985993033465862),(979,3383655),(980,3449191),(981,11585073225236054728730),(986,134702725243034),(987,1085466477988216974),(988,999920078253432971),(990,76171182144857986464825486),(991,4722915984153571360816),(992,544999332760977464),(993,4381461043096104420541146531512456),(996,3416435),(997,3449203),(998,1121528812863652044),(1001,62476312257366017395436919340032163912),(1003,576527826875285560),(1010,4722915984150953918511),(1014,8966135555948537143477),(1015,70376932212816),(1016,27918336122),(1017,28186771578),(1018,28455207034),(1019,4722915970408535080982),(1020,16175128798),(1022,1094495120471548039),(1026,8855301932278463569979),(1028,981884784526180375),(1036,648544737774878746),(1040,117659959230487),(1042,1040455770481967273),(1044,1288079524898250777),(1051,133606166577322),(1053,8486322008206566809616),(1059,14832836817),(1069,8855473083357954695207),(1071,216198623455789070),(1102,216198623455789073),(1105,136905372663977),(1106,136353804386393),(1107,1135024762164027481),(1110,8855504605810728960144),(1121,139102986526891),(1124,3383583),(1125,2629919),(1126,1139533315969523885),(1127,1139540463063883979),(1129,136352328237113),(1130,842269348727021703),(1132,157236270161942),(1134,4722884447410435317786),(1135,12550815771),(1136,3449209),(1137,3088705),(1139,133606233923782),(1140,119311441690777),(1141,3383599),(1144,544999332492476472),(1146,1035947773545725979),(1147,1040455773166362759),(1149,27717009530),(1150,1004420377198420115),(1151,1071952930192629902),(1152,4722915988552423243832),(1154,70376932180048),(1155,11437499272096353927190),(1156,3481959),(1158,8781699614017601216678),(1159,1121528814339891369),(1160,9150679567226287751366),(1161,3547423),(1162,1071959527396786318),(1163,4575283464424284061736),(1164,11142297321521979711530),(1169,100617059221639),(1170,100617059246215),(1172,1139547611298709656),(1173,1441214007528063023),(1174,1094502268303753416),(1175,28723642490),(1176,1292558934397468686),(1178,12550594707),(1179,75264635318068610969821394),(1180,157236270161934),(1181,15200662114419358572592),(1183,11437526296992653131814),(1185,999917328803635350),(1186,127005875372207),(1188,132502896615563),(1189,13577348635934797389872),(1190,157233853964302),(1191,2629947),(1193,136904768675993),(1194,1139547609285173400),(1195,1139543212849643722),(1197,1121530463808848073),(1198,3514721),(1199,2892097),(1202,120407060603014),(1203,102816284008475),(1204,16912957563),(1206,102814874558598),(1207,1099011913835569335),(1208,121509793718447),(1209,75264635367608206870896850),(1210,414379548592275504),(1211,3481903),(1212,1135007167763120182),(1213,1540297598853333017),(1216,16912441435),(1217,1544765462205054998),(1218,1950161454934712345),(1219,3449175),(1220,23018520590),(1221,396364600662245398),(1222,1842129483595890698),(1223,252231819058167830),(1224,12953321521),(1225,1292563332980850710),(1227,38690127697123120131727374),(1228,3547439),(1229,139103053766856),(1230,1117010367546597430),(1231,27918860410),(1233,136905573982361),(1234,1121529912374952103),(1235,106114953126063),(1236,136904701575369),(1238,106115422896301),(1240,4722915985803577016370),(1241,508963938403483665),(1243,1071959527463968934),(1244,1139531116006826159),(1245,16174817455),(1248,38688024574640084908032014),(1253,396364600662237198),(1255,1040432130981970062),(1257,1572993),(1258,995394484165582994),(1259,8781492448434473517195),(1260,13208413754460270542886),(1261,4722659247634971279374),(1262,562998336295469085),(1263,1071962826737049773),(1264,216198623187353614),(1265,74962293218737005958398120),(1266,70376931639310),(1267,16644964481),(1268,75264413966151874183348393),(1270,3481969),(1271,1842040971433844776),(1275,1080963428250927248),(1277,8486484158686758821927),(1278,995407130629849244),(1279,14631256091),(1281,134154512908402),(1282,1918659564040838266886),(1283,38688024574640084908064782),(1284,9187550532427432247465),(1285,13208332681418425950255),(1289,139104396001450),(1290,1071952929722843179),(1291,1071952928111419431),(1292,111234163051854857649913873),(1293,16980344949),(1294,139104597450972),(1296,9335052420824927125704),(1297,8191340775256492564627),(1300,37176867300126197023129622),(1302,1139481082657153112),(1303,11142698173774585741350),(1304,963873136339804299),(1306,1139540460647653546),(1307,562985691509047338),(1309,38690127778221451213463577),(1310,16107307089),(1312,8117553796212875288733),(1314,549505679355207728),(1315,8781474434036165386382),(1316,1094495120404332698),(1317,7084252354570109820987),(1318,8191349782456284315798),(1319,113643749955257344492765209),(1324,139104395927756),(1326,14631256187),(1328,8966117539351138853014),(1329,1139532766213939354),(1330,138554706968699),(1331,1585334694974251033),(1333,999917328870744214),(1336,396364601467551766),(1337,118209782145162),(1338,576511335744094230),(1339,999919527894032538),(1340,157236001456153),(1343,134702725243050),(1344,1080983769819512859),(1345,70376932212824),(1346,4722915972607826870298),(1347,38690127751168515153149978),(1349,134156727935186),(1351,13577668391508340703279),(1354,1139543212379611305),(1355,1085494515534741673),(1356,139104932995276),(1357,12953297049),(1358,576509136183967766),(1359,157234122432534),(1362,1558314196654440474),(1363,342314804574240774),(1364,1139541562776838349),(1365,396364601467518990),(1367,70374851567638),(1369,37176867295618198812311566),(1371,100616656593031),(1375,576510784042360857),(1378,4722915955013493080090),(1379,9335142493365686681770),(1380,8486502191785355919560),(1382,4722915952814201389078),(1383,999917878962176135),(1384,1396163716999209010),(1385,10589570640966067421232),(1386,120409074057373),(1387,13356163207),(1388,4501550553319300980824),(1391,157236001693722),(1392,100615582834826),(1393,136904701575337),(1396,1892574),(1397,837753101829955608),(1403,1121529911972389045),(1404,124258371461295),(1405,999920078253867213),(1406,1121528814205984976),(1408,9335052420824927150280),(1411,1121528814004240556),(1412,75264118773201901591347400),(1413,136905573965977),(1415,999919527893885067),(1416,16980336845),(1420,11806425149669825175577),(1422,193519952724033),(1425,195164521971718),(1426,576527826875252784),(1428,36574175471422335386845231),(1429,596759038729620380977033912376),(1430,824242854582960266),(1432,842273747645841542),(1433,8486502191235264340118),(1434,70376931672086),(1436,1116992773347090489),(1437,1966209),(1438,7707632599821125204926016757661747),(1439,29058351118),(1444,576509136183967758),(1447,999917878961684563),(1451,12550619187),(1452,16644243545),(1457,2031745),(1458,9187550532427432255689),(1460,1085498367919333552),(1461,1585403418477854812),(1462,9298276039463368556754),(1465,68723839295536),(1466,1139544311555875029),(1470,16175030487),(1472,544986136809275417),(1473,1818670),(1474,990912328639144075),(1475,1071983720075436198),(1478,9150666050924545441848),(1479,999919524135018579),(1480,157240632500238),(1481,8523395679932774531207),(1483,576511335207223318),(1484,139104395927753),(1485,1094495120403964043),(1486,1139544311555645621),(1490,63475173277808086433841299),(1492,106114214789265),(1493,2176950012070290743302),(1494,12550774938),(1495,999917878961135639),(1496,13651694112460438921266),(1498,227057742012475),(1501,121510733349021),(1502,111830139842387967987900435),(1503,71939646596776408078729384),(1505,1135043455740772441),(1506,1116976279062528092),(1507,132505379938449),(1508,136903762043084),(1509,136903761952921),(1511,136905372664009),(1513,16980345005),(1516,8966117539901095518355),(1517,1441220604597854256),(1518,9335174029561080225960),(1519,139104932823221),(1522,1089973926376145066),(1523,8929300622291043270836),(1524,133056746307754),(1526,972895730300797011),(1527,102816619602074),(1529,14966014038),(1530,139104932995265),(1532,136905506881717),(1535,9335174031210750632136),(1537,9335174031209609765079),(1539,24763383822),(1540,133603213631642),(1541,1121529911972421813),(1542,139104933011692),(1545,1121529913381937353),(1548,139104932790485),(1550,1288131758479573079),(1551,1589872933513396311),(1555,1842034374364004401),(1557,93696068076206599713513494),(1558,157236001693710),(1559,52174673570798058536599606361535627304),(1560,12953297041),(1563,1094495118525128843),(1565,1121529913046376658),(1569,1089990971155439762),(1573,12618090910408166268950),(1576,4243161012903637884942),(1577,139104932790453),(1579,139104530170037),(1580,139104530301109),(1581,4722915955013493014554),(1586,111611974123661),(1587,157242646298646),(1589,1080970025589129360),(1590,2140056523923073073162),(1592,562998336295403549),(1593,3099395317539249807366),(1594,102816284008602),(1598,1071980967940710539),(1601,224854087524358),(1602,1441220608355999797),(1603,1747432393037717551),(1604,222657211752454),(1605,11806492703664504217625),(1606,1819489987075645487),(1607,120409073991837),(1608,1089973376687399081),(1610,12550791322),(1611,1139543211104600221),(1614,188572150399041),(1615,342314804574281734),(1617,133603213615274),(1619,106114483224721),(1621,28723593281),(1625,1094501717608415436),(1626,1121529913046163637),(1627,1040428282691272873),(1628,12550750355),(1629,1360193193492398094),(1632,11585104750433446281245),(1634,1103514961828012178),(1637,39549218670828435062730467063766638614),(1638,1117025214175502509),(1640,98416425255046),(1641,8966135548799832473746),(1642,8486502191235264069766),(1644,1094498968963571890),(1645,73450582456316567458594962),(1647,127005875363990),(1648,71939609680754869359984774),(1650,1135039063399309484),(1651,623997044361407791257596911796),(1655,12953264273),(1656,1035947773545898086),(1657,837755301188812822),(1659,164380478373928),(1661,4722915948415617941542),(1662,11437499272096421175334),(1663,12483256435),(1664,16174817453),(1665,1049460773398061206),(1666,1071983720074961031),(1669,17833574512392270791196678),(1670,28110181767801028426719238),(1671,1116994970424639603),(1672,76473524208164645633589402),(1674,34759975017706603029930001),(1675,1139544861110395091),(1676,136905573998793),(1677,130857051988138),(1680,9664061455),(1681,9298276039463033053394),(1686,1540279456911474743),(1687,12483526683),(1689,133055739748507),(1690,139104865894573),(1691,1139547061408858292),(1692,9298240007917234692266),(1693,824256600088977543),(1695,999919527357014163),(1700,1139541562776576173),(1701,139103388950701),(1702,102816082665626),(1703,9335137993064527020204),(1705,1117012564556595289),(1706,118210050842771),(1711,127558852591782),(1712,138553096110173),(1715,102816082608270),(1718,67103352950441142543122578),(1719,8523413698176957669511),(1724,132506319184045),(1725,1121530463741853863),(1728,1067475718978773158),(1732,16980517084),(1734,132506990543024),(1737,139104932954293),(1740,16980541681),(1745,1121524415823773900),(1749,14362542169),(1753,8597218688323234226386),(1754,1818799),(1759,1071984816164249742),(1762,515041091275998237371667669128),(1763,134702725243055),(1765,132504104632497),(1772,119311374590104),(1774,175926223011896),(1778,12282093703),(1779,9187577558970112794791),(1781,9187577558970112794774),(1784,8781713152855103619244),(1789,819740354534367366),(1790,1085464278965002406),(1794,8080516165936191045776),(1797,8892402627797902033067),(1798,139104395952301),(1799,12953395345),(1801,842273747646120104),(1802,1135041812513841332),(1807,12550799535),(1808,1099011914909573335),(1810,224852074258438),(1811,1841985993033531402),(1812,8191345281055143190685),(1815,16912441459),(1816,102816216883354),(1821,842273747176317063),(1822,34155253799430815851380785),(1837,1040434330542112918),(1842,118209782268039),(1843,1040437629345456297),(1844,71939166783244619765596315),(1845,11437499272096421175318),(1846,76171366630310925731004551),(1854,67078330220569),(1861,9150620988537844391975),(1862,1094495120403939478),(1863,1396163716999208998),(1864,6125438744705404038538038238920710),(1865,1121515068699803817),(1870,842273747176177799),(1873,118207768879242),(1874,842270996987723910),(1879,6937420966373134871370592548429897),(1880,157233317101585),(1882,222659493994568),(1885,224308761436232),(1887,127005875183751),(1888,10847144907794660253719),(1889,614090803816416128956676489358),(1890,120410147537030),(1902,1819486138248028170),(1905,16175055023),(1907,213858702778378),(1912,34155253821948813988233265),(1913,16980516957),(1917,1860057018808033302),(1919,67074571862064),(1920,136904768585881),(1921,1121528812057993369),(1925,563012080190840879),(1926,1010267275345457863256197890086),(1927,67074571862072),(1928,139104933011687),(1929,61479310125936853532365404653599686696),(1932,222654258888719),(1933,1918673077040220094479),(1937,1071986467243679917),(1938,8966189603542111928454),(1940,130855441146029),(1942,133602945179798),(1946,139104933011613),(1947,139104597450845),(1955,8357145077019869316715452056477752),(1958,157242377297934),(1959,16643727447),(1968,12214525975),(1975,211692274780913678),(1977,130304678666394),(1980,16912711773),(1981,12987642871347533578327),(1985,1103484724587069579),(1987,1139547061072363632),(1988,1139541007517220880),(1998,1139547059864952989),(2003,1071986468384489611),(2006,6899906536868389470346),(2010,134702188167317),(2013,139104932823154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3a142c3a70171 0x7ac76142ab9a46 0x1d647a342b39a0a 0x17b215bc7830efa) (w 0xb7619983370cb2 0x2b22171c0210d51 0x841d084c10892 0xbb62ac849e85cb)) (q (w 0x269c3de8ca30a91 0x8bc2ef86f9053e 0x309c3ea863085e3 0xc566458baa85f3) (w 0x8bc2ef8d391c3d 0xc862578470863b 0x38a21abc2891139 0xcd4592437d8a42))) (q (q (w 0x4ac1c943898502 0xb41178af917ca 0xe861fa89168257 0xc421d1c02b11a9) (w 0x9ac21d43ad865e 0x9ae2e180cb15fa 0x1aa21dbc3cf0d3d 0x15c07743b9840a)) (q (w 0xf1e28086b681df 0x1cf21e5c7a30c99 0x7a40b843cf8902 0x8246af43d583ce) (w 0xd0456643d78422 0xe0c4e98b350fae 0xf7e016887e87b3 0x6921f4c5dd1e49)))) (q (q (q (w 0xa3c5b943f58e4a 0xfee0ac882287ef 0xff62a3878d1965 0x1caa0fcc1f9112d) (w 0xe921ffc5030a0a 0x225a202cbc90a56 0x196c44b440999b2 0x1eec3c98a188823)) (q (w 0x7141178ca28853 0xa4670f82970522 0x2ba2215ca311929 0x10ac005819f09d2) (w 0x64465c812b0a92 0xa4434e8c95045e 0xa5c0e28dc70726 0x884169412b8722))) (q (q (w 0x4ae01682910256 0x8ac432885b0189 0x202a062c8490d72 0xb4a0cfc8ab06ae) (w 0xe42148c02d0452 0x22b41c843578496 0x16c2215c1bf0d3e 0x1a7c34d89fd0c32)) (q (w 0x26b41c8824b04a6 0x6be1488393035e 0xa8c21581910369 0xe4c09583911a02) (w 0x6be0d7835706c6 0x83e5fa8f11041d 0xc5c15e80c51505 0x64429083d706c2))))) (q (q (q (q (w 0x12a426781b5079a 0x20842808bf50cda 0x85c108847d0256 0x6bc0e283910552) (w 0x83c0168be50726 0x203a062c73b0c8a 0x67c44e87fb0c66 0x21245ef8be5042e)) (q (w 0x20847028bf5005a 0xe4c095888f06c2 0xaa413d820f005a 0x3145ef81c50722) (w 0x6740da4191835e 0x2406d85c7010a 0xaa40c88cc506ba 0x7145f283930722))) (q (q (w 0x31434e869f17be 0x3160d7802d041e 0x1a7c5f3859b14fd 0x2f9206dc02d0d3a) (w 0x1dca0c8c02d18d6 0x3dbc37e82170da2 0x39a148c1d10352 0x2082073c63f05b2)) (q (w 0x144c29c42d9805a 0x1c2c39b8e2512ba 0x24c41a85710622 0xa440d886c1065e) (w 0x201c5b188931132 0x22941c988490dc2 0x4ac016888f018a 0x23c148435785b2)))) (q (q (q (w 0x23c01989ca86bb 0x60c1ae88b70067 0x21241ab80a3036a 0x223c06288a50726) (w 0x217440f82d90256 0xb442e42d9805a 0xd7635a853c86af 0x71c40f86c11131)) (q (w 0xf362ee859f170e 0xf341b184e9158d 0x39c4f38ae90a66 0x383c2ca8569038a) (w 0x6bc06282d906ae 0x2ba21e6c02d111e 0x1a6c3c482ff0482 0x6c42ca83cd0d3e))) (q (q (w 0x6bc0628e0f038a 0x54453a424185b2 0x1a6c28082ff06c2 0xe543bf43cd8d3e) (w 0xc5c59a815106c2 0xd8c2cf8bbe872b 0x10ae2ee812b005a 0xc4c0e380310015)) (q (w 0xe9c53886d10c1a 0x6944c58b350dfa 0x10ac0a8817702ea 0xd5c44783cd072a) (w 0x39c4f38897114a 0xb640d780c5038a 0x2cc056809f0482 0xb44108e0f0722)))))) (q (q (q (q (q (w 0x27c1578390813f 0x23c7c4869a813f 0x2ce0a38c510c4e 0xce05980331015) (w 0x2ce4098d15115d 0x23c4c440338066 0x51e41187fb1896 0xce01986b50165)) (q (w 0x21240c18f9d028e 0x152c095888f036a 0x178c04f835705b2 0x39c44b80c5114a) (w 0x2cc54a81c48167 0xb441082d9035e 0x824108844a8167 0x6bc07381c50722))) (q (q (w 0xcc319819e81cf 0x225c0c88147042e 0xb642a5888f01ce 0x208406288a50166) (w 0x4ac1ab8849005a 0x3e7404f81b50306 0xe4c062809f036a 0xcc09586828067)) (q (w 0x348456981a6813f 0x21245f2820f13ce 0x27dc0a8827b005a 0xe4409583930366) (w 0x85c40c40b38066 0x9ec09588490166 0xcc1c981b30722 0x27e04f85d702a2)))) (q (q (q (w 0x1ae439788eb0851 0x454690885e8167 0x212401680b31002 0x4fa059c363042e) (w 0xb405988650456 0x9ec1b182171092 0x372c17f8d988167 0x6cc04f83610166)) (q (w 0x4ac01983910726 0x189444b4033911e 0x2ce2178250813f 0x2cea062cbc90e95) (w 0x2f24629406380c6 0x3c6078889681cf 0x2b1454287e71679 0x4ae031867311f6))) (q (q (w 0x21ba09fcdbf0cd9 0x51e44d889105f6 0x275a0a6c2250299 0xa741cb41758d4e) (w 0x64603187be8307 0x2a2a0cfc2430b79 0x4e20d7cb6d0c82 0x83e10082c70646)) (q (w 0x1da108c2951bf9 0x151c0404077812e 0xcc2e380e68103 0xfe463940979b26) (w 0x23ec59a84b70976 0x8ae031866f0caa 0x226c04b807319e5 0x20d440f81050456))))) (q (q (q (q (w 0x6c40d98093112a 0xb4157885d0726 0x3484031889704f6 0x12f45168a3a812f) (w 0x3de43e0422b80c6 0x1ce4301424180e2 0x1b8444983110ad6 0x179401983c915d2)) (q (w 0x41419782410456 0x225444c8b59103e 0x2174269802d112e 0x20a4448422b805a) (w 0x24bc36a8835103e 0x6cc42e822b062e 0xabc04b802d0362 0x225a115c0631a42))) (q (q (w 0xb5444b4241889a 0xabe16d88968487 0x225a16ac63b112d 0x188444b42d98c7e) (w 0xbee30f889685b7 0x225a18bc547112d 0x187444b43958c32 0xf2630b8896872f)) (q (w 0xb9a1c6c0630719 0x18c29e42e78c02 0x10a60318538879b 0x225a215c637112d) (w 0x18c32f442d8c7a 0x10ce03186608863 0x225a21ac0630cb9 0x186c44b443988a6)))) (q (q (q (w 0x111603185f08877 0x1a3a224c0630bdd 0x18c29d444d80c6 0x114e031869088a3) (w 0x225a16fc2df112d 0xb8444b445d8c72 0x118e03185f285c3 0x2792235c9a5112d)) (q (w 0x18c4ed447d80c6 0x121e52488968907 0x2a0a248c6010a91 0x18c566449980c6) (w 0x127e0318a9c8937 0x225a251caf7112d 0x239c44b44b396ea 0x130603188fa897f))) (q (q (w 0x225a261c0631201 0x18c352412f825e 0x134603187f28997 0x24ba26cc0630fe1) (w 0x18c3fa44df80c6 0x140e28c889689c7 0x225a289c0631669 0x300c44b45199826)) (q (w 0x14ae5fc88968a37 0x225a29cc0631769 0x18c645453b9222 0x151e5ec88968a7b) (w 0x225a2a4c063140d 0x1b7444b455999b6 0x157e03189048abb 0x225a2b0ccb5112d))))))) (q (q (q (q (q (q (w 0x18c3e945639a22 0x15de0318cca8ae3 0x34d22bfc6011a65 0x1b7c44b458b8c02) (w 0x165649688968b1b 0x225a2d2c7fd112d 0x18c3f745ab9c42 0x16ce0318b968b63)) (q (w 0x39b22dbcc0d112d 0x180469b45bd8c02 0x17960318a4e8ba3 0x225a2f6c96f112d) (w 0x334c44b45ef9816 0x1d603a88968be3 0x2b122f9cbff112d 0x3a3444b45f580c6))) (q (q (w 0x17ee5ce88968bf3 0x225a301c60117d1 0x3c4444b46139e6a 0x18660318efa8c2f) (w 0x33ea30dc837112d 0x18c201461d80c6 0xd6603183588807 0x29230fc063132d)) (q (w 0x18c37a40a580c6 0x188e0318c5a8c43 0x2daa312c0631ef5 0x18c4e0462d80c6) (w 0x119e03184668c5f 0x152318c60117c9 0x1c5c44b405580c6 0x173603185cc8c67)))) (q (q (q (w 0x339a099c0630265 0x18042e946378c02 0x18e654588968ba7 0x324231dc60114c9) (w 0x18c001463d8c02 0x5ae031816a8007 0x2aba0c3c601030d 0x18c0b7463f80c6)) (q (w 0x59e300816682df 0x225a320c6b1112d 0x18041f84387870e 0x396072889687e3) (w 0x29a01ec03d112d 0x103444b40a780c6 0x172e03185ca881b 0x1c2322c0631509))) (q (q (w 0x18c39340718c02 0x6603180188c97 0x2c92327c06311b9 0x1804662465580c6) (w 0x19663008e148caf 0x225a32dc0630f41 0x18c543465d8fda 0x19860318abe8cbf)) (q (w 0x225a101c0630405 0x18c293444b8896 0x56e031815a8a4f 0x115a19ec0630679) (w 0x18c3fb445780c6 0x11603180448cff 0x225a168c2d1112d 0x18c103445b88b6))))) (q (q (q (q (w 0x1a0e6048896840f 0x225a346c6011885 0x9b444b468f8d56 0x1a4603189b084db) (w 0xb4a23bc06308ed 0x30ec44b42d38c02 0x1a960318b488d27 0x2f120bdc06302f5)) (q (w 0x20c44b46ab80c6 0x35606a88968107 0x192356cc57112d 0x18c51d40658c02) (w 0x35e03180d68d5f 0x225a010c021112d 0x2e6c44b4145828a 0x28605088968d63))) (q (q (w 0x225a35ac701112d 0xb8c44b40d181a2 0xe26031838885c7 0x225a111c0630445) (w 0x1ec44b41cf839e 0x85610a889680f7 0x1f92127c063049d 0x18c13746b780c6)) (q (w 0xbde03182f684df 0x225a35ccc37112d 0x6ec44b46bd94c2 0xc5603183148377) (w 0x225a0fbc60103ed 0x18c17c42ab8556 0xb96172889685f3 0x9aa15bc063056d)))) (q (q (q (w 0x1804116426b8c02 0x18c0f7422d80c6 0x7be1f4889680c7 0x225a1f4c3fd112d) (w 0x180406d43fd880a 0x101662c889681b7 0x225a360cf2d112d 0x20444b41af835e)) (q (w 0x25e30080968103 0xe2a115c6010455 0x1b1c1b583530472 0x1d6419383230612) (w 0x201443b46018dae 0x132409189528d93 0xa7c3a341238af2 0x1b664c981aa8da7))) (q (q (w 0x1ae222806b0891 0x3bc236dc1c117b9 0x12a424c46dd8836 0x1b8e58881d28dbf) (w 0x1b96625898709a1 0x1032373c2bd1405 0xc5c18e46ed87c6 0x1bd60a887848de3)) (q (w 0x187a37cc6270869 0x3b04186408f811e 0x37404f4701861e 0x12041808fb501fa) (w 0x1d544f6844881bb 0x17e2180c529050e 0x156420480e501c2 0x120631386e68813)))))) (q (q (q (q (q (w 0x17cc2158b9912b5 0x36fc0e245598b82 0x1c0e35389b68dcf 0x2232382c32b1bb9) (w 0x1b92386c0391496 0x257c19e46e583a6 0x8f410f470f8e0a 0x1c7e09389228e2f)) (q (w 0x23a391c6dd0b61 0x16d4224408f8512 0x1c9e45388c48e4b 0xe6386803910d9) (w 0x192a386cc9d0915 0x1f0c501464b8ad6 0x11fc09d80f70ca2 0x163209dc19b032a))) (q (q (w 0x4241d64195862e 0x4d40f981368337 0x9741c6413587e6 0xca409a86eb0eae) (w 0x69443f80910126 0x5fc4648105129a 0xdca09ac429079a 0x9760e181f39c76)) (q (w 0x160465b8e0b0bed 0x2a5c0e243ad8bb2 0xe3413d86f288ff 0x15a437c45818656) (w 0x17de11d8c6c8bb3 0x17ec6a488250389 0xc5c2f086f1045e 0x1be62e28f228de3)))) (q (q (q (w 0x3302394c03d1f75 0x11b40d4473b86da 0x11b63ac8913071a 0x38e024847b01c5) (w 0x352407183a30179 0x33fc2ef85e3063a 0x2f62a5849103a6 0x17f2071c1011c4d)) (q (w 0x148c350447b978e 0x84299447988f2 0x6944658ddc8a47 0x207c53c888e8d43) (w 0x1cfe14786548e7b 0xc6418f82a506c5 0xa962ef81e9045e 0x321c36383790c5d))) (q (q (w 0xcd419881030d7e 0x8cc1148fac8c5f 0x111c0ec84f88e8f 0x10a430387308e97) (w 0x181e19781050f82 0x173a275c4eb1499 0x28d434c85d31792 0x1aa427585a70b32)) (q (w 0xf8c67f8e2f040a 0x8ac0e244eb83a6 0x123c05d81b70552 0x21e04380891a42) (w 0x2c57c81eb0921 0x111c51040bb9ace 0x162c04341eb874a 0xec401d83dd1792))))) (q (q (q (q (w 0x34844a18d030182 0x2ec4248b1103d6 0x13ac1be80891446 0x74c1028e2f19fe) (w 0x33fc2758a230016 0x181a0f5c20503a6 0x1945758501097a 0x37c092811d09f2)) (q (w 0x1cc687800b089e 0xd9a032c20503a6 0x13546688a230b4e 0x74c03283b90016) (w 0xcb2032c1eb040a 0x1ce42d986e116ae 0x1054228879f1332 0xdf427d8501010e))) (q (q (w 0xd8c10b82290b4e 0x2174090801f01fe 0x19409383a31092 0x74c58885dd03d6) (w 0x35b2154ce2f040a 0xcb62bf8087108e 0x1c114859b0d3e 0x2124090801f024e)) (q (w 0x2c440f580650746 0xaa40b98e2f040a 0x5cc196436783a6 0xf443368040865b) (w 0x21fc043842707a6 0xd9c169832d01b6 0x177458882a902e6 0x1c71782050bae)))) (q (q (q (w 0x2124090801f024e 0x74c0f580650746 0x33fa00fccff0772 0x7e0e9801f0ae6) (w 0x2da032c4ef0d3d 0x34c2454087837e 0x3a3c02b81a2816f 0x1ce456f8c2d0626)) (q (w 0x161422540db9226 0x68e18b89e882e7 0x243a09fc089027d 0x243433641eb8d4e) (w 0x6fc353822f08d6 0x112c2ec82da8553 0xc4415e81c7062e 0xb4e36888e1061e))) (q (q (w 0x157216dc7f90a75 0x7e40f682db0cc6 0x2e4c1d981cf097e 0x73e18b8021000a) (w 0x3c3a16dc5dd05c5 0x13043a78529049a 0x225446986b685c7 0x36221b3c383065b)) (q (w 0x8cc50941fb83f6 0xf4e2b584328773 0x6be0d782d90c71 0x22fa1eecd39010d) (w 0x217423183270782 0x195477f866d0ad2 0x138c4f68a3d0b62 0x3254039887f0783)))))))) (q (q (q (q (q (q (q (w 0xa4c794829509ea 0x1a9c043827b119a 0x223c25680010a46 0x30b2213c4a90042) (w 0x1a9c42e81c5027e 0xaa615481c4827f 0x1cc2658913027d 0x429584270552)) (q (w 0x109e2548021111e 0x1e1a235c9a90749 0x1174501448f8d4e 0x2da424882e1074a) (w 0x7a40f3800b13c6 0xa5424783e309e2 0x252437c8d790422 0x84635385c5037e))) (q (q (w 0xa5648980730995 0x103c1128d4b0f79 0x2c21c82fb013e 0xc5c15980490136) (w 0xf7c42e42fb8d4e 0x127c4d98115051e 0x226444a84af0ad6 0x223c4498d2f100e)) (q (w 0xbea247ca3d0a62 0x14c4247831702fa 0x33fc031417d8002 0x14c4247c88f1132) (w 0x7120bec17d147a 0x91467f82110d82 0x1e74686833c897b 0x12f41ce86d512ba)))) (q (q (q (w 0x43442e802d029e 0x223c07f81150226 0x20d443780010a62 0x3bcc19e44bf9a5e) (w 0x69446487930c4a 0x34bc0be841d097e 0x14c44478899100e 0x12f40a7839c883b)) (q (w 0x3fc08a885d005a 0x10741e6849f12ba 0x21bc6978899095e 0x4298888f02fa) (w 0xaf439d887e82fb 0x3fc42e831b005a 0x244c36b8a9f15be 0x21bc41a8d2f0996))) (q (q (w 0x5f40398531111e 0x14c460e888e82fb 0x12c41e6441d82fa 0xa5614a841c897b) (w 0x107629884bd111d 0x28f43168ef30c49 0x5f414a888f083a 0x307c44742958a62)) (q (w 0x207a20ec53102fa 0xa560be841d052a 0x32520c1c1b30305 0x186a20ecadf02a2) (w 0x7e225fcae909ea 0x73e0e7802b0766 0x30ba1d9c0df01e1 0x1b5c1c58ddd0402))))) (q (q (q (q (w 0x37ac00044eb8eb2 0x14ee0e8819a89df 0x1282136c26d0d51 0x7642974573823a) (w 0x130c240849a83b3 0x56e33c815a8903 0x1af2010c0210cb9 0x177c47f452f8a62)) (q (w 0x16662988a228aff 0x21a2e2c4d30dc9 0x178415940878bbe 0x174e298874a8567) (w 0x1e1a08cc5df0231 0x141432645d98bb6 0xe2a282cb1d08a2 0x26640d38345868a))) (q (q (w 0x163c26586d50eb2 0x178616483128bb7 0x9666f811b0049 0x1022303c24109f1) (w 0x74c260461b8142 0x137c30582508c4b 0xcbc08486af0936 0xef41f980d284a3)) (q (w 0xcac61584308c17 0x17d418485128c5b 0x3ca403b82ba8cbb 0x193429b40778462) (w 0x122c5c784288577 0x1d3c3ab877d12ba 0x123400883f48cc7 0x1b543c08137018e)))) (q (q (q (w 0x41456887370dd6 0x31c00786ee8023 0x3e9a007c057026e 0x1a9c63e41378462) (w 0x32c5e4818c87eb 0x2f241358d5e8197 0x14c4291818d092a 0x285c1ad426b8afa)) (q (w 0x226442e82c7127e 0x5fc3a081a70112 0x1c1c1c6435b9192 0x337a1adc35b0e9e) (w 0x54432244018802 0x1f9c0528437192a 0x19a403844378982 0x12a41e184370c4e))) (q (q (w 0x226c04587910ef2 0x28d423f43c38bc6 0x8bc50985c10922 0x14c429183c30bb2) (w 0xf0e2428bf3040a 0x21fc13d826b06b5 0x207c10b8a9b04ea 0x337c42e86610cbe)) (q (w 0x27fc10285230d4e 0x35c044815b106a 0x2fcc298863f01fe 0x9ae1e1886f090a) (w 0x191402d843f154d 0x1e2c44d808b154a 0x9ac248435b89be 0x1884009835b03f6)))))) (q (q (q (q (q (w 0x81429180d70c7e 0x27fc437848517e6 0x337a135c5310786 0x273c2d7806f14e6) (w 0x7a435382251b02 0x29cc1eb811880df 0xb44a28cdf093a 0x14c4291849103d2)) (q (w 0x14c4291849100de 0x9bc437406f84d6 0x7a447b84008787 0x352c0a641e980de) (w 0x536037826b0a62 0xfd42d6827b0e49 0xf5e353856b0462 0x226c0458f830785))) (q (q (w 0xf5c44c86db1bce 0x79c0e2868b0016 0x1eec44a853103b6 0x21fc102826b0982) (w 0x7a4449806f005a 0x5d44ff406f829a 0x334423e85130112 0xc7c18c80ff024e)) (q (w 0x1be102853100de 0x5360e182210c61 0xb1c07f8bed0d21 0x189c0a6886f0c7e) (w 0x254c4d184c90282 0x814037885d17e6 0x1214298852304d6 0x5d646f85128283)))) (q (q (q (w 0x207c330810510de 0x12145f982050282 0x5d20edc06f10ba 0x371c0e24175820a) (w 0x207c4a989a3041a 0x814037885d02ea 0x180443f41db83b6 0x207c02c86bf1536)) (q (w 0x197c00988350216 0x24e40ad863f0cc2 0x1b5443789ff19fa 0x79e265873909be) (w 0xbbc25c84b51c79 0x1c1434a8a45127e 0x13043a7887f11a6 0x226442e84cb0e72))) (q (q (w 0x138402d809483d3 0x20d4284805b8a6a 0x69c31081e91536 0x1b543c9889504ae) (w 0x207c0ed84df0f16 0x148c26081e702ea 0x2fcc13581c70a62 0x42c0888205090a)) (q (w 0x259c289806f10ba 0x1bc42e81c703ce 0x148c102848517e6 0x56402d41758a62) (w 0x16e41a8b910a12 0x268c0a0820d081d 0x16c54d88d312a6 0x4440858105103e))))) (q (q (q (q (w 0x5d415e8313061a 0x95c2428bf3038e 0x1b542608793112a 0x132c39c84df0f16) (w 0x1bc42e820504d6 0x19c10980fa8283 0x195c0a681c50dce 0x234c4a989a305fe)) (q (w 0x2a6c29885230d4e 0x21fc3a7852701f7 0x444085805b1536 0x1b543c5806f10ba) (w 0x2254260879309be 0x12145f9825704d6 0x2644b6414d840a 0x201c13d827706c2))) (q (q (w 0x1e5a0bac73f0caa 0x268c31386110a82 0x5340ba830911a6 0x42c02d8a9b10fe) (w 0x14c429186a70222 0x225412b848517e6 0x1e2c36a84c10f26 0x9ac26887cb09be)) (q (w 0x504037885d040a 0x11b407d836080b7 0x56441a8a9b10fe 0x1a9c02d851302a2) (w 0x814265848517e6 0x245202dc14100de 0x16c40f894d0112 0x81426f86d50d4e)))) (q (q (q (w 0x16e0a0806f10ba 0x24e432f80891429 0x50402d886f13fe 0x137c36a806f10ba) (w 0x81429885230d4e 0x6f202dc48517e6 0x81c29e836b0712 0x40442e86cb00aa)) (q (w 0x19843a780930122 0x27fc26080d70c7e 0x2fcc102853110de 0x440f8849090a) (w 0x18bc1bf406f80b6 0x156c08082370cfa 0x17c4f08e1300a2 0x71c0f681e30016))) (q (q (w 0xcc419a83731aaa 0x440f838b071a 0x212402a806f067e 0x32c44a405180b6) (w 0x17e02a827b050e 0x212402f871d00a1 0x5a2028c06f00b6 0xdcc6aa81ed03c6)) (q (w 0x1dc4718405f80de 0x1bc353807d04a6 0x1f602d8001036e 0x396c7c184970cd1) (w 0x7b40f1800b00fa 0xb403783731aaa 0x21240288d210112 0xf2a028c05f00b6))))))) (q (q (q (q (q (q (w 0x24424c85130c42 0x2e4428481590126 0x17e26f86d5106a 0x106c3218c971129) (w 0x1f61ff869d0776 0x141424c889b0a02 0x38c1e586bf0576 0x32e28986210202)) (q (w 0x1f6280807d0115 0x98430480a51135 0xfb444a81ff09ba 0x12ec32683ab082e) (w 0x1f424c84a9096e 0x1b343d8876b0a0a 0x32c0af8c890d7e 0x1e4c32980930122))) (q (q (w 0x137c3c586250fce 0x2c1a03ec4d10f52 0x10542fe85ff1ee6 0x1b3444a8bef0a0a) (w 0x9ec143815102c6 0x640d381030202 0x1b5402f807d08fa 0x189426f84cb0f26)) (q (w 0x148c35380511126 0x12145f982050a62 0x1540378001103e 0x39f2028c05b1092) (w 0x11c5ac8339078e 0x14c402a80511132 0x440f8849040a 0x2d5c24d404780b6)))) (q (q (q (w 0xca4618887e80a3 0x144c690815100a2 0x2174082805f08fa 0x440f806f008e) (w 0x12145f9805b1092 0x64c26b4047840a 0x15608086ca80a3 0x2efa02dc0190995)) (q (w 0x1da202fc5dd062e 0x2eec376406f8d86 0x22e0238ae880fb 0x2960238a6b0749) (w 0x252065c047094d 0x47407840e383aa 0x40e173836481f7 0x16a0a0c953103d))) (q (q (w 0x2ebc322405b850e 0x12f20a6c0470a26 0x223a0acc41512ba 0x11c6d5415f808e) (w 0x5a6023853282c7 0x108a0bac9b91d25 0x1ed4334419382ee 0x7566e38668836f)) (q (w 0x12620edc0570405 0xce410141e3878e 0x1d3c26f86d50dd6 0x226402b887f0982) (w 0x1b540838a7908fa 0x79e0af802d09be 0x299c16783750f25 0x261c30285e483d3))))) (q (q (q (q (w 0x62441a41ed91c2 0x377439e8f9d03d2 0x7b43a986fd03d3 0xf7c44c833919fe) (w 0x19bc44d804702c6 0x58c0af81e7020e 0x94442e41e782d2 0x7a443f41ff9132)) (q (w 0x124c0f687530dfa 0x226c44c8cff0066 0x223c41081ff0cde 0x5a4023816303ce) (w 0x2cac0ac875683cf 0x56635385c10b02 0x148a0f4c2bd0021 0x10bc2f641ed83ce))) (q (q (w 0x1f7c4bd85e50c4e 0xce416f89850f06 0xd240c480ee83ff 0x117c4898a790352) (w 0x10c412a87c10fbe 0x61421786390c4e 0x226a077c1070672 0x12642618f0f0d12)) (q (w 0xf7c19c80ef03c6 0x2872077c163008e 0x23c414a86270a42 0x140c5958415178e) (w 0x7120c2c6a70b82 0x2f4c4248a470d5a 0x2e3402080890a42 0x225434b81a9183a)))) (q (q (q (w 0x134c07786a7020e 0x22640af8339030a 0x21fc0b181e703da 0x1a0416740ef805a) (w 0x61619c82b91702 0x126426186891e1d 0x21fc0c2c339030a 0xb40b180ef1136)) (q (w 0x21fa077c15f1132 0xb40f380ef03fe 0x38a077c15f1132 0x260a071c16102ba) (w 0xe9c56f80b9069e 0xc5c16985cb0dfa 0x62619781090d4e 0x1f6439c8619061d))) (q (q (w 0xc5c2bb41ff8fbe 0xc8400742038d4e 0xaf44c180b8801f 0x80c010858d074e) (w 0x2e61978109062e 0x2ce26f80b30901 0x42629388cb0839 0xa12102c0ef10b9)) (q (w 0xcbc0c482030192 0x22542b588928193 0x1a8c21986271b32 0x2cc064886f03fe) (w 0x2cc4b4867d065e 0x223c0b18899065e 0x3bc0f380471042 0x3240594189840a)))))) (q (q (q (q (q (w 0x7a2059c67d1132 0x2cc44d819513ba 0xcfc26983170042 0x107402088488193) (w 0x226c0ac88950d2e 0x2ce40648899030a 0x208444781e702c6 0x624077804703da)) (q (w 0x124c05940c9840a 0x223c0f381630066 0x62407780471042 0x2e444c40b3840a) (w 0x223c0f381630166 0x2ce1028189008e 0x66a05cc03310fd 0x9c437e81c70da2))) (q (q (w 0x1a9c117829f083a 0x25740078c2c82b3 0x1c2c39b86eb0daa 0x224c19786e10a76) (w 0x225447083d2801f 0x212420e81590dfa 0x226c43f8893001e 0x2cc44c832f0172)) (q (w 0x134c44781630192 0x3bc02381ed1042 0x3e1028189067e 0x1b444c3862d0915) (w 0x2e637e80b391c2 0x2da007c00f103d 0xef400b805707e6 0x144c23e84990f02)))) (q (q (q (w 0x74c11684df0cfe 0x1264305855e816f 0x144c23e8057002e 0x19fc26f87810916) (w 0x3c077c0730193 0x5660b1815f020e 0x7cc7098ea51cb5 0x13a45d6418580a2)) (q (w 0x64c0c2418997a6 0x371415a405180a2 0x22469083a507a2 0x82410589e10c86) (w 0xdcc14381c71af6 0x224c0e280bd1092 0x14436d889509aa 0x6246ec8a5903e6))) (q (q (w 0x3c43f80c90b9e 0x58c0af8107016e 0x322028c159008e 0x14405ec89b0cde) (w 0x1460af810702c6 0x1bac36a874f03b5 0x1304289847d0302 0x74c441886109be)) (q (w 0x61608380c88303 0x656007804712a9 0x66e2c3860d1555 0x1d3c3ab895d0269) (w 0x22428588491632 0x2a6444a81c50336 0x21742e783291bb2 0x41c0b1804710fe))))) (q (q (q (q (w 0x6140ca800f0312 0x1714028818102b2 0x2f40b1815f020e 0x1460b1815f020e) (w 0x58c06482d100e5 0x1440af8107001e 0x4d62158928817b 0x148a0acc00f008e)) (q (w 0x41c077418180a2 0x11bc68c84ce830b 0x11c16a852b0bde 0x3220cac1c5001e) (w 0x16140d1419b82c6 0x2b520d1c0470d4e 0x27740088835057a 0x134c42e887f0652))) (q (q (w 0x6140ac889b067e 0x58c0af80bd0302 0x11aa008c051001e 0xf8c27882150d26) (w 0x1a9c0d183170046 0x19bc0c4889a80a3 0x18444cd8a1a817b 0x159c2b285410b06)) (q (w 0x1ce41638313038e 0x21bc42e83a70f92 0x1cc33f84d90996 0x3c0b186a70066) (w 0x566023802d111e 0x223c33788210335 0x56444d8047005a 0x4401680471042)))) (q (q (q (w 0x66c447415982d2 0x4401680471042 0x8a425f8bac8303 0x60403981a3032a) (w 0x566007816902b2 0x1cc33780331135 0x223c00781630192 0x60601680471042)) (q (w 0x3ba0c2c0110a46 0x223c00781630066 0x3be01680471042 0x5c42486e101b5) (w 0x1df44a6841d091a 0x36e3cf87931226 0xf347bc840b1479 0x7ac42e80db14ce))) (q (q (w 0xb4023888f02c6 0x36e00780730022 0x2eb427a8f290721 0x1cc35380db032a) (w 0x6040648673001e 0x11c016888f1042 0x564077889b02c6 0x3e40f81850022)) (q (w 0x2244e78ebf0049 0x57a008c00f0352 0xa9400040259e9e 0x3fc66f40db801e) (w 0x1b5400780010022 0x3d84064401189be 0x57c012801101df 0x36e06d8cfe82b3))))))))) (q (q (q (q (q (q (q (q (w 0x217467f80b90839 0x36c7b0889910fe 0x57c012800f0002 0x1b2c38a402582b2) (w 0xc4c193801503ae 0x21bc163815d1cd6 0x1ce42a5825710ba 0x144c23e80570996)) (q (w 0x35340e240b990fe 0x144c0a880b9036e 0x11c4478f6115c6 0x9400880010952) (w 0x32444740b9801e 0x223c7b080b9008e 0x83a008c0470022 0x36e73580b9870a))) (q (q (w 0x2f2c57181d50389 0x19bc05e889b1372 0x9400881d300e6 0x2902008c00f0002) (w 0x11c42458835085e 0x232444d89870f26 0x26e44b883e30dfa 0x1bd43864025883a)) (q (w 0x160444d40bd893e 0x2ce05984650ea6 0x32520acc29b0759 0x21bc0b1caf909ea) (w 0x46c12241818922 0x3c01a800b0f6e 0x12400789250136 0x226425780c8830b)))) (q (q (q (w 0x5ec7a681a10313 0x19dc0c284df0daa 0x11c299815f0302 0x3c00080110922) (w 0x3c0c0800082f7 0x61602381818a66 0x28f40c2833f091d 0x5ee023801102f6)) (q (w 0x1a9c1178e691929 0x2c40e241858542 0x1240cac00f006a 0x68e08a89068337) (w 0x234c25781150165 0x57c43f889910ba 0x33340c2819b10de 0x1244023853302f6))) (q (q (w 0x2ce00780010022 0x57e15e88d30b0d 0x5ee02380110301 0x1404313869d00e1) (w 0x224c44c833d0606 0x14e43c987d9112a 0x44059817b111e 0x162432340b3808e)) (q (w 0x2f2c0e28f010cd2 0x35e43c6800f1e06 0x14cc00780010166 0x5ee0088491008e) (w 0x18f431b8d4b0389 0x606248800f006a 0xa3c09f8bdf0781 0x225425484ad0a02))))) (q (q (q (q (w 0x157c2d8887f100e 0x137c36a888f147a 0x2cc0bd818100e6 0x124402385330092) (w 0x4fe00780010022 0x2b7c61680e30345 0x28c437889310ba 0x1b544478257027e)) (q (w 0x1cc265873909be 0x124059817b0302 0x4424880470a66 0xf72051c00f0002) (w 0x60405182251a96 0x402480b30d4e 0x12440238533001e 0x712051c01102f6))) (q (q (w 0x2f7c5e58c1902ea 0x2be418e8d1b09ce 0x5ec051822f0c92 0x11c35385330166) (w 0x44248800f0002 0x2dcc05c84748023 0x13643a184c10e9e 0x26ec00840a39e16)) (q (w 0x2e665381c48167 0x3c071c18302f9 0x2a6c007413f8022 0x52c25486a482eb) (w 0x2ec1d18089003a 0x5dc51e800b05fa 0x32e41af815109ea 0x71470f8363053a)))) (q (q (q (w 0x4fc11789df1cce 0x1a9c059816902ea 0x3c0008011001e 0x5a454d813e803b) (w 0x4600780010022 0x3c000849102c5 0x4600e801102d2 0x34a00ec4af0265)) (q (w 0xc441ae83bd0036 0x5fc4ae848d1a5a 0x1d5c15b851102c2 0x1fc38786a10e9e) (w 0x21a200dc32b06de 0x1a72059c8630266 0x2ee00882d908b6 0x11ea069c2d91b31))) (q (q (w 0x277a09fc6a70542 0xa846b741638d4e 0x12421c800b0566 0x40088317035e) (w 0x5f40bdc169001e 0x44040800f02d2 0x27c07080aa8303 0x352c06e80270016)) (q (w 0x12415984f10afe 0x71403c8d790c66 0x11c35383170046 0x3c0be80010022) (w 0x140c09f402782d2 0x77c05f81ee81bb 0x3c0008011008e 0x5a4007817d004e)))))) (q (q (q (q (q (w 0x440c080510302 0x1e34042402782d2 0x13cc27282fb033a 0xc5c0d7817b0092) (w 0x70c0b480010022 0x204013800f01ee 0xf3c32840818022 0x352c2d684f509ce)) (q (w 0x8c11280790c66 0x4402386a7062e 0x5a40e2800f0002 0x2040288081004e) (w 0xed2011c1690022 0x44023831702b2 0x9e007800103be 0x8c0ef81730046))) (q (q (w 0x8e00780010022 0x90c16c8d171405 0x16ba028c1690022 0x71411285c9119e) (w 0x3c00086a700a2 0xa64014405182d2 0x2262014c00f0002 0x3d3c05e407980c6)) (q (w 0x1484040c87f147a 0x46c7628029052a 0x91455b80b101fe 0x5a4007800100a2) (w 0x652028c047111e 0x21666682a10286 0x50c13d89691dfd 0x3de0078001006a)))) (q (q (q (w 0x12e00582e10095 0x7142bf802f0132 0x5f443f803901ee 0x1440b4800f0002) (w 0x62444740398022 0x1b0407f8969008e 0x1e207bc01100a2 0x7146668a3d12d2)) (q (w 0x223c007800101ee 0x1e60288023008e 0x25941f380770285 0x43538035124a) (w 0x2e9203bc169001e 0x10e4170811b02da 0xa4c01780370016 0x6b40428077038a))) (q (q (w 0x3c000803900f2 0xde008802302d2 0xa409b8ce50101 0x3fc08d800b1d8a) (w 0x6fc1228ab70162 0x43538051006e 0x11c4478169001e 0x414d86f28053)) (q (w 0x1ab45e981c5001e 0x5a400882950a42 0x3194079819c806f 0x3d8404084f51d8a) (w 0xa4023888f001e 0x1a7a01cc169052a 0x1c27885f10b3a 0x223c7b080390102))))) (q (q (q (q (w 0x14845e98029008e 0x5a401b8011052a 0x442e080dc806f 0xe60b4800f0002) (w 0x2c21c82af1405 0x440e182d90232 0x1460b4800f0002 0x3c00088cd010d)) (q (w 0x7d4028407782d2 0x3b2028c077038a 0x1e64364807993da 0xfc254842912ea) (w 0x164c13c827b0056 0x101417e85b50b3e 0x1404272899b1406 0x71405d82d90d4e))) (q (q (w 0x4028809900ee 0xdc01c887f001e 0x5a401180110052 0x71400886ac8057) (w 0x8c014802b00ee 0xac29086ac8057 0x1dc0b48011038a 0x2262015c0230052)) (q (w 0x3d84633403f867a 0x1e7c4898047111e 0x167c07284fc80a3 0x1de00884390b42) (w 0x17ac22f85711131 0x12a405e80e9082e 0x13f406c80df0156 0x14040088439001e)))) (q (q (q (w 0x1bf44c388e1007e 0x27a040c0890352 0x3b4040859d02be 0x3d840d486ff13da) (w 0x14421c8047111e 0x2242da801110fe 0xe941dd807704ea 0x1a7434f842d0b8e)) (q (w 0x1a9c028803f0a02 0x225433e8047111e 0xa640a1800b0072 0x3c0008037017e) (w 0xa401581690022 0x6b40cc40398046 0x50c005816d01e6 0x401b80bf0532))) (q (q (w 0xe40158521001e 0x12bc00d402b82d2 0x11c447886f1132 0x3d8442e887f1136) (w 0xac0148047111e 0x2f2c2e385f28037 0x3c014c413099a 0x228c3db402b8022)) (q (w 0x12a444a80890a56 0x4406483f708fa 0x21bc403800f0002 0x226c0398047111e) (w 0x6c43f81690056 0x199c2b68590806f 0xb542668bcb0462 0x440e0852b006a))))))) (q (q (q (q (q (q (w 0xd600781690002 0x2494008802f0095 0xa6433a402f801e 0x401a802f038a) (w 0xe54024402f801e 0xb84108800b09de 0x44122831b038a 0x3c000892502d2)) (q (w 0xe407f80368073 0x6c0118035005e 0xae0158168805f 0x1cc00784270191) (w 0xbc7b080230036 0x6e0088047111e 0x34ec00588fd0d05 0x4402382df05e6))) (q (q (w 0x8e0b4800f0002 0x9c32480210389 0x3c0008011062e 0x9e38887008043) (w 0x632017c0210035 0x4402386f107d2 0xbc0b4800f0002 0x13cc501402f8036)) (q (w 0x4419d8dc706c6 0x3c000822f02d2 0x21744698108806b 0x223c007800110fe) (w 0xde00d8023008e 0x8c0088427001d 0xe601b802f0036 0x2f2c36782370551)))) (q (q (q (w 0x10a401283a91d76 0x261c3c98039091a 0x1bf446483270646 0x107401a81091136) (w 0x3c00080110056 0xbc449887f006e 0x223c0b4885d022a 0x6e023801b0046)) (q (w 0x5a400780e30001 0x60c00040238036 0x8a012c01b001e 0x8600d81750042) (w 0x60c36986f10529 0x400881750042 0x8600d8169001e 0x8e01181750035))) (q (q (w 0x275467285550295 0x12409b8397170a 0x82c63a809b0262 0x19c3818e6903ba) (w 0x7141788a9b052e 0x443538035045e 0xcc010802d02d2 0x400d8163008e)) (q (w 0x60118025001e 0x2242007cb230a89 0x43fc40119302 0x860008db48037) (w 0x24ea011c0010a9d 0x2ba2012c28f083e 0x4771402b8002 0xd60108848805f))))) (q (q (q (q (w 0x2ef201bc925103d 0x1d9428980cf0c56 0x1b1c367857b0d7e 0x24c048836b0f92) (w 0xccc19b84170836 0xbdc02d839b133e 0x1aa201cc6770d6e 0xa34013403f8002)) (q (w 0x3ad2013c36b06d2 0x321c64687771d5e 0x1aec19987810a1a 0x18c7878cab16e6) (w 0x1d4a023c4af06de 0x9c382404b85a6 0x641bc8f1a804f 0x197432d40519dfe))) (q (q (w 0x13043a7815706da 0x1de2fc888e80cf 0xd14040c57b190d 0x3c2c44d4085834e) (w 0x12440fd4087912a 0x12446da81868133 0x212204dc0010056 0x1c7c0b8409f84e6)) (q (w 0xfbc64f40ab8002 0x4c327821d021a 0x32408380368163 0x5c4055888f095e) (w 0x1b742df40378002 0xda425a84b90e46 0x234c52287050d2a 0x212401b889310ba)))) (q (q (q (w 0x226433e88950072 0x14e43dd874f0136 0xde015886f0cee 0x29141958053004d) (w 0x1d3c4598863058e 0x9e26886d10982 0x113419b8511033d 0x11d45b98c8508a6)) (q (w 0x226444d807106de 0x13043f3874f0bc6 0xe601b886f0c76 0x12d425c82dd0869) (w 0x2b643dd87d90fce 0x21d42b586290982 0x18ec43d887710fa 0x2ac2f4848e8137))) (q (q (w 0x3c2c3f38849089a 0xdbc44a84c116e6 0x26c44d88990c52 0xdc31d80390056) (w 0x2b6425c82dc8157 0x1eec3f3850d049a 0x130435d8f0f004e 0x2264055862906de)) (q (w 0x18ec015809b1136 0xe82013c039006e 0x252c2318037848e 0x15ac1998337070a) (w 0x9e013887e8073 0x24fa04dc27b013d 0xd040888bab039a 0x1c141ec823f06d2)))))) (q (q (q (q (q (w 0x13043a78a450656 0xfaa04fc4d10da2 0x2b8439581bb0182 0x12d425c8d53111e) (w 0x8c4558133095e 0x5c4002800d0af6 0x22bc454809f031e 0xac437800102ca)) (q (w 0x122c447409f804e 0x13e430381a1085e 0x10a41998501010a 0x2124006814503c6) (w 0x1d3c0a8802f02e2 0x1e0436a84c10f26 0x4265899909be 0x2ee2c0885c8157))) (q (q (w 0xac260874f0156 0x1ac400540ab804e 0x2264055889a817b 0x20d2055c09f10de) (w 0x2fe000824101d6 0x33e00083d5063d 0x212406780b30499 0x11a42618333010a)) (q (w 0x10bc24483bd0ebe 0x68408a811309f2 0x115c28083f301fe 0x223c2578063067a) (w 0x1d3c0ab84d3017e 0x1e0436a84c10f26 0x2264265899909be 0x9c04f815110de)))) (q (q (q (w 0x2ce00080ab0056 0x2c0d680690275 0x17e4243811d0006 0x2f0c0a288150482) (w 0x4cc01284a90e4e 0x210c00088bf1172 0x226426080ab0166 0xac04f886f02ae)) (q (w 0x5c2012c151004e 0x37c2034c001024e 0x3ac70686990792 0x21047c385d70a42) (w 0x17e204fc0010bc6 0x68433140ab80d2 0x40a8838b0a92 0x298c3a285628167))) (q (q (w 0x223c059827b0002 0x5440b881450156 0xbc42483510692 0x544017809f0002) (w 0x207a04fc96902ae 0x2fe19c80cf023e 0x3666ee88e30865 0x6f4424828b0165)) (q (w 0x3641998337017e 0x2254449856b0d96 0x2ac0a2800d111e 0x5740b0815102e2) (w 0xd441a488990002 0x94013802b013e 0x1da006c86f13fe 0x28a403bc0ff022a))))) (q (q (q (q (w 0x2ae124882f013f 0x2314036832b013d 0x1d64382885c80db 0x226425780e90f06) (w 0x3ac303842f111e 0x34055806d0a42 0x21bc0ab834f0692 0x9c0a8802513fe)) (q (w 0xe41c5400d8002 0xe444940258e9e 0x1d3c44a85291256 0xd4036c4c10f76) (w 0x27e44c80230056 0x3fc03680cf1091 0x297404f406d8a26 0x1a841a1898e813f))) (q (q (w 0x41208b328157 0x1441cc85168167 0xccc19b8421191a 0x18c19e81e307e6) (w 0x1dd43c78171028a 0x223c0868f190d9a 0x3ac400980910166 0x1b5407f8899034e)) (q (w 0x137c26585130f26 0x21242f184d30982 0x2262028c0011dc6 0xac44d805100da) (w 0x14604f800d004e 0x14bc43b84a90d65 0x8d408a888f0176 0xac43d887510b2)))) (q (q (q (w 0x292036c0ff004e 0x4bc120840d07c6 0x2104447882b0a42 0x21a40338115020a) (w 0x1b405d80b381fe 0x3428984c10e9e 0x2ee013809f00a2 0xf8c2ce84790149)) (q (w 0xecc4cd8a2109ee 0x10242fc852f14d6 0x2192067c0010482 0x223c56f804f003a) (w 0x1b405980bb019e 0x13043a78027013e 0x144c26f86d501fe 0x76006802b00a2))) (q (q (w 0x14bc535807d11d1 0x210c447882d0482 0x21ac0338115020a 0x144c07f801d10fa) (w 0x27c006802700a2 0x266c6c4401d8002 0xd1c1c5404f8e8a 0x9ec02740519566)) (q (w 0x69c464874f00a2 0x712028c02f1092 0x13c15682a701a6 0xbc42480511a42) (w 0x3404f801d10de 0x2c04052404f804e 0xc03481bb0182 0x8442488990082)))))))) (q (q (q (q (q (q (w 0x2e0a028c0010482 0x1b6000889506e2 0x1bfc46489ed0049 0x14a44a78352804b) (w 0x6f4166836b0432 0x6940868f190e5a 0x2ca41998337004a 0x21241438003028a)) (q (w 0x226444a88930042 0xc14028888f00da 0xac027800110de 0x27c013801d001a) (w 0x23a2012c01d12d2 0x14bc535881f1602 0x21bc05580ff020a 0x4120885d0656))) (q (q (w 0x234c7b080aa809f 0x13c447885d10de 0x9400e800d1132 0x196a027c027013e) (w 0x10a404e879f0eb2 0xf8c20685010a3e 0x20b429784a911d2 0x3fc08a8105111e)) (q (w 0x2314435832b0156 0x74012804f10fa 0x36013800d013e 0x3c3a00ec6d50739) (w 0x2e0a012c8690cba 0x4006867d028e 0x1de4254814c809f 0x49c76240518a0e)))) (q (q (q (w 0x5441c385f9090e 0x11c05f884880db 0x19cc1b78f0f02e2 0x226444784d30002) (w 0x13c013802b00da 0x6e2023c00d10de 0x804036c333019a 0x3c3c28985f50c46)) (q (w 0x19cc182889916e6 0x9c437804706de 0x16940054047801a 0x1ac475185f880fb) (w 0x19c32e824902a2 0x19cc1b78f0f10ba 0x3aec1de8488813b 0x68427c898d085e))) (q (q (w 0xcf403184570a02 0x58444c807f133a 0x1b543c9874f02a2 0x223c26084df0f02) (w 0xdbc7878493013a 0x13c023886f0ce6 0x13e0008027001a 0x17d4311806d0a25)) (q (w 0x80402780250cba 0x19cc1b78b731e1e 0x9c006804710de 0x13dc2b681d8801b) (w 0x90400480750d62 0x3443f40098002 0x96146838c801b 0x92013c4110ea1))))) (q (q (q (q (w 0x141c0954025864e 0x21bc0b2889b06de 0x3cdc20140478132 0x10ac394888f10de) (w 0x2d3c287404f9136 0x14dc3c580ff0952 0x1bec3ca835911b2 0x36d435a84111092)) (q (w 0x4283836f02ca 0x21bc0278045111e 0x340158073008e 0x16241fe40479122) (w 0x175c6c685ff0b86 0x18e09280f0809f 0x4041c4836b1e35 0x212440f85290a7a))) (q (q (w 0x35c3a780210246 0x21bc44a86250c7e 0x11c006800100e6 0x18fc05880d680db) (w 0x137c3c5886f02ca 0x34036888f00e6 0x9c5ed406d9122 0xa1c7dd889b06de)) (q (w 0xf40108849112a 0x1d65e5881e804f 0x100c2808fbb1135 0x21bc013888f008a) (w 0x9e0368047001a 0x1162bf8a470389 0xd6a013c0271121 0x35c0b280130c42)))) (q (q (q (w 0x7ec43788910c7e 0x2812023c0730922 0x42c1b4836b00b2 0x217401287ab0cbe) (w 0x35c0b28013112a 0x1b5c260874f0c7e 0x3402380730996 0x9c015886f1122)) (q (w 0x1ca4028889a808f 0x18fa03fc16500db 0x1cc03f888f1ec2 0x34023889110de) (w 0x2f243e64027804e 0x11e248878d0ba6 0x284c6a7824b0de5 0x42488ee300ff))) (q (q (w 0x42238b088133 0x27e2628bce813b 0x27c04e878d0749 0x544023409d8922) (w 0x1cc26f86d5034e 0xb0c0404047801a 0x2dcc12d8a370c46 0x1fc040c89b06de)) (q (w 0xbc42480470126 0x34039886f0922 0x1c4c58385fe808f 0x3e410b8bc70bae) (w 0xb0c1b481ad06aa 0x34bc042881f05d6 0x3fc089810704f6 0x21bc23e85db034e)))))) (q (q (q (q (q (w 0x1b5c4cc84df0daa 0x1cc11188070996 0x124403f4085801a 0x212404280930102) (w 0x1cc023888f005e 0x1d3c248800d004e 0x2a023c86f0a72 0x10f4248871f0092)) (q (w 0x6f402a85128093 0xcd41b4836b062a 0xe6c40f80930122 0x21242bc805b0d6e) (w 0x9c00680730092 0x225443785390e9e 0x12ac3074049808e 0x3ac06487d1085e))) (q (q (w 0x54469781a10af6 0x19f426887cb10de 0xb2c50240558002 0x2a3c174856f0d22) (w 0x1a742da8627025a 0xdac0a785210d3e 0x24c04883f906d2 0x16c143839b010e)) (q (w 0x12444780211092 0x14e43dd8047112a 0x34039889310de 0x112023c02b004e) (w 0x146c4b940458bbe 0x12600082410856 0x17e409380090015 0x13a004c04900c6)))) (q (q (q (w 0x23243a7838b04f6 0x5e428f86ec809f 0x69407f8cd5014a 0x11dc4038bc7009e) (w 0x226c1b7800902a2 0x21bc01780491092 0x26000824105ca 0x904215851b126d)) (q (w 0x49c05e40498002 0x13e0a88d2f0bf2 0x9ec42485df0c81 0x49c1c585290016) (w 0x69c464801d0e9e 0x226c1b78895009e 0x18c027401d90de 0x3fc7bc85b2809f))) (q (q (w 0x11466a80bd147a 0x22403182410e3e 0x3fc59940458002 0x21241ac86d5034a) (w 0xdbc00e804f008a 0x128c00480491136 0x34039824100c6 0x32004c00110de)) (q (w 0x2634786401d8ab2 0x13ac10d825b04b2 0xdbc5b9828104fa 0xbc424801d1136) (w 0x21bc18286530bc6 0x1ea426f86d50996 0x11c004888f09a2 0x1cc0158893004e))))) (w 0x9801a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,9150666050929243381894),(4,1085473075796303937),(6,16644571322),(7,513464784553852934),(8,16913219707),(12,1950094376000937998),(13,1974503),(15,118205755318287),(16,175),(17,241),(18,1441214007528054825),(19,119859653853249),(20,1139547609620488306),(21,231),(22,1581239),(25,139102583791803),(26,46),(27,4575283467173667176488),(28,911161350079068965054987083833),(30,121510666362994),(31,238),(32,9150666050924544794671),(33,9150666050927229861935),(35,864793395318382657),(36,9335174024062784168050),(37,97024819964834275916177430),(38,76170813119880326979903527),(40,968342647549419546),(41,4501550551666811920431),(42,344402146713204617017769957056911218171910),(45,549501281308631054),(47,8560329681782390980722),(48,31435871780638147534438414),(50,1139540462795317403),(51,549474892626976797),(52,1035946124077359225),(53,7464223873909382567510261274902572),(54,75263676019767801235071002),(55,179771359182854),(56,138555109056627),(57,16711630971),(58,136903761952792),(59,986372988440338455),(60,15680849481812128137264),(61,9335174019114646208626),(62,8080646800011594645618),(65,990912329042026610),(69,1892567),(70,1135033564565299302),(71,4501514517371563663377),(74,1697181528371671154694),(75,75262753529471965063405583),(76,1139543212312445043),(77,747675606757785643),(78,9187564042676088791155),(80,1017931725836279922),(81,37783433386487230757298231),(82,968390482211733654),(83,4501469454986473979918),(84,1445703312900284454),(87,1121499123834839191),(90,11437274089914821189654),(91,981847946591658006),(92,869293695404605585),(98,1139547609352470697),(99,10552798666439797186579),(101,118211594469526),(104,9187550529677042188402),(106,995413728706117746),(109,52178486683627208630595030628176347158),(115,1139547609352470709),(118,13577920657409239253040),(119,100063746130007),(122,119859250684024),(125,1035946122064060530),(129,56523997492568145945313395),(135,11437373171306787553299),(154,1139547609284935794),(156,6368978691052274390141319340474408),(158,1080983769819603056),(160,136904768675864),(164,6899883986427813683214),(167,105563585749051),(169,963856092365529116),(170,3210026233591258021926),(173,6107389981),(179,569519521498012310903213572211),(181,2398346971951317467174),(183,67103463572327997010272278),(188,102265051635847),(191,3383607),(197,119857237680263),(200,549501283926147120),(201,986391135013634187),(203,121510666264714),(209,11437499287489785290790),(228,11437526291494759424041),(229,6287829244992428595538186706436102),(231,127008022519922),(233,14630740083),(240,1121499123834757255),(247,1040449172807925874),(249,1121499123834781831),(251,950359589014364275),(252,127006881923186),(275,131954280636463),(277,58337349314986192985776143),(288,120410953375858),(295,12987624847057311547472),(302,1121499123834855559),(305,11142342363015744405542),(310,999901933895573618),(311,4612235519710508621883),(328,6899546184568715526158),(341,623996741539576004203577925746),(344,4169256924873861939225),(351,17833685210871661313736710),(360,12550856818),(364,139104664068210),(365,15503908978),(367,102816619585650),(369,614090802119094940611669098543),(371,819754100241612915),(374,616567892562534070508934848722),(380,20771662185251024001714574945008648241),(384,4169450606597081890863),(385,13872496542763753201751),(389,981902378725490711),(395,15504007282),(406,74962256118053581617635375),(427,1581110),(435,9150666024534252462127),(441,136901748514982),(446,9335052420824390131869),(448,57495520284459820070003692962251505690),(454,175926222979120),(461,549501281308737583),(475,1139540461721182346),(476,1139543212044017803),(482,1139531116678127770),(492,4501298320400261242902),(495,1499200),(504,923348986836131955),(507,563012080190840849),(508,226506979254320),(509,981868283596857368),(515,75263823593769874975285383),(516,8338914727845095194738),(517,106114214764689),(518,990912328974811250),(521,139104932790386),(524,1135026962529476624),(530,1035949974515802259),(532,23623073880),(534,139104664330354),(536,1693419988130136120),(537,1693419987324829752),(541,134704335839346),(545,106114214731921),(546,1657386792527724592),(548,1657386792527921200),(549,127558852329586),(552,23623073872),(554,8191345281055344517277),(556,128108541304966),(558,136905641074802),(563,6107619353),(569,4169256925423617753102),(570,1441220604597854264),(574,8187461646),(577,292764765326065678),(579,986406529451376754),(584,15436898419),(585,1116998272919207993),(588,8188035160),(601,1139534964968824946),(608,3383418),(613,3539066),(616,3440762),(621,6287707926264115781526423093952522),(623,3506298),(625,3473530),(629,8782585450207543132351165773479978),(630,224306345467980),(649,8187494422),(652,1121523315238314098),(658,31131869222130632009891854),(660,1441214007528095791),(661,136903694655602),(662,193521630511121),(663,986407080079573106),(671,12953485457),(675,8191345281052122964082),(679,1974494),(683,1139547609620906184),(686,1121530462801936498),(688,1121520564580032626),(697,8191327264458147045523),(698,1117012566838542363),(709,139104865329267),(711,28724166778),(714,1044962121505898610),(716,986406529451647123),(722,986407080079450226),(725,1099002568590942322),(731,139104932954226),(732,37783101318056363772248104),(734,76171366540235082543718515),(742,517946946456313882),(743,139104932790395),(744,1139547061005746291),(746,76171182144857989350785196),(752,11437499269896189689875),(763,2250764014361141116938),(764,986406526230118514),(765,1139534963089514610),(769,129755929460851),(777,139104932307058),(779,139104932913266),(781,8338914727844826472562),(782,549465545972727846),(783,4501469454986541129742),(792,842273197957398643),(794,8276139231400154668476577471692850),(805,299615645461855733345564278798),(812,1135041810433212531),(814,4501275802402191499290),(815,4501523500381562552346),(821,136904768684149),(829,14610379820359375077434),(838,981904029939548275),(839,9187464955233519591538),(840,549502933931802674),(850,48383880544270),(853,136349643391068),(859,549501281308704815),(860,986391135013396594),(863,213856219643910),(866,218254266155014),(867,213308745809960),(869,222652312666118),(870,224851335921670),(872,3449143),(874,3514655),(875,3547451),(876,2029367048981885141006),(879,14563623004),(880,126456051392551),(881,139101979238515),(884,3449113),(887,27202970889757340920266758),(889,16980517040),(891,194069641224206),(899,136351656190009),(900,139104060399773),(907,1342132616232787978),(919,1360149213027319825),(921,72544146395566073649102998),(922,1400676665629884454),(924,3547447),(926,157244525314074),(931,842273747109208210),(934,9335169514413695000733),(941,3252579),(958,3383639),(965,3514715),(968,8389353552),(973,138548934615101),(979,3383655),(980,3449191),(988,999920078253432971),(997,3449203),(1028,981884784526180375),(1040,117659959230487),(1053,8486322008206566809616),(1069,8855473083357954695207),(1071,216198623455789070),(1106,136353804386393),(1121,139102986526891),(1124,3383583),(1129,136352328237113),(1140,119311441690777),(1141,3383599),(1146,1035947773545725979),(1156,3481959),(1161,3547423),(1164,11142297321521979711530),(1173,1441214007528063023),(1176,1292558934397468686),(1178,12550594707),(1193,136904768675993),(1195,1139543212849643722),(1198,3514721),(1211,3481903),(1212,1135007167763120182),(1224,12953321521),(1228,3547439),(1230,1117010367546597430),(1233,136905573982361),(1260,13208413754460270542886),(1262,562998336295469085),(1264,216198623187353614),(1270,3481969),(1271,1842040971433844776),(1275,1080963428250927248),(1277,8486484158686758821927),(1278,995407130629849244),(1282,1918659564040838266886),(1284,9187550532427432247465),(1285,13208332681418425950255),(1296,9335052420824927125704),(1303,11142698173774585741350),(1307,562985691509047338),(1310,16107307089),(1314,549505679355207728),(1329,1139532766213939354),(1331,1585334694974251033),(1333,999917328870744214),(1339,999919527894032538),(1344,1080983769819512859),(1357,12953297049),(1364,1139541562776838349),(1371,100616656593031),(1387,13356163207),(1388,4501550553319300980824),(1391,157236001693722),(1393,136904701575337),(1405,999920078253867213),(1408,9335052420824927150280),(1413,136905573965977),(1415,999919527893885067),(1416,16980336845),(1420,11806425149669825175577),(1430,824242854582960266),(1432,842273747645841542),(1439,29058351118),(1458,9187550532427432255689),(1465,68723839295536),(1470,16175030487),(1492,106114214789265),(1493,2176950012070290743302),(1496,13651694112460438921266),(1501,121510733349021),(1508,136903762043084),(1509,136903761952921),(1513,16980345005),(1519,139104932823221),(1539,24763383822),(1548,139104932790485),(1558,157236001693710),(1560,12953297041),(1577,139104932790453),(1592,562998336295403549),(1601,224854087524358),(1603,1747432393037717551),(1606,1819489987075645487),(1607,120409073991837),(1628,12550750355),(1629,1360193193492398094),(1640,98416425255046),(1642,8486502191235264069766),(1648,71939609680754869359984774),(1655,12953264273),(1656,1035947773545898086),(1659,164380478373928),(1662,11437499272096421175334),(1669,17833574512392270791196678),(1677,130857051988138),(1680,9664061455),(1695,999919527357014163),(1700,1139541562776576173),(1712,138553096110173),(1718,67103352950441142543122578),(1740,16980541681),(1745,1121524415823773900),(1749,14362542169),(1753,8597218688323234226386),(1774,175926223011896),(1778,12282093703),(1789,819740354534367366),(1801,842273747646120104),(1815,16912441459),(1842,118209782268039),(1861,9150620988537844391975),(1863,1396163716999208998),(1864,6125438744705404038538038238920710),(1870,842273747176177799),(1880,157233317101585),(1902,1819486138248028170),(1907,213858702778378),(1925,563012080190840879),(1929,61479310125936853532365404653599686696),(1932,222654258888719),(1980,16912711773),(2013,139104932823154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21241cd8613029d 0x21bc00680730042 0x379413a401d912a 0x151c2ef800b042e) (w 0x3de442487b909d6 0x3c2c13d828b0a02 0x226c1b78b7304de 0x132c0048895003a)) (q (w 0x9c039804710de 0x26000800d060a 0x26a00ec01b0131 0x28dc04481c70dc2) (w 0xb1c61681a316e6 0x223c437885d1136 0x1b54368801d013a 0x1cc00d84df09a2))) (q (q (w 0x760048027001a 0x17745548b650aad 0x11600082ec805f 0x1142628b011791) (w 0x184430a8627085e 0xb1c01780010a82 0x21bc26887cb10ba 0x34013800900e6)) (q (w 0xc8c3668634805f 0x68c1ec815d002a 0x2b7c02b886f058e 0x1f2c42e8115185a) (w 0x137c26886d50da2 0x194c2a5802f111e 0x19f4004800d00e6 0x2f7c06281c4805f)))) (q (q (q (w 0x20d42908bd31622 0x9c42e886f00ce 0x11600680730012 0x13b406d85bb0891) (w 0x2254370854d140a 0xc8c36680551126 0x15c0ae81fd002a 0x30b456f81a307b2)) (q (w 0x3bc437885d022a 0x1b4436b8045111e 0x134426587bb0daa 0x194c01784c109be) (w 0x24013800d00e6 0x28c44a4015803a 0x1cc42e886f1136 0x24006801d002a))) (q (q (w 0x760008afa802b 0x13244d18bb10941 0x454082888f103e 0x21bc163807301fe) (w 0x1174585402f8002 0x6ac1a68930808b 0x9fc15f40478db2 0x1184220404f8506)) (q (w 0xba02ac6150c22 0xc4a031c4d10f96 0xc9444c40678dc2 0x33f410c8201140a) (w 0x150c0e880a70c3e 0x18c3d2877b00aa 0x5840ae81a11906 0x45408884d30f96))))) (q (q (q (q (w 0x134436882c700ce 0xb401580211092 0x71404b889880ab 0xe3c36382a30392) (w 0x33f40d9844305ea 0x201c04882191dce 0x173432f86e1103e 0x41402a8eb1034e)) (q (w 0x1b54424802d00ce 0x8426886d109be 0x187a02ac2c70056 0x68440481b31322) (w 0x27ec04783131016 0xb40b288f51502 0xac26886d11092 0xf841c04063858e))) (q (q (w 0x22f445783f902b6 0x1fc0e48d0a80ff 0x1d243b782f5005e 0x96c35f86c519fa) (w 0x444048821904be 0x69c2e6865f0216 0xb1c02a80630a26 0x1b5426088490706)) (q (w 0x1f2c36884df0f16 0x2462017c02109a2 0x1561a5804f809e 0x24c0338893112a) (w 0x5440b0807708fa 0x132c4cc84d10da2 0x74474881e80c7 0x90425484990a02)))) (q (q (q (w 0x3fc082888f0a5e 0x1b54031851315be 0x15a44a9406389be 0x151419285510aea) (w 0xa0c3d2830d1756 0x187c641834b0432 0x4441858809014e 0x13443d486d10342)) (q (w 0xb401589fb11ea 0x24c02a407f82ca 0x27ec03f847d0626 0x5940b088f51502) (w 0x266426886d1005a 0x224202ac02b0996 0x15ac44c406d80da 0x1b84036807f8aa2))) (q (q (w 0x13443d48893112a 0x444048888f001e 0x144c0d38adf0216 0xb4017806300aa) (w 0x8426f86d51092 0x182017c3570056 0x4f407a89fb0ad6 0x68403b800f19e2)) (q (w 0x224a02ac1510222 0x15ac39a40618a4a 0x1b8444c800f0626 0x18404988951126) (w 0xd4402a834f00e6 0x19dc33c816102ba 0x23a4384882c801f 0x2eec206801d0b3a)))))) (q (q (q (q (q (w 0x5e466a40558482 0x9042978a6b00aa 0xac01680770812 0x45444780ff020a) (w 0x19e433b88910002 0x224a02ac02f0ce6 0x24444a834d009e 0x1b8402383130126)) (q (w 0x1bfc4bb86fd0da2 0x3c02a8849034a 0xac0108849005a 0x153c016885d005e) (w 0x1bc1d5400f8002 0x8608a81110216 0x72a007c00f10dd 0xbe02b81d10126))) (q (q (w 0x17411c86cb1db9 0x4440d080a70c3e 0xbc0d440478216 0x13e4898739034a) (w 0x156000844f0ae5 0x13ea02bc0010949 0x427f405d8002 0x1be00084a080c3)) (q (w 0x298a03bc00114ed 0x451040818002 0x21e0008d6c810b 0x36ca044c00119a9) (w 0x458740998002 0x2760008d3e8137 0xa04fc0010b79 0x40b740038002)))) (q (q (q (w 0x29e00081668147 0x1092055c0010e65 0x420340b18002 0x2ee00082aa8167) (w 0xdf205ec00108a9 0x413640bf8002 0x30612b81f08003 0x27da064c25719c1)) (q (w 0x95c02f40cd84ae 0x36007800c80bf 0x32a067c3a713b1 0xc4450583a701fe) (w 0x34e0e8817f0f4e 0x1267dd80490079 0xc4c08781171d21 0x1642fb40d783a2))) (q (q (w 0x16643a861f1232 0xb1c1b580d71e25 0x9435b82f500b2 0x13043a782870736) (w 0x1f2c26587391332 0x1ec7dd405989a2 0x35e007887e80f7 0x15a40c880370891)) (q (w 0x13043dd867d0282 0xde17a828700e6 0x1adc01b8059111d 0x194c58c839b004a) (w 0x1cc260874f0cfa 0x16da01bc89501ae 0x12403d80598b8e 0xde0068035006e))))) (q (q (q (q (w 0x154c34885690cd5 0x15c03783a7085e 0x132c39c831301fe 0x35a037c4d10f52) (w 0x154a00ac00f002a 0x2542f38893002e 0x13443d483f705f2 0x58423e832316e6)) (q (w 0x13043a784750cba 0xc24183889506de 0x1b5c1918139058a 0x11d45b982010996) (w 0x226c1b784c10e9e 0x3401b80730ca6 0x5e43780d7002a 0x21bc06b8063004d))) (q (q (w 0x1cc182800f002e 0xac0118015001a 0x562648054801b 0xc8c1bd87bb00d5) (w 0xa1c35b839b0982 0x1eec01c401780a6 0x9e17186b70982 0x35a006c00d10b9)) (q (w 0x26007800d0012 0x22006c99d12f1 0x1d34004400f867e 0x14e6478008806f) (w 0x2202ac2d70011 0x8cc00440638452 0x1ce0bb800880d7 0x2203dc3630011)))) (q (q (q (w 0xd84004409586ca 0x366007821e81af 0x19ea06dc2df0011 0x32e400440dd801e) (w 0x38e2b0800881bf 0x22072ce130011 0x24d4004409b8136 0x27604e800881d3)) (q (w 0x22075ce9d0011 0xd7c00440ef8bf6 0x3ce00786ee81e3 0x2207ac9fd0011) (w 0x18c400440f787e2 0x406168800881f3 0x22083cd490011 0xdcc004410983c2))) (q (q (w 0x2be0578008821f 0x22088c1490011 0x1ae400440a18142 0xce01980088227) (w 0x1c5a08bc2910011 0x2f40044119801e 0x46e12e8008817b 0x2208ecb310011)) (q (w 0x1d1c004412383e6 0x4ae2cc8008824b 0x2205fc0bf0011 0x4004412d8772) (w 0x40e08180088003 0xba004c1930011 0x3c023402f801e 0x3e007804e808f))))))) (q (q (q (q (q (q (w 0x13e05f85211185 0x90430d80bb0015 0x15c34680ca8177 0x54404a406980d2) (w 0x2fe07f80af0a26 0x4be45786711189 0x3a3a027c04f00a5 0x1642098c73911a6)) (q (w 0x4c28941338426 0x4e26f86d5034e 0x20ea054c0a91bb9 0x3484134885b0e5e) (w 0x22209bc4e312ee 0xb9c0fb80e1000e 0x1aaa003c0d70066 0x38bc09b40e19ef2))) (q (q (w 0x18c20581c4826f 0x38209cc217026e 0xb9c06b40e183a6 0x229441080a28277) (w 0x4e4070812b111e 0x71409b84430276 0x85c01a80630b4e 0xfea051c03f000e)) (q (w 0x2dc28981530962 0x74c20584431042 0x38bc36f40b7911e 0x17432c85010cd2) (w 0x74c36f405d80c2 0x19b432c809880c3 0x2dc6b080610cd2 0x102c01f85a700ba)))) (q (q (q (w 0xd403181c5026e 0x3e40518007042e 0x22e40478814800f 0xd9c43f405d90d6) (w 0x16842e84061806a 0x23e06b82e7013a 0x3a2c195802710c5 0x138c4bb82630d6e)) (q (w 0x74c33e821710fe 0x9e01a8007011e 0xd40138367110d 0x9e04781d3000e) (w 0x182047c6e104c5 0x9e01380071c5e 0x18623e8047034d 0x11ca04cc00710fd))) (q (q (w 0x9c07c409d8dc2 0x28e0478034804f 0x97c08180c31d21 0x9405180b7842e) (w 0xe6c35b82f50e9e 0x25dc26580190126 0x264260828709c6 0x173a00cc85d006a)) (q (w 0x74c04082b100ea 0x26401386e1006a 0x6642e80350032 0x9e11e8cf70231) (w 0x23a00cc0191129 0x2dc03ac4e312ee 0x94191805b0126 0x21fc143839b0d6e))))) (q (q (q (q (w 0x138c4bb84c10e9e 0xc3204cce2f10ba 0x2252051c2c10646 0x1c01a80190132) (w 0x1b5403040078046 0x136c522401989be 0x1b4443f88d30146 0x1ba030c09109a2)) (q (w 0xc4c08a888f1792 0xd426886d103a2 0xe4c115826480df 0x1ec10b839104f6) (w 0xd42718977000e 0x225403a887e8133 0x26401a807b042e 0x30e0e8861c816f))) (q (q (w 0x346c03782bd0129 0xd424880c3042e 0x3b9c164806680df 0x21fc6468c871e32) (w 0x175c00382eb00de 0x13443688099016e 0xd444980190122 0x1be08585e080cf)) (q (w 0x6403380611131 0xd444981d10132 0xbfc06b401990ba 0x2b401840619b32) (w 0x3341d8803b01fe 0xe441d2800b10be 0x1541c9821700d6 0xcc06b807b078a)))) (q (q (q (w 0x38ba018c081006a 0x33c445403b80c2 0x20744748c5300ae 0x39c3834055910e) (w 0x1d3c4478055071a 0x3fc08281150f52 0x2784018872111d6 0x744717808104ce)) (q (w 0x173a018c1d3006a 0x207c0aa88d31796 0xcc44a887f0562 0x204018801f111e) (w 0x74c0e080c11c5e 0x224c01d803503a2 0x38ba003c0070032 0xe4443f40318de6))) (q (q (w 0xa1c44a403b84f6 0x6401880350076 0x1e42e800704f6 0x8200cc0970721) (w 0x226456c89d9077e 0x74400c889500e2 0x144c27189091126 0x137c36a81a70122)) (q (w 0xd400381510046 0x2e200cce2f10ba 0x201c40f81b31752 0x3ac42898019020a) (w 0x1c0a884df0daa 0x66717885d006a 0x1d40128377004d 0x2214459839b002e)))))) (q (q (q (q (q (w 0x5e260874f1172 0x14a414380251d21 0x74443f88950146 0x69c0858091002e) (w 0x1c0a885130026 0x1d3c00c858f0daa 0x1b4427189770982 0x217401a802309a2)) (q (w 0xedc4ab40139c5e 0x12442eb85c1025a 0x14a411d80d8802f 0x1c6c677887f145e) (w 0x2254403881f1e32 0x3ac40d380910dc2 0x1d3c4bb81050216 0x130427185130daa))) (q (q (w 0x54401a801709be 0x32ea00bc013000e 0x69c37f89770dc2 0x54401a8033003e) (w 0x170403289568033 0x1bc74840218bae 0x14a414380250146 0x24c44a887f0dc2)) (q (w 0x7441138266804b 0x6401a80319126 0x4c00b81d30042 0x2b7c37f89770922) (w 0x1d3c012800702a2 0x1bfc46486d112ee 0x54401a8adf0dfa 0x5c0e980210032)))) (q (q (q (w 0x9624880070026 0x69c37f89770061 0x84012888f003e 0xd400b81d30032) (w 0x4c00381510922 0x362003c02b10ba 0xdc02940138e36 0x1cc035807a802f)) (q (w 0x861ef80068033 0x15c05984590cd9 0x4445e480af1832 0xd400f88950dc6) (w 0x2c0628008804b 0x2c445e48c190166 0x65c30140098162 0x48c0318bd30b92))) (q (q (w 0x29a018c0b10016 0xc4002806b017e 0x8401280b10012 0x3da002c0070056) (w 0x2ac3328bc907c6 0x46c0918127013e 0x2c400c800b0212 0x27c05586668013)) (q (w 0x86084811b024e 0x29c005806b017d 0x38bc05880090042 0x16003802b000a) (w 0x4440728ab70081 0x2c00f858b07be 0xd405881d30032 0x260158007000a))))) (q (q (q (q (w 0x1eec44980391131 0x21fc26086b70736 0x1c01a802d0012 0x225433e802b000a) (w 0x1a409280528013 0x2b5c73288990f36 0x21fc058839b0006 0x225401a802d1c5e)) (q (w 0x1c01580050012 0x2f4c07a8602800b 0x2a004c0630b92 0xc6c003812301d2) (w 0x640048123023a 0x2600381d3009e 0x544362810d0a25 0x8ec06c807b0e32))) (q (q (w 0x244049861d042e 0x43c447805b038e 0x21fc44a839b050e 0x2444d4019805a) (w 0x1c01a80190cde 0x47c0754009800a 0x162c01a80410006 0xac003802d10fe)) (q (w 0x1c418140038012 0x1f644498899111e 0xc71788950982 0x8c01580050012) (w 0x162d480948007 0x1e14386e102d5 0x2637080b5103d 0xc30b80490269)))) (q (q (q (w 0x334400280a08033 0x121c2fc809b0252 0x322002c0030482 0xd42ee8317075e) (w 0x1e43aa401f8006 0x7c43f82871256 0x10b42da85c7074a 0x124c01a869d0d3e)) (q (w 0xc01e8003112a 0x1600280218032 0x17e442e80ff0011 0x260bf80350006) (w 0xa1c34f85b501d9 0x21fc495875513da 0x9601e80350926 0x21fc495874f0012))) (q (q (w 0x124c01a8005039e 0x1600188950032 0x37ec04482410041 0x16002800305b6) (w 0x1d6c2a280d31125 0x134c120885d01ba 0x1d3c0128003006a 0x73c43f83671256)) (q (w 0x19f40018895000a 0x1601a80190926 0x12343c1813110b9 0x7bc06481c7074e) (w 0xc01a85dd062e 0x10cc44c4009911e 0xe9c246877d0fb2 0x79422581f90ad2)))))))) (q (q (q (q (q (q (w 0x240778107038a 0x229402185dd062e 0xd4002888f1042 0x8c00c84930006) (w 0x2637082b0800b 0x1400cc0030201 0x31c4ee80f2800b 0x36ac44d84670e7a)) (q (w 0x24c46486e9103e 0x120c3a787530122 0x208444782871256 0xca442e4021912a) (w 0xd443f8021103e 0x6c00182db000a 0x2264025892a800b 0xd443f889510ba))) (q (q (w 0x2442e401b8006 0xd4002887f103e 0x1600c8023112a 0x7141cf85850b29) (w 0x38c2ee80630baa 0x3c2654009862e 0x9602380508043 0xc01a800f1125)) (q (w 0x165c2d540318996 0xde019803f0d36 0x6d401b82d90a7d 0xcc02480170726) (w 0x14001803f0bba 0x348451e86a4802f 0x12a46fd818b0362 0x54421d8087014a)))) (q (q (q (w 0xe4c03d80f101be 0x1a742e3859b085a 0xd400b803d0d3e 0xc01f80330046) (w 0x28200bc005005a 0x21c6fd80d50b46 0xb429785a50106 0xde0018241000a)) (q (w 0x414007879f0851 0x140440f80350006 0xdc2548bc9003a 0xfc01582411126) (w 0x5c00840378006 0x4140158031006e 0xe60088030806f 0xb442e8037103d))) (q (q (w 0x1ebc03f4037800a 0x7440018105001e 0x2ec2a0881f006a 0xb4120809b1126) (w 0x8c44a802b002e 0xde01b8003000a 0xdc40f81050071 0xb442e802b002e)) (q (w 0x30c47bc4037800a 0x1e7c2968a67100e 0x22544498dab001e 0xc44478003006a) (w 0x8c42e881f000a 0xb401b8821002e 0xd2002c02b000a 0x104a00bc0030042))))) (q (q (q (q (w 0xc01440218006 0x26c0054029800a 0x143478241002a 0x1b840aa40158006) (w 0xe61ed8132806f 0xa1c41a8c711135 0x16e4180403b90fe 0x19b42b4889b0f36)) (q (w 0x12ac01b83270646 0x21fc01d8287095a 0x2252020c035112a 0xd402084a90076) (w 0xac0148015111e 0x9c003403b90ba 0x2443e284490d0a 0x224c44d89e1001e))) (q (q (w 0xc8c33685690dc2 0x21fc1438037064e 0xa400180350062 0x45400a802b111e) (w 0x2f2003c015111e 0x1c44a40278a3e 0x1401d80271796 0x4596400790ba)) (q (w 0x1406d831b0226 0x8c00340018006 0x26c03e40018002 0x10a2003c0030482) (w 0xe9c50587ad12ba 0x2c2a081210196 0x7404285010176 0x12a447484c707c6)))) (q (q (q (w 0x3ec04d8893000e 0x400280030482 0xda013c02b006a 0xd443f828711a6) (w 0xac0138895111e 0x226a013c85d0002 0x1f7c21886f30d02 0x2a400784af04f6)) (q (w 0x1b844498899006e 0xc01a887f11a6 0x2df444781150062 0x21740158001004e) (w 0x2b7a000c0030202 0xd4464817f005e 0x10a2013c1150006 0x14a434389ef09da))) (q (q (w 0x1e7c013874f07f2 0x224c44d89e1001e 0xa1c01b83270dc2 0x45444a887f0062) (w 0x3e44780350006 0x1c474851d0039 0x14001824101f6 0x2c1f280d0803b)) (q (w 0x73c0508ae3074a 0xc5c00284c90a32 0x17a013c5dd0006 0x245048d1b1b46) (w 0x117401385dd006a 0xc30b83170aba 0x1645e540098002 0x8600280030042)))))) (q (q (q (q (q (w 0x224c018804700d9 0x217400180350022 0x44007885c8023 0x2601080090002) (w 0x2c1d2806b1a35 0x73c05084b3003e 0x3e2ee8003062e 0x223c08a88d30035)) (q (w 0x3e004885d001e 0xcb400d832b025d 0x22c4478115006a 0x4004887f001e) (w 0x4400688608023 0x4004800f0116 0x5fc37083108003 0x2264195892b0e9e))) (q (q (w 0x3c64009400d806a 0x3b411e809d0122 0x1d5447589ed011e 0x2264195892b0e9e) (w 0x340858035050e 0x217443f80010012 0x231401280168003 0xd445b88af025e)) (q (w 0x6400088948013 0x301c22240018046 0x1ec1c8815104f6 0xf434f85b50b36) (w 0x8c51e8895003a 0x34840198003007e 0x140008cef006a 0x33bc000400d8056)))) (q (q (q (w 0x1454228400f800a 0x30b44648793106a 0x223c008c85d1a42 0x8c00a889b147a) (w 0x401680051536 0x4e01a800f001a 0xe9c59f87af1415 0x48403b80cb02a2)) (q (w 0x2ec00588e90a82 0x3ec04d8893000e 0x14001885d0482 0xd40078d21001a) (w 0x4016802b0026 0x45408b8892800f 0xac01a800f1a42 0xb4003888f10ba))) (q (q (w 0x1e4c22840078002 0x52c07f81a91192 0x254c29580fd0072 0x2a6c51e84c901f6) (w 0xc0008005008a 0x223c008889a8007 0x1454d8d610006 0x1c0068001005a)) (q (w 0xe51e80351a42 0x23402682890c95 0x401680350832 0x1743c88890800b) (w 0x348444a8009000a 0x3c001885d147a 0x3400380350056 0x93a002c001005a))))) (q (w 0x223c08a86f7022e 0xd4690885d000a 0xac0078003147a 0x118001005a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3901,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z981 18),(R u98 Z1936 98),Z2912⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,Z1187,(R u98 Z2163 98),Z3184⟩,⟨(R u15 Z513 15),(R u82 Z1334 82),Z2329,Z3465⟩,⟨(R Z670 u79 79),Z1526,Z2680,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1051,(R Z2034 u39 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4120,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1218,(R Z2219 u123 123),(R (R Z3228 u94 94) u125 125)⟩,⟨Z547,(R (R Z1393 u95 95) u123 123),Z2365,Z3539⟩,⟨(R u15 Z735 15),(R u98 Z1736 98),(R u117 Z2736 117),Z3765⟩⟩,⟨⟨⟨Z177,Z3959,Z177,Z177⟩,(R u18 Z1088 18),(R Z2086 u33 33),Z3001⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,Z1239,Z2252,Z3318⟩,⟨Z598,Z1453,Z2488,Z3589⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u117 Z2781 117),Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4040,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1150 u31 31),(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨(R u65 Z446 65),Z1277,(R Z2300 u47 47),Z3395⟩,⟨(R u15 Z632 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2641 u123 123),Z3635⟩,⟨Z951,(R (R (R Z1875 u33 33) u39 39) u53 53),(R u127 Z2850 127),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3907,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R u98 Z1943 98),Z2920⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,Z1192,(R (R Z2191 u47 47) u59 59),Z3196⟩,⟨Z522,Z1344,(R u48 Z2333 48),Z3491⟩,⟨Z681,(R (R Z1629 u16 16) u31 31),Z2690,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1058 117),(R (R Z2059 u103 103) u112 112),Z2966⟩,⟨⟨(R Z378 u16 16),Z4127,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1225,Z2223,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z559 u79 79),Z1400,(R Z2377 u112 112),Z3553⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1754,(R u117 Z2745 117),Z3787⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4022 u39 39) u103 103),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1095 18),Z2093,Z3010⟩,⟨(R u1 Z414 1),Z1251,Z2259,Z3324⟩,⟨(R Z614 u92 92),Z1457,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3598⟩,⟨Z922,(R u34 Z1814 34),(R u117 Z2788 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4048,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z452 65),(R Z1286 u81 81),Z2306,Z3434⟩,⟨Z643,Z1501,Z2647,Z3644⟩,⟨Z961,(R (R Z1900 u97 97) u103 103),Z2875,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R Z2934 u59 59)⟩,⟨⟨(R u15 Z314 15),(R (R Z4104 u39 39) u103 103),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1210,Z2197,Z3200⟩,⟨(R u15 Z529 15),(R (R Z1366 u31 31) u59 59),(R u48 Z2343 48),Z3498⟩,⟨Z701,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z2696 u114 114),Z3756⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,(R u117 Z1065 117),Z2065,(R Z2989 u50 50)⟩,⟨⟨Z395,Z4132,Z395,Z395⟩,Z1229,(R u48 Z2230 48),(R u63 Z3268 63)⟩,⟨(R Z564 u79 79),Z1406,(R u127 Z2420 127),Z3572⟩,⟨Z817,Z1781,(R (R u117 Z2751 117) u125 125),Z3799⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,(R u82 Z1114 82),Z2106,(R Z3017 u114 114)⟩,⟨(R u1 Z423 1),Z1262,(R Z2275 u112 112),Z3333⟩,⟨Z618,Z1467,(R (R Z2616 u55 55) u59 59),Z3615⟩,⟨Z935,(R u98 Z1836 98),Z2795,Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1177 u95 95),(R u98 Z2148 98),(R u63 Z3127 63)⟩,⟨(R Z484 u2 2),(R u18 Z1296 18),Z2313,Z3449⟩,⟨Z653,Z1509,Z2655,Z3668⟩,⟨(R Z965 u81 81),(R u34 Z1911 34),(R Z2883 u55 55),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u48 Z2026 48),Z2947⟩,⟨⟨Z332,(R (R Z4112 u39 39) u103 103),Z332,Z332⟩,Z1214,Z2207,(R (R Z3224 u125 125) u128 128)⟩,⟨Z536,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2361,Z3521⟩,⟨(R Z720 u94 94),(R u34 Z1720 34),(R u117 Z2729 117),Z3761⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u18 Z1077 18),Z2076,Z2994⟩,⟨⟨Z401,Z4157,Z401,Z401⟩,Z1233,(R u48 Z2240 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z592,Z1413,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3579⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1798 u97 97) u103 103),Z2768,Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,(R Z2115 u97 97),Z3091⟩,⟨(R u65 Z437 65),Z1268,Z2286,Z3341⟩,⟨(R u15 Z622 15),(R Z1471 u31 31),Z2623,Z3619⟩,⟨(R Z941 u17 17),(R u98 Z1840 98),(R u127 Z2837 127),Z3858⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4062,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1181 u95 95),(R u98 Z2157 98),(R u63 Z3140 63)⟩,⟨Z498,(R u18 Z1305 18),(R Z2325 u125 125),Z3460⟩,⟨(R Z665 u79 79),Z1514,(R Z2671 u50 50),Z3704⟩,⟨Z970,(R u34 Z1922 34),(R Z2906 u128 128),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3902,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z982 18),(R u98 Z1937 98),Z2917⟩,⟨⟨Z288,Z4069,Z288,Z288⟩,Z1189,Z2166,Z3185⟩,⟨(R u15 Z517 15),(R (R Z1337 u92 92) u94 94),(R u48 Z2330 48),Z3467⟩,⟨Z671,Z1606,Z2681,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1052,Z2053,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1222,(R Z2220 u123 123),(R u63 Z3232 63)⟩,⟨Z548,Z1395,Z2374,Z3540⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1739 98),(R u117 Z2738 117),Z3769⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u18 Z1089 18),(R Z2088 u33 33),Z3003⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,Z1242,Z2253,Z3319⟩,⟨Z604,Z1454,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3591⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R u117 Z2782 117),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),Z3111⟩,⟨(R u65 Z447 65),Z1280,(R Z2302 u47 47),Z3397⟩,⟨(R u15 Z633 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2642 u123 123),Z3639⟩,⟨Z952,(R u117 Z1886 117),Z2859,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3908,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z999 82),(R u98 Z1944 98),Z2922⟩,⟨⟨(R u15 Z302 15),Z4077,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1197,(R (R Z2193 u47 47) u59 59),Z3197⟩,⟨(R u15 Z524 15),Z1349,Z2339,Z3493⟩,⟨(R Z694 u16 16),(R (R Z1630 u16 16) u31 31),Z2691,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1059 117),(R (R Z2061 u103 103) u112 112),Z2968⟩,⟨⟨Z384,Z4129,Z384,Z384⟩,Z1226,(R u48 Z2224 48),(R u63 Z3265 63)⟩,⟨(R Z560 u79 79),Z1401,(R Z2378 u112 112),Z3559⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1768 u33 33) u39 39),(R (R u117 Z2747 117) u125 125),Z3789⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4023,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2096,(R Z3013 u114 114)⟩,⟨(R u1 Z417 1),Z1254,Z2265,Z3325⟩,⟨(R Z615 u92 92),Z1464,Z2594,Z3602⟩,⟨Z924,(R u98 Z1826 98),(R u117 Z2789 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4049,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1156,(R u34 Z2135 34),(R (R Z3121 u92 92) u123 123)⟩,⟨Z455,Z1288,Z2307,Z3437⟩,⟨Z650,Z1502,Z2652,Z3651⟩,⟨Z962,Z1905,Z2878,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z1955,(R Z2935 u59 59)⟩,⟨⟨(R u15 Z317 15),(R (R Z4108 u39 39) u103 103),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1211,Z2200,Z3201⟩,⟨(R u15 Z530 15),(R (R Z1367 u31 31) u59 59),(R u48 Z2344 48),Z3500⟩,⟨Z710,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2697 u114 114),Z3758⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,(R u117 Z1069 117),Z2067,(R Z2990 u50 50)⟩,⟨⟨Z396,Z4154,Z396,Z396⟩,Z1230,Z2233,(R u63 Z3269 63)⟩,⟨Z565,Z1407,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3575⟩,⟨Z820,Z1792,(R (R u117 Z2752 117) u125 125),Z3800⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4031,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),Z2109,Z3071⟩,⟨(R u1 Z424 1),Z1264,Z2276,Z3335⟩,⟨(R u15 Z619 15),(R Z1468 u31 31),(R (R Z2619 u55 55) u59 59),Z3616⟩,⟨Z936,(R u98 Z1837 98),Z2799,Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1178,(R u98 Z2151 98),(R u63 Z3128 63)⟩,⟨Z486,(R u18 Z1297 18),Z2315,Z3452⟩,⟨Z654,Z1510,Z2656,Z3670⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),(R Z2884 u55 55),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3924,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u48 Z2028 48),Z2948⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4113 u39 39) u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1215,Z2209,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z541,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2362,Z3524⟩,⟨(R Z721 u94 94),(R u34 Z1723 34),(R u117 Z2730 117),Z3762⟩⟩,⟨⟨⟨Z174,Z3955,Z174,Z174⟩,(R u18 Z1081 18),Z2077,Z2995⟩,⟨⟨Z402,Z4162,Z402,Z402⟩,Z1234,(R u48 Z2241 48),(R u63 Z3273 63)⟩,⟨Z593,Z1418,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3581⟩,⟨(R (R Z828 u79 79) u112 112),Z1799,Z2769,Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4035,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1132,Z2117,(R Z3092 u59 59)⟩,⟨(R u65 Z440 65),Z1271,Z2295,Z3352⟩,⟨Z628,(R Z1473 u31 31),Z2624,Z3620⟩,⟨Z948,(R u98 Z1841 98),(R u127 Z2841 127),Z3860⟩⟩,⟨⟨⟨Z275,Z4063,Z275,Z275⟩,Z1182,(R u98 Z2158 98),(R Z3149 u53 53)⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),(R Z2326 u125 125),Z3462⟩,⟨(R Z666 u79 79),Z1515,(R Z2673 u50 50),Z3706⟩,⟨(R u18 Z971 18),(R u34 Z1923 34),(R Z2907 u128 128),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3903,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z984 18),(R u98 Z1938 98),Z2918⟩,⟨⟨(R Z296 u66 66),Z4073,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1190,Z2170,Z3186⟩,⟨(R u15 Z518 15),Z1341,(R u48 Z2331 48),Z3488⟩,⟨Z677,Z1617,Z2682,Z3732⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1053 117),Z2056,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z374 u16 16),Z4122,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1223,(R Z2221 u123 123),(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63)⟩,⟨Z554,Z1398,Z2375,Z3542⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u117 Z2739 117),Z3774⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R u18 Z1093 18),(R Z2089 u33 33),Z3004⟩,⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1247,Z2257,Z3321⟩,⟨(R Z612 u92 92),Z1455,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),(R u117 Z2783 117),Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4046,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z449 65),(R Z1282 u81 81),Z2303,Z3412⟩,⟨(R u15 Z634 15),(R (R Z1498 u94 94) u125 125),(R Z2645 u123 123),Z3641⟩,⟨Z953,(R u117 Z1888 117),Z2871,Z3869⟩⟩⟩,⟨⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z2931⟩,⟨⟨(R u15 Z305 15),Z4078,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1200,(R (R Z2195 u47 47) u59 59),Z3198⟩,⟨(R u15 Z525 15),(R (R Z1363 u31 31) u59 59),(R u48 Z2341 48),Z3495⟩,⟨(R Z695 u16 16),(R (R Z1631 u16 16) u31 31),Z2692,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,(R (R Z2062 u103 103) u112 112),Z2977⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,Z1227,(R u48 Z2228 48),(R u63 Z3266 63)⟩,⟨(R Z561 u79 79),Z1403,(R Z2379 u112 112),Z3560⟩,⟨Z814,(R (R Z1769 u33 33) u39 39),(R (R u117 Z2748 117) u125 125),Z3791⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4024,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2102,(R Z3015 u114 114)⟩,⟨(R u1 Z420 1),(R Z1259 u17 17),Z2269,Z3327⟩,⟨(R Z616 u92 92),Z1465,Z2598,Z3613⟩,⟨Z926,(R u98 Z1827 98),Z2793,Z3840⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1158,(R u34 Z2137 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z459,(R u18 Z1290 18),Z2309,Z3439⟩,⟨Z651,Z1503,Z2653,Z3661⟩,⟨Z963,(R u34 Z1906 34),(R Z2880 u55 55),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u92 92),Z2011,(R Z2938 u59 59)⟩,⟨⟨(R Z323 u39 39),(R (R Z4110 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1212,Z2201,Z3203⟩,⟨(R u15 Z531 15),Z1381,(R u48 Z2345 48),Z3505⟩,⟨(R Z718 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2699 u114 114),Z3759⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z3949 u39 39) u103 103),(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1070 u81 81),Z2068,(R Z2991 u50 50)⟩,⟨⟨Z399,Z4155,Z399,Z399⟩,Z1231,(R u48 Z2235 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z588 u16 16),Z1411,(R u48 Z2446 48),Z3577⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1794 u97 97) u103 103),Z2753,Z3813⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1121 82),(R Z2112 u97 97),Z3085⟩,⟨(R u1 Z426 1),Z1265,Z2282,Z3337⟩,⟨(R u15 Z620 15),(R Z1469 u31 31),(R (R Z2620 u55 55) u59 59),Z3617⟩,⟨Z937,(R u98 Z1838 98),(R Z2805 u114 114),Z3849⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4059,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1179 u95 95),(R u98 Z2152 98),(R u63 Z3136 63)⟩,⟨Z492,(R u18 Z1299 18),Z2317,Z3456⟩,⟨Z663,Z1512,Z2665,Z3696⟩,⟨(R Z967 u81 81),(R u34 Z1917 34),Z2897,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3925,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1046 u17 17) u53 53),(R u48 Z2029 48),Z2958⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4114,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1216,Z2214,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z542,(R (R Z1391 u92 92) u123 123),Z2363,Z3536⟩,⟨(R Z722 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u117 Z2732 117),Z3763⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R u18 Z1083 18),Z2080,Z2997⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,Z1235,(R u48 Z2242 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z595,Z1420,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3582⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),(R (R Z2776 u50 50) u53 53),Z3828⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4038 u39 39) u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1135,(R u34 Z2119 34),(R Z3093 u59 59)⟩,⟨(R u65 Z441 65),Z1273,(R Z2297 u47 47),Z3375⟩,⟨(R u15 Z630 15),Z1490,Z2630,Z3632⟩,⟨Z949,Z1850,(R u127 (R u117 Z2843 117) 127),Z3861⟩⟩,⟨⟨⟨Z276,Z4064,Z276,Z276⟩,Z1184,(R u98 Z2160 98),Z3177⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),(R Z2327 u125 125),Z3463⟩,⟨(R Z667 u79 79),Z1516,Z2678,Z3716⟩,⟨(R u18 Z972 18),(R u34 Z1924 34),(R Z2909 u128 128),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3906 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u98 Z1942 98),Z2919⟩,⟨⟨(R Z298 u66 66),Z4075,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1191,Z2174,Z3187⟩,⟨(R u15 Z519 15),Z1343,(R u48 Z2332 48),Z3489⟩,⟨Z679,(R Z1628 u31 31),Z2683,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R (R Z2058 u103 103) u112 112),Z2965⟩,⟨⟨(R Z377 u16 16),Z4123,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1224,(R Z2222 u123 123),(R u127 Z3260 127)⟩,⟨Z558,Z1399,(R Z2376 u112 112),Z3543⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1746,(R u117 Z2742 117),Z3784⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,(R u18 Z1094 18),Z2091,Z3007⟩,⟨(R u1 Z411 1),Z1248,Z2258,Z3323⟩,⟨Z613,Z1456,(R u117 Z2525 117),Z3596⟩,⟨Z917,(R u34 Z1812 34),(R u117 Z2787 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4047,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R Z1285 u81 81),Z2304,Z3427⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),(R Z2646 u123 123),Z3642⟩,⟨Z960,(R u117 Z1898 117),Z2872,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3914,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R Z2933 u59 59)⟩,⟨⟨(R u15 Z308 15),(R (R Z4103 u39 39) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1202,(R (R Z2196 u47 47) u59 59),Z3199⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),(R u48 Z2342 48),Z3496⟩,⟨Z698,(R (R (R Z1653 u92 92) u94 94) u95 95),Z2693,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1064 117),Z2064,Z2978⟩,⟨⟨Z393,Z4131,Z393,Z393⟩,Z1228,(R u48 Z2229 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z563 u79 79),Z1404,(R Z2381 u112 112),Z3561⟩,⟨Z815,Z1780,(R (R u117 Z2750 117) u125 125),Z3792⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4028,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1109 82),Z2103,(R Z3016 u114 114)⟩,⟨(R u1 Z421 1),(R Z1260 u17 17),(R Z2271 u112 112),Z3328⟩,⟨(R Z617 u92 92),Z1466,(R (R Z2615 u55 55) u59 59),Z3614⟩,⟨Z934,(R u98 Z1828 98),Z2794,Z3841⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4053 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1176 u95 95),(R u98 Z2145 98),(R u63 Z3125 63)⟩,⟨(R Z483 u2 2),(R u18 Z1293 18),Z2311,Z3445⟩,⟨Z652,Z1504,Z2654,Z3665⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R Z2881 u55 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u48 Z2025 48),Z2946⟩,⟨⟨Z329,(R (R Z4111 u39 39) u103 103),Z329,Z329⟩,Z1213,Z2203,Z3220⟩,⟨Z532,(R (R Z1388 u92 92) u95 95),Z2354,Z3517⟩,⟨Z719,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u117 Z2727 117),Z3760⟩⟩,⟨⟨⟨Z172,Z3950,Z172,Z172⟩,Z1076,Z2070,Z2992⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,Z1232,(R u48 Z2236 48),(R u63 Z3271 63)⟩,⟨(R Z590 u16 16),Z1412,(R u48 (R Z2456 u47 47) 48),Z3578⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),Z2767,Z3816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4033,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R Z2114 u97 97),Z3087⟩,⟨(R u65 Z434 65),Z1267,Z2283,Z3339⟩,⟨(R u15 Z621 15),(R Z1470 u31 31),Z2621,Z3618⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),(R u127 (R u117 Z2834 117) 127),Z3854⟩⟩,⟨⟨⟨Z244,Z4061,Z244,Z244⟩,(R Z1180 u95 95),(R u98 Z2154 98),(R u63 Z3137 63)⟩,⟨Z497,(R u18 Z1303 18),(R Z2323 u125 125),Z3458⟩,⟨Z664,Z1513,(R Z2670 u50 50),Z3697⟩,⟨(R Z969 u81 81),(R u34 Z1918 34),Z2898,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3928 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1048 u17 17) u53 53),(R u48 Z2031 48),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4118,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1217,(R Z2217 u123 123),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z546,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2364,Z3538⟩,⟨(R Z723 u94 94),(R u98 Z1735 98),(R u117 Z2733 117),Z3764⟩⟩,⟨⟨⟨Z176,Z3958,Z176,Z176⟩,(R u18 Z1087 18),Z2083,Z2998⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,Z1236,Z2247,Z3317⟩,⟨Z596,Z1447,(R u48 (R Z2461 u16 16) 48),Z3585⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2778 u50 50) u53 53),Z3829⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4039,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1141,(R u34 Z2122 34),(R Z3094 u59 59)⟩,⟨(R u65 Z443 65),Z1274,(R Z2299 u47 47),Z3385⟩,⟨(R u15 Z631 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2633,Z3633⟩,⟨Z950,Z1852,(R u127 (R u117 Z2847 117) 127),Z3864⟩⟩,⟨⟨⟨Z282,(R (R Z4067 u39 39) u103 103),Z282,Z282⟩,Z1186,(R u98 Z2161 98),Z3183⟩,⟨Z512,(R u82 Z1323 82),(R Z2328 u125 125),Z3464⟩,⟨(R Z668 u79 79),Z1525,Z2679,Z3719⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R Z2910 u128 128),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
