import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117659421818926) (lf 90119) (lf 90119)) (lf 11879702701) (lf 1761367) (lf 8658067577)) (node (node (lf 11745222791) (lf 13825212494) (lf 11745222791) (lf 11745222791)) (lf 100617327796375) (lf 6510338135) (lf 3195205)) (node (lf 14698373275) (lf 680003) (lf 59930564976683) (lf 3342701)) (node (lf 1400875) (lf 7315497035) (lf 66528306159701) (lf 548888))) (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 63225878437907) (lf 118761685926038) (lf 3547567)) (node (node (lf 14161191059) (lf 133055269191766) (lf 14161191059) (lf 14161191059)) (lf 136901614297269) (lf 8929278099347788546210) (lf 3162451)) (node (lf 1368227) (lf 1026937276964864194) (lf 68726792478765) (lf 3252619)) (node (lf 129204361715851) (lf 13893189830) (lf 9298276040563618513076) (lf 12482723868))) (node (node (node (lf 13423149193) (lf 12483076154) (lf 13423149193) (lf 13423149193)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3260709)) (node (node (lf 47830433718279) (lf 16107044960) (lf 47830433718279) (lf 47830433718279)) (lf 12685107371) (lf 1612345298024710182) (lf 3539291)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 9298240007367613317292) (lf 3383707)) (node (lf 15906218155) (lf 7584096273) (lf 136905574121656) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 1597541) (lf 24740957921293) (lf 24740957921293)) (lf 9002857885867424759956) (lf 14698504347) (lf 3424567)) (node (node (lf 10330573011789929414664) (lf 128658296356966) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12685107373) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 8486285992611741450374) (lf 58829979607051) (lf 1666395641519816786) (lf 14362001424)) (node (lf 97318524510375) (lf 8929206034056162730178) (lf 70926889492541) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 15369355310) (lf 1204359) (lf 1204359)) (lf 16174686383) (lf 52232641470535) (lf 8658034785)) (node (node (lf 927837190347636870) (lf 128656685744206) (lf 927837190347636870) (lf 927837190347636870)) (lf 101167352037526) (lf 6376054863) (lf 3342661)) (node (lf 51131384569883) (lf 1728707) (lf 1630361895557480490) (lf 3441009)) (node (lf 32438747488267) (lf 7315628109) (lf 68727597867093) (lf 14630469656))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 133602945179827) (lf 53332287348821) (lf 3375377)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 16711622837) (lf 893029) (lf 3408215)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 8633913990596238000266) (lf 113813011087502) (lf 2039929) (lf 14362001436))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 7852204085) (lf 119311374647496) (lf 3162411)) (node (node (lf 10256777027746147745798) (lf 15435874405) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550758555) (lf 127558852821190) (lf 3408225)) (node (lf 56628540137479) (lf 7047028807) (lf 62129722695729) (lf 3506559)) (node (lf 12684992653) (lf 63227623530515) (lf 2072819) (lf 12483584058))) (node (node (node (lf 13691363466) (lf 15704342595) (lf 13691363466) (lf 13691363466)) (lf 31339772698647) (lf 53332555817037) (lf 3277113)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 1135011022429913260) (lf 132506789404873) (lf 3211625)) (node (lf 3288670247) (lf 129206509478091) (lf 16443662563) (lf 1875984)) (node (lf 792729753094504590) (lf 5973385299) (lf 14020102025498824900668) (lf 16107044899)))) (node (node (node (node (lf 1335435) (lf 133052584837166) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 12617996333166656897046) (lf 3260675)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (lf 66524279136309) (lf 12987084341976450695256) (lf 3162443)) (node (lf 1269911) (lf 1646787) (lf 15772442795) (lf 3359091)) (node (lf 90067113590792198824411146) (lf 1062970472097464460) (lf 112434676557187076642734132) (lf 15704342552))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 133602945163411) (lf 53332287348761) (lf 3490073)) (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (lf 33539064487963) (lf 1941733) (lf 3539287)) (node (lf 1417385) (lf 118211393167559) (lf 132507057873069) (lf 3187075)) (node (lf 7315234859) (lf 6510206993) (lf 13872528070710125199416) (lf 1875996))) (node (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 1794139) (lf 3440943)) (node (node (lf 12282159239) (lf 16107044965) (lf 12282159239) (lf 12282159239)) (lf 68723570860085) (lf 1908841) (lf 3514795)) (node (lf 100616656707719) (lf 15638012103) (lf 16175169768) (lf 286736)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 1990891) (lf 13825761358))) (node (node (node (lf 25839664226311) (lf 16241279043) (lf 25839664226311) (lf 25839664226311)) (lf 34638307581975) (lf 68725987057741) (lf 3473723)) (node (node (lf 50029725442059) (lf 138554169589866) (lf 50029725442059) (lf 50029725442059)) (lf 1432179320012849198) (lf 136905372803273) (lf 3391851)) (node (lf 7046832169) (lf 129207314800843) (lf 134706483585203) (lf 16241278992)) (node (lf 96218677297294) (lf 7852499029) (lf 16980549821) (lf 16643981347)))) (node (node (node (node (lf 873787397950750854) (lf 12214362166) (lf 873787397950750854) (lf 873787397950750854)) (lf 63225475784723) (lf 119311441748119) (lf 3416479)) (node (node (lf 5570453523) (lf 15369683030) (lf 5570453523) (lf 5570453523)) (lf 66524279119897) (lf 106994141352965631956762658) (lf 3408207)) (node (lf 319523) (lf 1876169) (lf 68727060930667) (lf 3539315)) (node (lf 102815948431499) (lf 5302181903) (lf 134706483601589) (lf 16912449560))) (node (node (node (lf 13745036271623) (lf 113262180548666) (lf 13745036271623) (lf 13745036271623)) (lf 8929043885775664726162) (lf 66526426865689) (lf 3522845)) (node (node (lf 14228553877) (lf 827488) (lf 14228553877) (lf 14228553877)) (lf 11584834534455803985946) (lf 56631493189671) (lf 3391835)) (node (lf 1026919682631073954) (lf 127008023109831) (lf 139104127393965) (lf 3416479)) (node (lf 7315234829) (lf 7583932433) (lf 136905641238713) (lf 16241279004))) (node (node (node (lf 13624369291) (lf 14631329882) (lf 13624369291) (lf 13624369291)) (lf 16443187381) (lf 12765570287405265141786) (lf 3162419)) (node (node (lf 963870385950048390) (lf 16643981413) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723570810909) (lf 66527500755017) (lf 3342691)) (node (lf 127005338427527) (lf 50033081294923) (lf 132506990739632) (lf 12482723856)) (node (lf 11142049619144025096206) (lf 118211795902611) (lf 1925307) (lf 14631067738))) (node (node (node (lf 9961593089371192508422) (lf 16912449603) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11437260579116744491030) (lf 121510666338508) (lf 3162431)) (node (node (lf 12550627475) (lf 136355683172466) (lf 12550627475) (lf 12550627475)) (lf 12617973936) (lf 9150666052578913616040) (lf 3539307)) (node (lf 15637749927) (lf 8634058123378647646346) (lf 133605898215603) (lf 1335320)) (node (lf 26941189333009) (lf 14832836821) (lf 1056863) (lf 102266258800686))))) (node (node (node (node (node (lf 155659) (lf 119858445107246) (lf 155659) (lf 155659)) (lf 132503030849709) (lf 48934106587207) (lf 8658067569)) (node (node (lf 13892706439) (lf 13825253454) (lf 13892706439) (lf 13892706439)) (lf 828762948696850582) (lf 6510338127) (lf 3227973)) (node (lf 981886983751221386) (lf 811075) (lf 1630362445917470794) (lf 3285391)) (node (lf 32438747504683) (lf 761933) (lf 66528306159669) (lf 1597464))) (node (node (node (lf 4764852231) (lf 12214599734) (lf 4764852231) (lf 4764852231)) (lf 92484965266054652776169490) (lf 118761685827734) (lf 3383707)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 12416639145) (lf 1876069) (lf 3277139)) (node (lf 1400995) (lf 1630279) (lf 68727060930637) (lf 3375481)) (node (lf 6862972516324592599178) (lf 113813011087502) (lf 9150688575524852891828) (lf 548892))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 4094074931) (lf 103972048137830297449857048) (lf 3309861)) (node (node (lf 47832447000599) (lf 16241279072) (lf 47832447000599) (lf 47832447000599)) (lf 102816351084699) (lf 128108608643239) (lf 3318163)) (node (lf 30239724199943) (lf 8486430125394151096454) (lf 1974385) (lf 3408255)) (node (lf 12685025453) (lf 1728595) (lf 136905573990584) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 1876163) (lf 42333143965709) (lf 42333143965709)) (lf 1499191) (lf 990912328639266970) (lf 3473719)) (node (node (lf 10330573028832560988180) (lf 131956831289446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16980091067) (lf 108807751456828358694338600) (lf 3506535)) (node (lf 8486322021408760414342) (lf 99739700883462732043010058) (lf 1666395641519816754) (lf 14630469648)) (node (lf 97318524510351) (lf 8043744303020015894674) (lf 68727329366109) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 126455514972206) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 52232641470487) (lf 8657969249)) (node (node (lf 1140973581) (lf 131955220676686) (lf 1140973581) (lf 1140973581)) (lf 100617260679318) (lf 12913153249393756520526) (lf 3162439)) (node (lf 10478164980977407000588) (lf 1859779) (lf 15906726115) (lf 3457393)) (node (lf 58827831894059) (lf 14832738507) (lf 68727597867061) (lf 786456))) (node (node (node (lf 10134610055) (lf 128655075131446) (lf 10134610055) (lf 10134610055)) (lf 102816485367955) (lf 66526426882133) (lf 3490065)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 16711622825) (lf 958565) (lf 3424599)) (node (lf 1384611) (lf 56630687883271) (lf 110016824881924623227781164) (lf 3473785)) (node (lf 8633913991695749628042) (lf 6510207053) (lf 66528306077753) (lf 14630469660))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 7852236853) (lf 136354006221012) (lf 3375405)) (node (node (lf 12282159251) (lf 15436914790) (lf 12282159251) (lf 12282159251)) (lf 846779546229620890) (lf 127558852821158) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 729161) (lf 7584161841) (lf 3539327)) (node (lf 15906349229) (lf 63228026216531) (lf 2072811) (lf 1335363))) (node (node (node (lf 13691617421) (lf 15705071722) (lf 13691617421) (lf 13691617421)) (lf 34638307680295) (lf 68725987057755) (lf 3359035)) (node (node (lf 32437539397651) (lf 131957099724906) (lf 32437539397651) (lf 32437539397651)) (lf 4228341815) (lf 132506789404841) (lf 3309929)) (node (lf 3825541159) (lf 113813212455051) (lf 16443662547) (lf 15435874320)) (node (lf 96768768688294) (lf 6241820755) (lf 14020102025498824769596) (lf 16107462768)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 32439284441139) (lf 12617996333166656798742) (lf 3293443)) (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 31339772715033) (lf 1859683) (lf 3244363)) (node (lf 1269903) (lf 1679555) (lf 15772246187) (lf 3391859)) (node (lf 102816082665643) (lf 1695823) (lf 139104933028083) (lf 16107044888))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 133603213598867) (lf 66526426882121) (lf 3522841)) (node (node (lf 15944596496403) (lf 133055537627226) (lf 15944596496403) (lf 15944596496403)) (lf 34638576115755) (lf 2007269) (lf 3178841)) (node (lf 1482921) (lf 127007486189767) (lf 139104396091597) (lf 3219847)) (node (lf 4094042157) (lf 7583948817) (lf 13872528070710125068344) (lf 15435874332))) (node (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (lf 16443154611) (lf 12765570287955625001034) (lf 3457327)) (node (node (lf 14429642887) (lf 16108003440) (lf 14429642887) (lf 14429642887)) (lf 33539064438813) (lf 66528037642343) (lf 3539297)) (node (lf 127005875314855) (lf 15638143177) (lf 132506990739632) (lf 1335312)) (node (lf 26941189316623) (lf 102158438002440724053245970) (lf 1990875) (lf 14362001443))) (node (node (node (lf 43433863553039) (lf 16241942642) (lf 43433863553039) (lf 43433863553039)) (lf 11437260579666835947558) (lf 68725987057693) (lf 3506491)) (node (node (lf 50031738724379) (lf 133057014022256) (lf 50031738724379) (lf 50031738724379)) (lf 1548473) (lf 136905372803241) (lf 3441003)) (node (lf 7046897705) (lf 120410416439435) (lf 16309313747) (lf 16643981328)) (node (lf 1450033) (lf 7852433429) (lf 16980484285) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 32439284424723) (lf 119311441649815) (lf 3449251)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 66524279021593) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 352291) (lf 1745101) (lf 62129722712141) (lf 3277173)) (node (lf 129205167038635) (lf 52232104534087) (lf 139104933028053) (lf 1335324))) (node (node (node (lf 22541666230281) (lf 117660227125306) (lf 22541666230281) (lf 22541666230281)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3178789)) (node (node (lf 1237015) (lf 1876064) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 1612345848116297798) (lf 3440987)) (node (lf 1368103) (lf 118211393151111) (lf 9298240007368016167116) (lf 3441021)) (node (lf 90673421238059478307651596) (lf 7584096329) (lf 136905641107641) (lf 16643981340))) (node (node (node (lf 13624500363) (lf 786499) (lf 13624500363) (lf 13624500363)) (lf 12685058197) (lf 14832853195) (lf 3309875)) (node (node (lf 31337759301653) (lf 16644874360) (lf 31337759301653) (lf 31337759301653)) (lf 68723570745373) (lf 66527500754985) (lf 3359079)) (node (lf 127005875298439) (lf 58829979623499) (lf 1990771) (lf 548880)) (node (lf 11142112670088899674126) (lf 133605361377491) (lf 1794235) (lf 786467))) (node (node (node (lf 11745222795) (lf 16913031292) (lf 11745222795) (lf 11745222795)) (lf 101717107957927) (lf 138553297944788) (lf 3350935)) (node (node (lf 14698111123) (lf 138554706460786) (lf 14698111123) (lf 14698111123)) (lf 1597507) (lf 1925227) (lf 3178861)) (node (lf 12416589993) (lf 1679437) (lf 1099011914909499570) (lf 11677319192)) (node (lf 62125695688745) (lf 16443449557) (lf 1056831) (lf 11677491246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677728814) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879702697) (lf 48934106587159) (lf 8658067553)) (node (node (lf 113811198697607) (lf 15369617486) (lf 113811198697607) (lf 113811198697607)) (lf 101167352135846) (lf 6376087639) (lf 3260741)) (node (lf 33537051025429) (lf 1630403) (lf 1630362445917470762) (lf 3375473)) (node (lf 58827026571307) (lf 893005) (lf 68727329415253) (lf 13825064984))) (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 102816619602099) (lf 118211594469526) (lf 3326221)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 16711622839) (lf 827491) (lf 3293523)) (node (lf 1466531) (lf 56630151028807) (lf 68727060930605) (lf 3408249)) (node (lf 8633913991695816810658) (lf 13893189774) (lf 9298262528114529304756) (lf 1597468))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 7852171315) (lf 136903762043093) (lf 3326245)) (node (node (lf 47832446984211) (lf 16643981408) (lf 47832446984211) (lf 47832446984211)) (lf 12550824107) (lf 128108608413863) (lf 3342687)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 70926084186217) (lf 3441023)) (node (lf 11879686285) (lf 63227757764691) (lf 136904768684216) (lf 12215148598))) (node (node (node (lf 9887797121271134789642) (lf 15435874371) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 34638441930803) (lf 1810525) (lf 3506487)) (node (node (lf 10330573028832560988168) (lf 133056342933606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16980091061) (lf 108807751488355205353373736) (lf 3539303)) (node (lf 8486322024707295297670) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 786448)) (node (lf 97318524477583) (lf 8929188018558074372242) (lf 68727329366077) (lf 15704342563)))) (node (node (node (node (lf 1597575) (lf 128654538260526) (lf 1597575) (lf 1597575)) (lf 16174686377) (lf 47834326425623) (lf 3162371)) (node (node (lf 3288473615) (lf 133054732320846) (lf 3288473615) (lf 3288473615)) (lf 1515577) (lf 6510321753) (lf 3211591)) (node (lf 10478164998020038606868) (lf 630857) (lf 15906726059) (lf 3482023)) (node (lf 58827026554891) (lf 15906480331) (lf 112434528969722038816768052) (lf 1875992))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 102816619585683) (lf 53332287348809) (lf 3277079)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 1116994424628740264) (lf 1876195) (lf 3473751)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 139104396091627) (lf 3506553)) (node (lf 1417261) (lf 6510207049) (lf 70926621024313) (lf 786460))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 7852171285) (lf 136354006221000) (lf 3359023)) (node (node (lf 14429642899) (lf 15704342629) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 127558852591782) (lf 3473761)) (node (lf 100617059377319) (lf 860233) (lf 13577380161132188991536) (lf 196624)) (node (lf 15906218125) (lf 50033618214931) (lf 2072795) (lf 1597603))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 34638307680279) (lf 53332555816989) (lf 3391803)) (node (node (lf 50029725442067) (lf 133056611369066) (lf 50029725442067) (lf 50029725442067)) (lf 4228341807) (lf 136904835915977) (lf 3342697)) (node (lf 7046766631) (lf 129207314784459) (lf 16443662515) (lf 15704342544)) (node (lf 96768768688270) (lf 7852433491) (lf 14020102025498287898684) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (lf 63225610018867) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 5570224147) (lf 14362083414) (lf 5570224147) (lf 5570224147)) (lf 66524279136297) (lf 63229100089443) (lf 3342667)) (node (lf 1237135) (lf 1679561) (lf 1062978719843958954) (lf 3424627)) (node (lf 96218878664843) (lf 5302214727) (lf 136905641320661) (lf 16241279000))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3391773)) (node (node (lf 46731190542357) (lf 136354072559706) (lf 46731190542357) (lf 46731190542357)) (lf 11584834534455804051498) (lf 1892455) (lf 3211609)) (node (lf 1482925) (lf 113812943986823) (lf 139104396091565) (lf 3375485)) (node (lf 7315267629) (lf 7584096333) (lf 13872528070709319761976) (lf 15704342556))) (node (node (node (lf 13624270987) (lf 14362894422) (lf 13624270987) (lf 13624270987)) (lf 12685090997) (lf 12765570287955625000986) (lf 3506479)) (node (node (lf 14429905047) (lf 16241279077) (lf 14429905047) (lf 14429905047)) (lf 68723570860077) (lf 62129454243913) (lf 3162467)) (node (lf 100617059360903) (lf 1044953874296258696) (lf 16175169712) (lf 11677319184)) (node (lf 34637770743847) (lf 120410953392339) (lf 1990843) (lf 14362632278))) (node (node (node (lf 43433863536651) (lf 16643981379) (lf 43433863536651) (lf 43433863536651)) (lf 11437260579666835947542) (lf 68725718556701) (lf 3522875)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (lf 1548465) (lf 8855486620552901755048) (lf 3457387)) (node (lf 11879653543) (lf 129206509461643) (lf 16309313715) (lf 16912449552)) (node (lf 26941189365777) (lf 14564368595) (lf 139104664527037) (lf 16912769148)))) (node (node (node (node (lf 2617319431) (lf 113261912113206) (lf 2617319431) (lf 2617319431)) (lf 63225878470707) (lf 118211661586583) (lf 3482023)) (node (node (lf 10403094675) (lf 128657222615126) (lf 10403094675) (lf 10403094675)) (lf 11511308765289616048152) (lf 8634112179769926238370) (lf 3457359)) (node (lf 417827) (lf 1876173) (lf 62129722712109) (lf 3309941)) (node (lf 102816082649227) (lf 12322848423038629232654) (lf 139104933028021) (lf 11677319196))) (node (node (node (lf 40133852274697) (lf 119859250413626) (lf 40133852274697) (lf 40133852274697)) (lf 8929061901273685835922) (lf 66526963769369) (lf 3195173)) (node (node (lf 30238247673875) (lf 15435874400) (lf 30238247673875) (lf 30238247673875)) (lf 103916399648939) (lf 1612345848116297766) (lf 3473755)) (node (lf 30239724216359) (lf 127007486173319) (lf 9298240007368016167084) (lf 3539325)) (node (lf 11879686315) (lf 6510157841) (lf 136904835801273) (lf 16912449564))) (node (node (node (lf 7453250302387237781643) (lf 1597536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16443220149) (lf 120410684874907) (lf 3359031)) (node (node (lf 31337759301641) (lf 16912449637) (lf 31337759301641) (lf 31337759301641)) (lf 11658900734476825231388) (lf 66528037642313) (lf 3408231)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 64329148555347) (lf 1597456)) (node (lf 11142112670088899641358) (lf 120410953375891) (lf 1135040162709586106) (lf 1335392))) (node (node (node (lf 13892706443) (lf 117661569302606) (lf 13892706443) (lf 13892706443)) (lf 101717107957911) (lf 138553297944780) (lf 3547567)) (node (node (lf 12550627467) (lf 138555109113976) (lf 12550627467) (lf 12550627467)) (lf 581699) (lf 59930565173323) (lf 3244397)) (node (lf 15637815465) (lf 630859) (lf 2007157) (lf 12214255640)) (node (lf 62125695688721) (lf 14564368533) (lf 778303) (lf 13087653934))))) (node (node (node (node (node (lf 1138823) (lf 11677769774) (lf 1138823) (lf 1138823)) (lf 132503030849705) (lf 48934106488855) (lf 8658034801)) (node (node (lf 13892968591) (lf 126457662455886) (lf 13892968591) (lf 13892968591)) (lf 101167352135830) (lf 6376087631) (lf 3293509)) (node (lf 51129237069845) (lf 1663171) (lf 1630362445917274154) (lf 3408241)) (node (lf 58827831877675) (lf 630797) (lf 68727329415221) (lf 14362001432))) (node (node (node (lf 4764917767) (lf 15369420854) (lf 4764917767) (lf 4764917767)) (lf 100617462112403) (lf 1777753) (lf 3326223)) (node (node (lf 14161207443) (lf 14630518874) (lf 14161207443) (lf 14161207443)) (lf 136901614297257) (lf 860261) (lf 3359063)) (node (lf 1859747) (lf 56630687948871) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 8633859947400709554314) (lf 13893157006) (lf 9298276040562678857908) (lf 13825064988))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 4094107701) (lf 136903762043081) (lf 3211559)) (node (node (lf 47832446984199) (lf 16912449632) (lf 47832446984199) (lf 47832446984199)) (lf 12550824091) (lf 127008828350631) (lf 3375457)) (node (lf 56628003266567) (lf 598087) (lf 7584194665) (lf 3473791)) (node (lf 15906250925) (lf 63228026200147) (lf 1121530463204868280) (lf 12482723875))) (node (node (node (lf 11543879818) (lf 15436636262) (lf 11543879818) (lf 11543879818)) (lf 34638441930791) (lf 53332555817045) (lf 3522871)) (node (node (lf 10330573028832560971784) (lf 136354877866086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16980091053) (lf 136905372803303) (lf 3178857)) (node (lf 1384489) (lf 120410416455883) (lf 1666395090623021106) (lf 827408)) (node (lf 96218744414351) (lf 8929206032956583854226) (lf 14020102025498824900700) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 1080961229026328744) (lf 12617996333166656897094) (lf 3187075)) (node (node (lf 10035244958226898321416) (lf 136353267253326) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 31339772813337) (lf 8657838173) (lf 3342663)) (node (lf 10478164998020038606860) (lf 11953940565911115726914) (lf 130307900137643) (lf 3539313)) (node (lf 58827831861259) (lf 15906611405) (lf 112434676543674628493180980) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 133603213631667) (lf 66526963769431) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 1908965) (lf 3490135)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 132507057873101) (lf 3539321)) (node (lf 4094009387) (lf 7584096335) (lf 13872528070710125199448) (lf 827420))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 12416622771) (lf 136354006204616) (lf 3408175)) (node (node (lf 118209782145171) (lf 15705350250) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504349) (lf 127008761233574) (lf 3490145)) (node (lf 127005338443943) (lf 14564270279) (lf 132507057856689) (lf 229392)) (node (lf 8707709976289488486540) (lf 63228026183699) (lf 2072763) (lf 13825064995))) (node (node (node (lf 25839664226315) (lf 16107724912) (lf 25839664226315) (lf 25839664226315)) (lf 30239992635415) (lf 68725718605853) (lf 3440955)) (node (node (lf 32437539397643) (lf 136355146301546) (lf 32437539397643) (lf 32437539397643)) (lf 4228309039) (lf 136904835915945) (lf 3359083)) (node (lf 3825606697) (lf 120410282221707) (lf 134706483716307) (lf 16107044880)) (node (lf 96768768655502) (lf 7852466261) (lf 16980549869) (lf 16241680498)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 63225878454323) (lf 119311441748167) (lf 3350935)) (node (node (lf 5570256915) (lf 14362124374) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 10335993998) (lf 1745097) (lf 1941613) (lf 3506547)) (node (lf 129204361732267) (lf 5302214671) (lf 136905641320629) (lf 16643981336))) (node (node (node (lf 7305658333200028598407) (lf 13087752250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8929061901273753084066) (lf 53332287332377) (lf 3490077)) (node (node (lf 14228299922) (lf 138553095848026) (lf 14228299922) (lf 14228299922)) (lf 11584834534455804051482) (lf 57731273252903) (lf 3359067)) (node (lf 1876141) (lf 127008023060679) (lf 132507057627309) (lf 3391869)) (node (lf 7315365933) (lf 6510190609) (lf 136905641238745) (lf 16107044892))) (node (node (node (lf 11476885643) (lf 14630469699) (lf 11476885643) (lf 11476885643)) (lf 12416622741) (lf 12765570287955624935450) (lf 3522863)) (node (node (lf 118209782145159) (lf 16242221170) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 62129454243881) (lf 3309923)) (node (lf 127005875364007) (lf 1663051) (lf 16175136944) (lf 12214255632)) (node (lf 11142112670088899674150) (lf 133605092925651) (lf 1925339) (lf 14630469667))) (node (node (node (lf 43433863536647) (lf 16644595832) (lf 43433863536647) (lf 43433863536647)) (lf 11437260579666835849238) (lf 68725718491165) (lf 3277117)) (node (node (lf 50031738707979) (lf 138554572243056) (lf 50031738707979) (lf 50031738707979)) (lf 1515697) (lf 9150634525732254580904) (lf 3506539)) (node (lf 12416524455) (lf 8634004080183119200394) (lf 16309182643) (lf 229400)) (node (lf 62125695688749) (lf 16443416787) (lf 1139544861982818492) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 63225610002451) (lf 118761685926086) (lf 3514795)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 12416639157) (lf 8929260084949279064226) (lf 3490127)) (node (lf 811043) (lf 1876181) (lf 68726792478797) (lf 3342709)) (node (lf 129205167055019) (lf 113813078204559) (lf 136905641074869) (lf 12214255644))) (node (node (node (lf 11275411590) (lf 12483035194) (lf 11275411590) (lf 11275411590)) (lf 1482805) (lf 66526426767385) (lf 3227941)) (node (node (lf 30238247673863) (lf 15704342624) (lf 30238247673863) (lf 30238247673863)) (lf 12685107379) (lf 1612345848116068390) (lf 3490139)) (node (lf 56628003282983) (lf 127008023044231) (lf 9298226494919463764140) (lf 3359103)) (node (lf 12684992683) (lf 7583899665) (lf 136905574121688) (lf 11677319203))) (node (node (node (lf 15944059559947) (lf 1876035) (lf 15944059559947) (lf 15944059559947)) (lf 16443154581) (lf 14698569883) (lf 3408183)) (node (node (lf 48932092846103) (lf 16913309820) (lf 48932092846103) (lf 48932092846103)) (lf 12685107381) (lf 66528037642281) (lf 3424615)) (node (lf 8486322024707362447522) (lf 50033081278475) (lf 64329148424243) (lf 13825064976)) (node (lf 11142112669538808283150) (lf 133605092909203) (lf 2072701) (lf 1335397))) (node (node (node (lf 113811198697611) (lf 119860592590926) (lf 113811198697611) (lf 113811198697611)) (lf 101717107859607) (lf 6510338139) (lf 3178821)) (node (lf 14698111115) (lf 614467) (lf 59930565173291) (lf 3309933)) (node (lf 15637881001) (lf 6241755211) (lf 68727597867123) (lf 12482723864)) (node (lf 62125695672337) (lf 9003002018649834406036) (lf 210015311609918) (lf 113261375242286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fe3b281fd1009 0x223a294c4a90a51 0xc0c25d4901875e 0x47c25e490385fa) (w 0xc8c20f49058232 0x1b6a484c4bb120f 0x1ca432846db8e82 0x75c486c6df1217)) (q (w 0x244602983a4921f 0x244e45e84d31189 0x1e4a48ac43d0f1d 0x245e47a88c1087a) (w 0x245647389151179 0x1c2248cc7290e4d 0xe9a384c7270e52 0x1d04326491b8056))) (q (q (w 0x247639486ca8c9b 0x134c2d7491f8e4e 0x188c39f85fe9243 0x24963a087229247) (w 0x1b1c39fc7410e7d 0x1b6c39149278bfe 0x19ae3a0866a9253 0x24ae47183c10ed5)) (q (w 0x4a434386c30c85 0x1874370492d861e 0xa1a498c4c1125f 0x1cfc391493382ee) (w 0x248449ac5ff0e7f 0x24e6492865c926f 0xa1a49dc3230741 0xce41d0493d851a)))) (q (q (q (w 0x25060bc84f8927f 0x18aa4a1c0510749 0x5140eb462b8da2 0x251e1e08772928b) (w 0x252e47a8949918a 0x2536458846d0f6d 0xea24a7c7490bfd 0xc8c1d349518646)) (q (w 0x255604381ee92a7 0x255e23f84811125 0x255c44a8485114d 0x25660c581da92af) (w 0x45a32cc7310cb1 0x131427b495b81aa 0xdac1d0495d86a2 0x169e12c85a692bf))) (q (q (w 0x18042c582d10bd1 0x7ec26f854c92c3 0x2596127823492c7 0x1b224b3c1570995) (w 0x624b4c7370e72 0x20724b5c8550faa 0x624b6c7f7010e 0x1fd443d881500f6)) (q (w 0x25c6311873492df 0x1a72367c6d10d9d 0x1b4434f469d8e1a 0x25ce30d86608d3f) (w 0x1b1c35bc7410d6d 0x25de30f867292eb 0x1afa4bcc7390cd9 0x1f6400c497792ee))))) (q (q (q (q (w 0x1adc39a47d990b2 0x1fd443d801892f7 0x1f7442e801892fb 0x20dc3e4801892ff) (w 0x1d163a285fe8f93 0x2606401808710fd 0x260e3ec807d10fd 0x22024c2c61d0ca5)) (q (w 0x22524c3c97f00fa 0x20124c4c4830912 0x20024c5c881010e 0x262c240887d010e) (w 0x20042408804931b 0x3ec07f8018931f 0x22ec23f88aa9323 0x231c23f88b69327))) (q (q (w 0x265e3a0865c932b 0x199249cc93904ed 0x1ca4355461f8c3e 0x1a9e3a086a69333) (w 0x1f1400c499b8e46 0x1c343a347c59036 0x774329c5ff0ca6 0x195e3108656933b)) (q (w 0x1b1a4cfc19503d9 0x1ce439b49a18d4e 0x26960bc81389347 0x4e24d3c087022d) (w 0x1fd440a89a98402 0x21c0f649ab91be 0x26ac1028814935b 0x22643ea81389357)))) (q (q (q (w 0x26be33f830e8fab 0x1fd646f87f50271 0x185e09486170c89 0x2692322c2051351) (w 0x170c2e284b30b2e 0x11fc3ec49a58242 0x120441d49a992fe 0x6744bf49b1907e)) (q (w 0x1ec3ff49b3900a 0x49414549b580fa 0x3e43ec49b78242 0x45a4dcc10101fa) (w 0x26f607e89bb80f6 0x26fe18283090849 0x270607e80f90031 0x197a4e1c20905f1))) (q (q (w 0x9e415b89c592f2 0x1b1c3a08696938f 0x272e39c86b89393 0x273e22a89cd8d52) (w 0x23da4e8c339074d 0x226a4e9c8150412 0x23124eac89f09ce 0x23124ebc6050c02)) (q (w 0x20c24ecc6070c16 0x1ab24edc8230c12 0x104c25f89dd925e 0x242e485866093bf) (w 0xe924f0c3050689 0x55c0f849e386d6 0xe941a2805b13cb 0x22b24f3c07f074e)))))) (q (q (q (q (q (w 0x7c24f4c8e50796 0xc2c26749eb833a 0x1ff400c49ed860a 0x26dc00c49ef8f82) (w 0x1f4400c49b7937e 0x125445f47d190a2 0x22f430488e693e3 0x27d60ce81ec93e7)) (q (w 0x8ea0b0c12102c1 0x7ba4fbc2530ada 0x1d224fcc14d040a 0x182447a47498da2) (w 0x17024ecc9d91182 0xa1a4fdc4af0966 0xd4c2ab49fd845a 0x1c2e30e870a93ff))) (q (q (w 0x2806400842f1025 0x1eb4463846f114d 0xd5627483549407 0x1bba502c57f0b65) (w 0x281e39186ef8e82 0x155a504c33d074d 0x28362da8a0b89a2 0x283e16b818b0571)) (q (w 0x284609881350559 0x19bc38ac7290e29 0x1d063a087109427 0x154a50ac5170aa9) (w 0x5fc2ab4a178a2e 0x286e19d83a69433 0xda50ec6210e31 0xf043b140378676)))) (q (q (q (w 0xc1418383a0943f 0x20840a288ac9443 0x28963a087049447 0x1c4c513c7390cbd) (w 0x1c464b887109453 0x87416b85630bd6 0x1c8c2da49718bf2 0x28b61e0889e9457)) (q (w 0x1c9c2f5861b0e75 0x28be2aa88ea8e4f 0xe9a518c4b10a7d 0x268c3924a338066) (w 0x254251bc5e7146b 0x242c139495186ae 0x121c4534a3983be 0x1cc43064a3b9102))) (q (q (w 0x4a4002863b147b 0x29060c2818d147f 0x1c4a521c43d0b65 0x1d043914a458e72) (w 0x1552524c563148f 0x62c0ef4a4b83e6 0x293e28b8550949b 0x9e2528c2970f15)) (q (w 0x294e2fe85631452 0x295638987390db9 0x17a2528ca511189 0x18340024a57859a) (w 0xdcc1d2460d8c1e 0x29664bc86dc8c1f 0x155a52dc9a30e0d 0x15f42f44a5d8412))))) (q (q (q (q (w 0x298601a83a694bf 0x9e2531c57f0ac9 0x299610e82b5138a 0x25fa533c0fb12fd) (w 0x6f40d44a698c1e 0x29b639c864e94d7 0x4840af466d8cda 0x29be17482f882bf)) (q (w 0x4c40998a71841a 0x21340c5881294e7 0x230c241888c94eb 0x208c241881c94ef) (w 0x2314241888e94f3 0x224424188c694f7 0x11fc241887e94fb 0x87415d4a3b9476))) (q (q (w 0x5140ef4a7f8bfa 0x188631086749503 0x17aa33ac57f0bd5 0x17e4541c47305ae) (w 0x290e14b8a42950b 0xe92543c0bb022d 0x20c1d24a89810e 0x2a360a284c09517)) (q (w 0x127e09384ad093d 0xadc547c66b0e69 0x2a4e23985e69523 0x17aa54ac61d0cc5) (w 0x280c3d682d71522 0x17e44e0883f043a 0x231c3ee885d0bfa 0x145c2f447dd81d2)))) (q (q (q (w 0x2a461b883a49383 0x21f254bc3b31181 0xdc454cc8810902 0x1d7a54dc98912ae) (w 0x247c2da4a9d8782 0x2a861e0888a953f 0x16d2515c4d31455 0x28b43b04aa389a6)) (q (w 0x2a9610e8566945b 0x222a553c3c10ec1 0x2aa64408a9d953a 0x2aae42e848310a1) (w 0x2a0254cc9891531 0xfec2d14a818bfa 0x1c4e53687128b47 0x7b2556c70d0de9))) (q (q (w 0x7b2557c1bf0386 0x2a543704ab182ea 0x2a562fe84c104e6 0x62c2608a5914fd) (w 0xada559c495028a 0x62c2834ab5843a 0x2ae639c86f0956f 0x120c3e84abb8cbe)) (q (w 0xa5c3c34abd92fe 0x2b0615182f8957f 0x1542561c6210569 0x29b43784ac589d2) (w 0x20e4241883e94db 0x261c23f8982958f 0x2b2651d83930106 0x20fa565c14504e5))))))) (q (q (q (q (q (q (w 0x3e4566c83d08fe 0xf044794acf81f6 0x2b4e0f9855695a3 0x2b5645e847f1159) (w 0x2b5e45f847f115d 0x2b6645e8483110d 0x294414b84830f09 0x1cc43504adb94f6)) (q (w 0xc3c1e886a18cfe 0x1a46398869095bb 0x27ba56fc57f1121 0x2a8a570c083010e) (w 0x4ec13b4aa38bf2 0x2b9628c85ec95c7 0x45a573c211050d 0xff405c4ae98062))) (q (q (w 0x1302575c0af04ae 0x1bc436f85090736 0x193c32886190c36 0x17f424a818b03be) (w 0x186639486de8737 0x58236fc90d0981 0xce41d446f19266 0x24ce49c85b08e53)) (q (w 0x24e601880350849 0xe8a576c3f90641 0x28742b34aef806a 0x287613c84950cce) (w 0x2bc601880350845 0x1a5a579c7130acd 0x3ec08b4697924a 0x12f427f854c924b)))) (q (q (q (w 0x5f427b4af583ae 0x109257bc5510aaa 0x242c0eb4af98676 0xc8257ec27715f7) (w 0x291c2d94aff869e 0x289c35c4a478ac2 0x289e28b8a4a8d73 0x1692580c2110515)) (q (w 0x2c0e2df85c504b2 0x15fc582c4350b65 0x2c260df81e8960f 0x179c268857d0b7d) (w 0x17e438287350a9a 0x19443708af49617 0x188c30d861d0e0a 0x9dc32e86610cc6))) (q (q (w 0x17f42fc829709a6 0xdac1d1461b828a 0x170c0bf84f48c3b 0x4541d346238b7e) (w 0x198655685068cbb 0xea2370c3050741 0x5dc0b04af5810e 0x2c3e378828a961b)) (q (w 0x1de63c187790031 0xc3c0028a3d0cfd 0x2cc01e80390cff 0x2ce07180e5016a) (w 0x2d6109821b147d 0x2c0a095c12b0031 0x22c23c1c5bf0966 0x13442e04a3d8766))))) (q (q (q (q (w 0x22d2589c28d1623 0x22b445888af0c36 0x1ea258ac8030f12 0x9e258bc89301e6) (w 0x11bc2f64afb95f6 0x127258cc5f90a32 0x120c45f449d895a 0x120c4024b1b9112)) (q (w 0xd3c1a04b1d8ffe 0x11ec18d847c963f 0x11f602c83a888f7 0x19121b8c3710741) (w 0x89c1434b21853e 0x19163228b211647 0x1cfe2ff873f0b65 0x249c2484b218afe))) (q (q (w 0x2c9e4e58742964b 0x11ac594c5ff08a6 0x392595c47f0c0a 0x19fa596c03b0536) (w 0x14fa1acc35906be 0x8342a9435f871e 0x2cbe28c85028a7f 0x282a598c4e70aad)) (q (w 0x71c1af4b3383e6 0x1af259ac5570aa2 0x142422986f50e1a 0xc82386c35d0deb) (w 0x2cde4ff85530a6e 0x2ce62eb85d107cd 0x7c259dc3390849 0x1644a14ab19562)))) (q (q (q (w 0x11544ba84909287 0x185433d8694967b 0x1aba34ac00506ca 0x1d5230fc2750c3e) (w 0x24742484b3f8762 0x13ac26546ab8d56 0x10f4248491d82a6 0x2d0e0ba81609683)) (q (w 0x1d262ff87490d5d 0x2c923a1c7430bfd 0x1ce43a14b4588e6 0x2d262f38b478e6e) (w 0xc3a5a5c46b1649 0x1b2424846898d12 0xe9239bc7370e72 0x1f408b4b4d80fa))) (q (q (w 0x1abe36886ae969f 0xaec5a8c6210e95 0x2a3c2f64b538bfe 0x199e33e866696ab) (w 0x2d5e2ff82750e96 0x26425acc0c3052e 0x10823e0c7fd0f82 0x1ffa4c8c41f0066)) (q (w 0xb5c15b4b5b864e 0x2d7e10682f896bb 0x107a5b0c66704f1 0x107a5b1c9910686) (w 0x2a2c1a24b65884e 0xc40b043458742 0x1d525b3c285050e 0x134c25d4b698782)))))) (q (q (q (q (q (w 0x1b2c4cc841096d7 0x132c0bb85c496db 0x54c2654b6f89de 0xc3a5b9c4ef16e3) (w 0xd41a046838d06 0x133a5bac4c90996 0x16fa4a0c4c91282 0xda41a24b7789ce)) (q (w 0x2dee0bc84f496f3 0xc3a5bec25f015d 0x1d1c2ff46878d0e 0x13040b684e48e8f) (w 0x1a841874b7f8976 0x1afe36886be8d43 0x1fe25a8cb510bfd 0x2d4415b4b8185d6))) (q (q (w 0x2e0e16682f896a3 0x2c9e2ff8b2708a9 0xce420f4b8581e6 0x2a3e54785ea970f) (w 0x12f25c4c4e70aa1 0xa942e14b8b8276 0x127e185849e971b 0x8ea24ec1270939)) (q (w 0x4840ae423b824a 0x596090816482bb 0x16921f1c30907c5 0x49c25045a58966) (w 0xd0618283408943 0xf9a11cc1250471 0x48c0d143e78612 0x69609181a48347)))) (q (q (q (w 0x69a0d4c1230351 0xc241f041a78246 0xf9618483e487c3 0x8f20b1c12102c5) (w 0x12bc4ae423d824a 0xd0e182834292bb 0x8da2d0c4b30b41 0x49411a4237824a)) (q (w 0x169e25985a6846b 0xde20d5c1230355 0xc1c1bb4379860e 0x13d625784f486ef) (w 0x150227cc4af09f1 0x12c429d45418962 0x14f6258853c8a77 0x259227bc4af09ed))) (q (q (w 0x4944fb4965824a 0x2b8603e8ae093ef 0x29aa2d1c4b30b45 0xc1458f4a6b8246) (w 0x2ce61848b38963f 0x1382490c6071241 0x12ac2c744e1894e 0xd9617f83648b1f)) (q (w 0x138a1b1c2ff06c5 0x129c27244e3894e 0x1646255859089cb 0x88a2c6c4ab0b19) (w 0x12a42954223823a 0x149e25485268a57 0xf4a1e8c30107a1 0x46c0c843d38602))))) (q (q (q (q (w 0x52e08c814a8323 0xcb2197c2fd065d 0x47c24c432d85fa 0x125e08f84968933) (w 0xd5224dc11f0935 0x182452143558666 0x258e30389629487 0x19125c7cabf1145)) (q (w 0xbfc34a4645802a 0x279e00989e68d2b 0x29024e3c2eb138d 0xbfc1ac4a418236) (w 0x2e4623f8b4a86b3 0x1259ec47f1679 0x185400246138c26 0x1630880048c2b))) (q (q (w 0x4a2308c63b0251 0x18fc094463b8c7a 0x18fe32081288c7b 0x6ea094c6430251) (w 0x19e417841bb8c96 0x1906340830e85e3 0x122a187c685061d 0x1d2c2ff448b8d8a)) (q (w 0x18d639c86348bff 0x18da318c6d10c61 0x19f431946378da2 0x18e633e86388c67) (w 0x1a2a321c7310da9 0x1cc4324464b8e62 0xbc639882f08c93 0x190231dc7330c75)))) (q (q (q (w 0x1c8431e46418e66 0x19e639086828c7b 0x18fa002c7030009 0x1c0c187463f8e06) (w 0x18be361862e861f 0x184a33ec6c30d49 0x1b0c34346138d86 0x189633d86248d03)) (q (w 0x1852313c67b0c4d 0x48400c46158cf6 0x4be09780188243 0x62093c1270031) (w 0x49400c41238246 0x4b60968018824b 0x6233dc7cb0031 0x1f8c00c46838fbe))) (q (q (w 0x1a1e3f780188d0b 0x62345c7eb0031 0x1fcc00c46a58f36 0x1b163f380188d87) (w 0x4e200cc7530031 0x4409c400b8016 0x5600a81388023 0x126209cc7cd0271)) (q (w 0xc0c24b44998606 0x126e181849a892f 0x125a24cc4a50931 0x129424d4497894a) (w 0x1b46185849c8937 0x2572250c4ad0941 0xc2c09346d582f2 0xbee17d867a824f)))))))) (q (q (q (q (q (q (q (w 0x4e233dc8610d05 0x26244c6413990c6 0x1a1643386848d07 0x1a2a343c8730d0d) (w 0x1e94352468b90de 0x1b0e43b86c28d4b 0x62362c86b0d89 0xbb450740198eba)) (q (w 0x1c8600389e68e07 0x1a02398c6051721 0x52215c4330856 0x272c34c443384c2) (w 0x4c427b85568e67 0x1fda39cca31038e 0x2d723a5c2eb054a 0x3543fb475381e6))) (q (q (w 0x2c092475d85d6 0x272c3a1479b8022 0x1f2e1ae8b288f4b 0x136626c84db1259) (w 0xa1c14280d11685 0x240538b0e8f9b 0x1f8e20c82868fbf 0x104232dc6130cb5)) (q (w 0xd123f3c5b31336 0x273422c47eb86ce 0xe8402a83788fdf 0x71c51847f3874e) (w 0x1d1a430c5510aae 0x203c5978863955a 0xd5c1d24867901a 0x17b44bd845690d7)))) (q (q (q (w 0x21ce16b846f01e6 0xf8a4aec3c31675 0x14c0d34989814e 0x266e52d85e8931b) (w 0x4400a800b13dd 0x283e004810293cf 0xa1a52dc7a508ad 0x2d761188b298196)) (q (w 0x139c59a4b91854a 0x24f6108893c9727 0x2e0a5cac519101d 0xcfc2124b97851a) (w 0x2e6e4d185ea9733 0x114a5cec3cf06b1 0x268c36e47338e66 0x25ee4bd8454973f))) (q (q (w 0x1b8a3f3c0c30fcd 0xc9c25d84530d7e 0xaac4f34ba186ba 0x17aa5d1c8090552) (w 0x25ee16b80f312f6 0x1d0a5d2c5d90ff1 0x2e9e16b8b9b9736 0x114c2b084fd0bcd)) (q (w 0x1d743fc4ba99346 0x2eae34e839c8ebb 0xe9a3a5c74b0ff1 0x2eb602a800713c2) (w 0x17ac3a9855f08a9 0x1cd44bc89cb175f 0x3cc16b89230e86 0x2ece29885549763))))) (q (q (q (q (w 0x27ba5dac55f0bd5 0x10425dbc0d10196 0xb40904bb98186 0x1f9e14b87e69777) (w 0x1baa393c7270b65 0x29142b046eb8d02 0x149c34086fe977b 0x2f0655686ac977f)) (q (w 0xc9c24a840f0a06 0x27ba5e1c3cb06ba 0x8c51f4bc580aa 0x25ee237897a978f) (w 0x24b25e4c57f1029 0x1082291c5250a46 0x14c42a94bcb8786 0xa342be85c2979b))) (q (q (w 0x2f4613f8420979f 0x2ebe23780f3175d 0x10923efc0ad0fbd 0xbc2124bd38646) (w 0x279e40489e697ab 0x132a1e9c6a107a5 0x5cc27046a18276 0x2f5e249856689c3)) (q (w 0x179a380c6170e01 0x29c1f34bd98a32 0xcdc5edc423083e 0x17ac0db852697bb) (w 0x1bf42934bdf8bce 0xcdc27484c88a4f 0x2f8e21e877a97c3 0x13445274be59026)))) (q (q (q (w 0x2f965f28b24949f 0x13225f3c46d0f39 0x9242c74337866e 0x200a2c7c5af0b6a) (w 0xc8c2644be98b9a 0x2fb61c6837697d7 0x16ca5f7c5cd1029 0x1e72270c5af09c2)) (q (w 0x35c5cc4bf188e6 0xe241bf85029733 0xe2618684e086ff 0x2f7a39bc7370bd5) (w 0x2f625efc6810dfe 0xd442654bd98afe 0x2db42484bf3899e 0x2fd6054828696db))) (q (q (w 0x2f725fbc327081d 0x134450b4bdd862e 0x21825fdc1f317f3 0x20125fec31509d2) (w 0x173c3fc4bff967e 0x300e11782849803 0xbe2602c1f3142d 0x2f3c2f54c07854a)) (q (w 0x302e4b485ec9813 0x132c264803502b9 0xa24127823a981b 0x3440ad8c0f8516) (w 0x108406689ee9823 0x14bc2a84c139322 0x305e2788320982b 0x306622384450641)))))) (q (q (q (q (q (w 0xcda60dc4ed0991 0xd3c5ba433789da 0x13c458144ed8992 0x16942e14c1d862e) (w 0x30341ea8bd0983f 0x2c0c5ba85c50996 0x2f462738c1d16de 0x30862ce82a10b81)) (q (w 0x64630886490321 0x19263a287150ac1 0x12fa611c22d0515 0xa842e14c2589a2) (w 0x30a612e85a4984f 0x17125d8cbb10f39 0x4cc2d24c2b854e 0xf1c5ce4c2d89ea))) (q (q (w 0x12444ba8456973b 0x2fde1e58bf6985f 0x248c36384911009 0x2fda619c4271863) (w 0x165c61347498e92 0x30d65b78c0c984f 0x1bda61bc53713cd 0x24bc25d4c398d9e)) (q (w 0x30f617082f89877 0x108a61fc22f16cd 0xda41d04c4181aa 0x24ee1ab893a9887) (w 0x114a5d7c2d7175d 0x1a9c35b840f1276 0x31162be85c09277 0xd12623c3390991)))) (q (q (q (w 0xcba624c3a1069e 0x185434a868f061a 0x1154013804b0126 0xc36208840f08a6) (w 0x1a3e22983c31825 0x202c34ac4950975 0xe8449f8c138646 0x1a5619186949897)) (q (w 0xf0c5c38c13083d 0x312c1ab8b2b1827 0x17645d887f8989b 0x1ffc6268bb1901a) (w 0x1d1430c84d117fe 0x167c2e14c4d9022 0x82c5d189e7189f 0xcec48d842298a3))) (q (q (w 0x313662688149237 0x154440785191761 0x248c39a85e70a2e 0x31342df857d1022) (w 0x166c3114bb1902a 0xd5c6098452989b 0x6b430b4c139896 0x1354153868913ce)) (q (w 0x85c10e880f0fee 0x173c2f787f90aa2 0x13443df87fb100e 0x5b41e3837b0b3a) (w 0x13042b085630642 0x2f6c24a83230662 0x311c2be859b1016 0x304c26885bf0b8a))))) (q (q (q (q (w 0x1ff42e5880d0942 0x11445ff87ff1012 0x18644a786bf1762 0x5b640887450e2a) (w 0x20125d8c3171899 0xd920b6cc3302da 0x5821b2c9af0d22 0x1dea348c4f309ce)) (q (w 0x2004609cb250862 0xe820b6c80502da 0xdc43ff4c4d86e6 0xd9c625437197fe) (w 0x1d1419084d10c32 0x20342508337188e 0x2e1c19c83d506e2 0x204440487fd1002))) (q (q (w 0x2ee219bcbff0ffe 0x304c19b43718862 0x5b44018c33100a 0x179c4308b94866f) (w 0x16fc581857d0636 0x2e5640a880d1012 0x145c1908c510aa9 0x219c2818c1d09e6)) (q (w 0xc8c1d0835706ce 0x20545ca84d10976 0x2ffc3ff88090ffa 0x18644918735092a) (w 0x20343a18ab90e8a 0x202c2eb85cd1022 0x30cc0b683371006 0x246c5e283a682db)))) (q (q (q (w 0xcba19bc339127e 0xcbe208840f004e 0xce419b80a70845 0x28045924337970e) (w 0xc361e5830c90cf 0x28062f3838517bd 0x2e5618b833117b5 0x12425dcc91b13dd)) (q (w 0x1904346491f923e 0x5b45f288048d1b 0x2f1618b847882db 0x50626d81410979) (w 0xa2226dc3cb1275 0xc8c25d493b82c2 0x2f96016815c97bf 0xbe426881f30a99))) (q (q (w 0x1c742c64c138b82 0x1b41d3458d8d02 0x314e1c58aec98a3 0xfbe12583ef0b19) (w 0xeec2f685e7076a 0x315e1ba83a498ab 0x31661ef80cf0841 0xfbe2f683ef0bcd)) (q (w 0x315262dc5d102d9 0x203428c89230e6a 0x1fec403881518b6 0x203c0b6855b100a) (w 0x2f8c0b685c91862 0x15425f1c8051862 0xdac5a64c55871a 0x316e3638490969b))))))) (q (q (q (q (q (q (w 0x311a62ec3f50891 0x139c5bb8b870ade 0x170c13e857a8adf 0x317e1eb85950842) (w 0x21825dccb4d1771 0x279a630c32109e2 0xf7c2104c63841a 0x2de618a8b7898cb)) (q (w 0x21842cb817b186d 0x2ddc2e285510aae 0x174c1bc4c3789ce 0x318418b8345175a) (w 0x27bc5a68c60975b 0x12744048c5918be 0x204c2e8856f0ffa 0x2ffc3ff84271236))) (q (q (w 0xf7c27e890898bf 0x200c5a68bb90d1e 0x145c2a884d10ba6 0x1fec403834b07de) (w 0x1afc49187350ab6 0x202c3a28619129e 0x109c2e8880d0ade 0xdec5ff87ff1026)) (q (w 0x1754052896489fb 0x165421085c30af6 0x317c27e8c6107ae 0x174424e88151012) (w 0x204c213856f0ffa 0x23a27ecbff0ffe 0x18540328021003a 0x1fe407b80f30eaa)))) (q (q (q (w 0x18943df87fb0baa 0x100c26881f3097e 0x115c2a88555079a 0xd5c1c6852108a6) (w 0xd1434483ef1006 0x1ff418a837b0fd6 0x10b42ad87fb100e 0x2eb440588010852)) (q (w 0x18a439a86bf0c32 0x30dc491894f0e8a 0x20243fe85d1101a 0x204c21384fd102a) (w 0x20146188bff0ffe 0x5b42e48be302da 0x17b416b879c803b 0x16a44048af70a2e))) (q (q (w 0xc5419887f280cb 0x248c39a80650853 0x17542e985d10ff2 0x1965ff87ff066e) (w 0x205219bc38d0e71 0x94411a406580ca 0x15be2d4886689fb 0x2bda312cc5510c1)) (q (w 0xd444304337866e 0xc542e985d10fe6 0x30cc032856e8c53 0x745f1816d100a) (w 0x1962968554803b 0x760b685c90039 0xc320b6c9350b69 0x124436386a70d6e))))) (q (q (q (q (w 0x15be340871c861b 0x118a347c4e7188d 0x203a39cc425073e 0x2fc440a47eb8782) (w 0xf9a433c805003a 0x29c5c3490987ea 0x2cea4b2c3390846 0x200a5a6c0ab0146)) (q (w 0x7600e880517ce 0x2eb626483531281 0x725dcc6af0e2d 0x306a00ec8670b9a) (w 0x5d40ae48678666 0x2f9e1c683a097c7 0x104219ac335074d 0xf2c2074bf18796))) (q (q (w 0x12ec527850297ff 0x15fc1e587e6949f 0x28ae4918a2a8fcf 0x306e22989cd0829) (w 0x204a618c9770571 0x8441424c33886a 0xbd42db85f6986f 0xbe262ac5550aa2)) (q (w 0x17cc5d185c10a9e 0x170a2f7c5ef0a6a 0x16742e34c5f8b3a 0x14d41068ba313ce) (w 0x1ffa2e3c5510aae 0x319e4028b3f967e 0x2e8c4f3859d0b81 0x1aa2634c20b041a)))) (q (q (q (w 0x82c6314bbd977a 0x31ae31082b898c7 0x164262ac5ef18a9 0xef42b1830f0e36) (w 0x1fdc22a821d078e 0x3cc14486bf148a 0x58420d86e30dba 0xe846248c4b0f3a)) (q (w 0x12541bd838b1516 0x1d544058321047e 0x134427384f113ce 0x15440be82f70416) (w 0x17bc40887f90aaa 0x172c40685c90b9e 0x1ff462a846507f2 0x200c3fd88071012))) (q (q (w 0x181440a86091026 0x279a38dc60b101e 0x15541058ba318be 0x171e2e385ef09e6) (w 0x204c40788150e36 0x74304860b0c0a 0x2fba2f7c80518ce 0x762f7801d0c0a)) (q (w 0x20122f7c4e70991 0x174c581401d803a 0x2a2e15585c48e37 0xbe238ec6130e39) (w 0x31561668bef83e6 0x1242636cb69101d 0x31be2398c0b9816 0x1692638cc6d1009)))))) (q (q (q (q (q (w 0x31d62e08c7387f6 0x8ea63bc25d0b81 0x31e614282890196 0x83a39bc4730e6d) (w 0x88a63dc133026a 0x15842b183c904ca 0x184436c8659092e 0x137c26e85230c2e)) (q (w 0x248416d82d905ae 0x2f642f385b30b5e 0x1d042fd857f0bd6 0x246436489a30d8e) (w 0x3cc22a46598d96 0xc4053812098fb 0x32061d8881c98ff 0x1d5a641c3c11045))) (q (q (w 0xecc3ab4c858782 0x32261d88822990f 0x1d5a645c3c11059 0x3236411896d0762) (w 0x323e418843d0ef9 0xea2648c2d70bd9 0x137c2914c9388ba 0x321441644dd89ba)) (q (w 0x443e24c859046 0x158264ac827002a 0x7945f14c978afe 0x8240f54be3805a) (w 0x326e2368b3c9933 0x7b264ac00b1929 0x58c0f84c9d8406 0xf2c4e74c9f9562)))) (q (q (q (w 0x29ac0f849cf97fe 0x6a40f54ca183de 0x329628685549947 0x1c944d18a150bcd) (w 0x32a604383a6994f 0x2622644cc890ead 0x154c416498987ea 0xf2c3f78bf69957)) (q (w 0x11644e6840e8fdf 0x3f407c87c4939b 0x112c18b844c995b 0x11362b7858e8897) (w 0x12fa2b7c8271929 0x58a2c7c5b51252 0x320c3ab492982f2 0x32560a781ea9907))) (q (q (w 0x32be17082df0add 0x2c9262dc4db18b5 0x3cc3814cb18c0a 0x321e643882c9967) (w 0x7c265ac2090aa9 0x1cd45424cb78276 0x7140334cb98cd6 0x188a65dc5550722)) (q (w 0x1582616cb03185a 0x94c11c4cbd94aa 0x15845148276997f 0x16fc2e2857d051a) (w 0x107c63f84229453 0x330e2ed883e9983 0x1eb2662c2030aa9 0x195c0ed4cc785ae))))) (q (q (q (q (w 0x1d941d9898a9993 0x2302666c1d11997 0xc841c78ccd196a 0x217407d846307f2) (w 0x1094210834f1176 0x1ec55e83dd019a 0x74434180871476 0x175c1bb4ccd8102)) (q (w 0xd0c5c4844e999f 0xd3c667838d0636 0xf740668421084a 0x7443418081157a) (w 0x333403d80871476 0x7444c58765152e 0x249606689248d07 0x404650845d1271))) (q (q (w 0xdb455e80d3022e 0x28ec54c892506de 0xdbe2eb8ca086db 0x3fc55e81011272) (w 0x1a0c54c8a3b124a 0x29f2666ca3b08be 0x28ec2e68ccf998e 0x334e1048a9699a3)) (q (w 0x25e415a818103da 0x335634185fd0cbe 0x9e409d8cd303dd 0x220434185fd19aa) (w 0x2a6406a8a790176 0x174c53b821d0eca 0x2a6406a8a791476 0x45c51d85cd199e)))) (q (q (q (w 0x28ec6618683199a 0x333e1b98a88999b 0x24242114cd392fe 0x335e19d8af919ab) (w 0x26cc66cc9d1193d 0x74406a80d3019a 0x255c341883f199a 0x25fc2ea8cd69367)) (q (w 0x26cc08b8acf01fa 0x20fc666868312ae 0x336e05281249367 0x26ce41f85db1365) (w 0x3282669ccd31999 0xcc0188af51536 0x6a266ec00701a6 0x328464f81630262))) (q (q (w 0x1a0c1d38ccc99bf 0xb5c52f826099c3 0xbdc10087ad002a 0x141c0c081ed05ea) (w 0x268c43088c10a32 0x9e4331865f155a 0x174c46388c3043a 0x53c67084c50b9a)) (q (w 0x22fc650813b19be 0x17e41ab8a9b06ce 0x3c05d88bb0bfa 0x208c04d80a5019a) (w 0xabc66e8cd30196 0x2a243418ccd1366 0xabc1b74a9b999a 0xd42308af486df))))))))) (q (q (q (q (q (q (q (q (w 0x3ec4bf846186de 0x1a0c54d811701fe 0x337a54dc9b3199a 0x45a669cc9f00ae) (w 0x1a0c6668ce19286 0x3396152844e99c7 0xe941bc8ce78636 0x2a405582870842)) (q (w 0xce4198812119a6 0x333442e83a70676 0x2a6c4ab89b3055e 0x33344a18683022e) (w 0x3282669c683022e 0x334c674c1f100ae 0x1a0c08b89b3055e 0x327c17b828699a7))) (q (q (w 0x21740908b4d0152 0x45c54d8957199a 0x33ae34181ed19c6 0x334c67585130749) (w 0x333454d89571436 0xbdc2194ceb8d06 0x1f742be820505ea 0x208c2e885cb1186)) (q (w 0x2a404e81bd0516 0x33ac4bf81ef03e2 0x45c6698ce31436 0x255c66686831176) (w 0x16c544409d9536 0x255c066897f03e2 0xabc04e8cdd1536 0x10ce3418ccd1366)))) (q (q (q (w 0x22fc2e48b191329 0x7b410485d11182 0x25e44d182b90302 0x87446186830bfa) (w 0x10cc09d80bb138e 0x26cc45387ad01e6 0x255c04e80d51046 0x78466c47dd9536)) (q (w 0x269420d8af49633 0x2c640f6819500b6 0x197c13b828d14a2 0x271c10e88c30fba) (w 0x3374066897f0bfa 0x3cc3418ccd055e 0x10cc09d87ad114e 0x2a6c4ab80d51046))) (q (q (w 0x1f764d9809d0176 0x25e453f818119b1 0x230c10e82790cbe 0x1f7416b88c70b92) (w 0xabc66e80bb0bfa 0x3544118683199a 0x10cc09d8957013a 0x2a6c45387ad01e6)) (q (w 0xd3c1a1409d9366 0x1a0e21284210867 0x22043eec3b30ec9 0x28fa53fc8c11367) (w 0x117c49c41af835e 0x40441c800706de 0x120443e80d3022e 0x2742418a3b0102))))) (q (q (q (q (w 0x7bc1048a9c86df 0x2a8254dc09d0906 0x2a7604e84830412 0x29ec58cc4e714b9) (w 0x2a141e0857f1116 0x60415a866b0e6a 0x1e9c16b8a9d03d6 0xd3c1a185cd14fa)) (q (w 0x1d7c1ee84250842 0x2a6c03d8115157a 0x120c43e85fd043a 0xdbc51d809d0902) (w 0x176c41c4a9b94ee 0x28ec04e84831536 0x2af254dca3b0ba6 0x2a7651d80ff01f6))) (q (q (w 0x13141e085571115 0x7941a7875f0686 0xf7449284250842 0x120c43e8121019a) (w 0x2aac51d809d0902 0x281255ec36f1536 0x28162fc8a7b15b6 0xe3c5c989290aa1)) (q (w 0x281460c836d08c6 0x87413c89970e46 0x22142fe85d314ee 0x4ec1318aab1476) (w 0x109c2ef80bb1536 0x1204241887d0832 0x2af403d8117013a 0x28121b6c36f153a)))) (q (q (q (w 0x2d8a502ca7b087a 0xf54430841f098a 0x2e4e5558a3b0642 0xc6c38d84e71251) (w 0x1c8c5028c1d1726 0x29dc10e8279132e 0x22142fe836d0ba6 0x2a6c09d82631476)) (q (w 0x1ec08b87850176 0x21f41b78a9d157a 0x27424188390902 0x120c3af8aa10bbe) (w 0x1734448436d813a 0x2742418a3b06da 0x28ec2ed8a3b0bae 0xfe41bb846286db))) (q (q (w 0x132c2de844f0636 0xd3c1a181570512 0x26dc1ee84250842 0x35408b807b0102) (w 0x120c43e836d14f2 0x174c250809d0902 0xdbe5558a3b0bae 0x44c54e81551941)) (q (w 0x176c1b68a7901fe 0xa221b6ca3b0bae 0xdb41b7471b82ae 0x344667896a86db) (w 0x27424080d50196 0xdbe1b68087022e 0x7b254dcccf06d9 0x2b940c0889f0412)))))) (q (q (q (q (q (w 0x197c4bc89a3056a 0x87416b813b04f2 0x175c4d88ca1113a 0x173445284730bb6) (w 0x17f42fc88a10f52 0x2a6c1b7881f0176 0x12041b68087022e 0x7c21b7c5d3013a)) (q (w 0x2bd255ec1230242 0x2af25c9c305060e 0x21c54d836f124a 0x45c519836d1726) (w 0x26c21b7c36d010e 0x2e4c07d8abd08c2 0x21c1b7810101fe 0x117457a446186da))) (q (q (w 0x3374230833b15f2 0x40407f80fb157a 0xdb45c9808706de 0x11760438a1a86df) (w 0x337c1bc8ce7050d 0x7b2230c3310a26 0x10842308c9f0c8a 0x2d3405480ab084a)) (q (w 0x45c4dc80590fb2 0x1204449845d010e 0x27423f836f1156 0x19161b68a8906da) (w 0x16c0b1833915e9 0x21c0f781ed02ee 0xce402d8c9e9537 0x1f6457ac3a7074a)))) (q (q (q (w 0x117432280d5019a 0xdb404384811126 0x27604e847f06de 0xdb606980cd0fb1) (w 0x1324267817902b9 0x19160c588be86df 0x230c666c5d1117d 0x12846218320999f)) (q (w 0x336648988c099a7 0xcec57c83f50845 0x278e4f1832099bb 0x299a57ec5fd15f9) (w 0x191441f4a6781fe 0x337e2ed85d70c8b 0x51445e833f099d 0xa2c53c4ce38276))) (q (q (w 0xad2673c211043a 0x33ae0ed866d8cda 0x1702676c339099d 0xb5c4be4cef89ea) (w 0xce41b74cf18b9a 0x12542eb86c499e7 0xadc338892f0982 0x1302678c5fd19e2)) (q (w 0x8746784cf594b2 0x324c2124cf1828a 0xce467886849927 0x174c3438c930646) (w 0x1a943e489b70f8a 0x40407f80fb0f82 0x8ec14347c181d2 0x303c0b0813302ee))))) (q (q (q (q (w 0x33c666a84249927 0x26a267bc1fd0ec5 0x27408887c11286 0x33ee04e88fe99f3) (w 0x32cc23782d716a9 0x4fc51f4b558bf2 0xb5c5474cfd828e 0x2654501857d1966)) (q (w 0x127446185c90af6 0x2b542fc84fb1566 0x1eb4453809d100a 0x43406d8272951f) (w 0x19bc31b89730f16 0x8743a989c70ce6 0x11bc16b85d11186 0x51445380e90bfa))) (q (q (w 0x231a4e3c09d100a 0x2a3c45f89c70b96 0x26fc07487ad1046 0xc8c04e8b0f15aa) (w 0x22ba4e3c111084a 0x5cc4964a8f8b96 0xfcc1c381b9069a 0x9cc2f585ed049a)) (q (w 0x1cd425f810d021e 0x19ac497863712e6 0xadc33886730cde 0xb5c2e888b3043a) (w 0x22bc547899508e6 0x22a407485fd0bf2 0x200c0a288570fae 0x1c0a0dcc09d08fe)))) (q (q (q (w 0x15f42e489951972 0x2acc24e88b30af6 0x1eac41081b909f6 0xc8c4e3847f1006) (w 0x2ac56a8b0f084a 0x33e45a68acf0152 0x26fc074809d0f82 0x15920dcca1b0222)) (q (w 0x175441f424d843a 0x174445f851916aa 0x24ca1c3c09d100a 0x231452889130afe) (w 0x333a24ec5fd0bf2 0x12d4462849d0c36 0x274402814519f6 0x106c30e8c18893b))) (q (q (w 0x106c1ab83a28c3b 0x146424a8b0b165e 0xe8c62b88be8747 0x265c55683871186) (w 0x12743d68cfb0cc6 0x2ec06a88230f16 0x7740388a408f83 0xe8a499c5fd03ae)) (q (w 0x24cc327864d1572 0x87c41f85d9117e 0x33ec45c885b043a 0x127404e8805028a) (w 0x2ec06a88230f16 0x127620d83a68747 0x1d941d183871185 0x9dc13c8293051e))))))) (q (q (q (q (q (q (w 0x208c3c581450f82 0x33406a80d31352 0x27440285fd0176 0x280c08b88a70f5a) (w 0x45a1c3c8c70372 0x266c2a643a38372 0x17142e184d10afa 0x185c16d8525093a)) (q (w 0xe8c3c58293051e 0x22e42fc828d14a2 0x122c4638cfb0fb6 0x122e200839308a2) (w 0x45c05d8cdf15f9 0x20140dc81450916 0xe1c3d68cfb013a 0xe1e0dc895b1046))) (q (q (w 0x287a245c9fb11b5 0xcb2292c38708fe 0x1c4326c2fd0d1a 0x62c2ed87588d1b) (w 0x90410f8bc68f83 0x9dc26081f703f6 0x1b740eb81df04f2 0x141455c864f0cbe)) (q (w 0x14643b884950f82 0x175c021876d0ba6 0x1d6c3b387510032 0xf043aa85fd028a) (w 0x34c06680bb013a 0x14940dc8117070e 0x334307897c83ef 0x14940dc811701a6)))) (q (q (q (w 0x183c3e241f783ee 0x11fc41080cd01a6 0x6e44ad81f7070e 0x20820fbc1b9022e) (w 0x208c23f81fb8b9a 0xe1e0fb81b912b6 0x7da292ca450ac9 0x186c46247c18b9a)) (q (w 0x33dc58a461b99f6 0x150c04e861b08fe 0x187230dc4fb096a 0x195c0eb461d8026) (w 0x1d9423f87629267 0x17245ca89e29337 0x150c30d861d1762 0x7dc4c98013096a))) (q (q (w 0xe1e3e083870176 0x7dc1c385cb15ad 0x11fc3c443878f82 0x11fc401461b8f16) (w 0x186c1c3861d900a 0x26a21c3c09d0f82 0x33406983870b9a 0x87413941f783ee)) (q (w 0x6e40fb8116870f 0x12bc62388ca83ef 0xdcc09347c1895a 0x271e19c872906de) (w 0x256c4e3860f0d09 0x45c49280d3013a 0x208250fc1b903ee 0x1872547c82308fe))))) (q (q (q (q (w 0x274456a461d813a 0xe9a0fbc1f7143e 0x11fc4584a1f882e 0x11fc4594acf9182) (w 0x11fc45a4afd9186 0xcc44f14b0b94a2 0x141a4f1c013074e 0x2b5c0c581d7144e)) (q (w 0x17f41d2835706ea 0x129451f4a278c3a 0x2ae45134b158606 0x12fc37286dd0cae) (w 0xc8c19c8ad5028a 0x18740dc895b151e 0x3344d481f7159e 0xe9c26883a301a6))) (q (q (w 0x2d561058c3c944f 0x13cc2e1859f0022 0x9dc14682971616 0x125425e892f0cc6) (w 0x2bf46798ad5028a 0x17642ea8ad70942 0x17f42688a27159a 0x6e44ad8a8f013a)) (q (w 0x4c30d80bb0c3a 0x34c06689a913c6 0x264c0fb8acf0746 0xa5c2e28b0a944f) (w 0x11fc4624b0b851a 0x17244304bc7916a 0x32e656b849515fa 0x24bc2608ccf98ae)))) (q (q (q (w 0xc8c0a282770cc6 0xfdc5c3841f15aa 0xc6c05d861d0bfa 0x2b3c06689a913c6) (w 0x289c585899303ee 0x2a3c1d180d30c36 0x265267cc1b912b6 0x17442e58afd0afe)) (q (w 0x34061ab850899ff 0x2b34191818b0752 0x265424a85cf0982 0x2bf4623857f15aa) (w 0x26a4009861d0942 0x2b5c1d180d3019a 0x2b5419c84cc9a07 0x341630e813b028a))) (q (q (w 0x33cc1ba83d70941 0xdd60098729170e 0xf5c57e8d030ac1 0x1304191841f0786) (w 0x16fc5e3831b1972 0x198c556892f19f2 0x341413b865f148a 0x289c58585fd0176)) (q (w 0xdd456a8a8f0c36 0x3344d4899313c6 0x7dc56783a301a6 0x2c2e04e81b912b6) (w 0x2b3410e8ccf14a5 0x17442ec8cff15fa 0x34141ba8ad51616 0x289c67c85bf178e)))))) (q (q (q (q (q (w 0x6e44ad8a8f013a 0x26a44f1831b0176 0x2b3c1d180d3019a 0xe8c24e899303ee) (w 0x87467a82b483ef 0x23e453a82d7092a 0x9e21bac8fd11de 0x125410e85091576)) (q (w 0x1f24343818b028a 0x27bc3e286c50d0a 0x174c1d2835706e6 0x34c4e385d70bb6) (w 0x256c2fe80bb019a 0x45c04e81b903ee 0x120c45d41b98372 0xd4421141f7910a))) (q (q (w 0xe6c56c43a386a6 0x12842128ce3067e 0x174c22f8b1b14ee 0x2c7455580730bae) (w 0x40441f8a9d013a 0x45c3b288811476 0x24e4607439b8372 0x1b7224ec5d308be)) (q (w 0x127453c49a99572 0x45c0808a9d0736 0x2a721cdc1b91476 0x28ec08b8101093a) (w 0x2acc56c449d8372 0x29dc2128323067e 0x175c2e9845f1636 0x3a404e8b1d1476)))) (q (q (q (w 0x20e424e8a79153a 0x45c080839b0906 0x28ec49281b91476 0x120c3c5439b8372) (w 0x51450e449d8f0a 0xbcc2e149c78bfa 0x7040e6805c93c7 0xb5c24187a6839b)) (q (w 0xdbc56c4a1d99a2 0x2c741e1841d138e 0x2c6c06980bb013a 0x87455585d70942) (w 0x174c53b85db158e 0xe6c06a8a791476 0x302413a49c78372 0x19bc33589730e6a))) (q (q (w 0x118c2328a1d056a 0x289e51d85fd0bf2 0x2a7646084831115 0xad42a6828d18a9) (w 0x199c310870504ea 0x146428386f90dde 0x13445138357153a 0x17f42fc8bd1186a)) (q (w 0x62c0fb8aab1476 0x87453e809d163a 0x331a513ca7914ee 0x25e439182b5140a) (w 0x2b6c13a865f132e 0x289a4cbc21d0bfa 0x444069836f0836 0x265c4e38aab0942))))) (q (q (q (q (w 0x2c742eb8b1b0316 0x29dc2e68a7d013a 0x28ec2ed8ac70ba6 0x2ec06a8a79093a) (w 0xad224ec1b90736 0x2ab44bc85050bca 0x9e452986630cbe 0x127456c8145092a)) (q (w 0x29dc53e821d0316 0x174c2e68ac71636 0x35453c85db0bae 0x28ec58e839b0176) (w 0x6e604e85fd0372 0x29ec1cdc5bd0ab1 0x15fc1448a9d0842 0x4ec28b85190786))) (q (q (w 0x14142b3856303e6 0x2ab438a81db03be 0xad4338866f130a 0x6e408a806d0bfa) (w 0x287404e8b1d0316 0x339c0168b0e893b 0x45404e849d0422 0x127656c84950372)) (q (w 0x29e4540821d0cd9 0x17f40c58a1d093a 0x27458e81b900da 0xbc219449d95b2) (w 0x2b1a219c4250842 0x28ec53b849d0bb6 0x175c58d449d94fa 0x45421983db093a)))) (q (q (q (w 0x303a24eca3b0372 0x77a2f2cc93005a 0x173424e466d8cda 0x14c0d5449d9476) (w 0xb401784ce8357 0x24642bf85b0932f 0x139c56d866f14f6 0x132c53c82b509a2)) (q (w 0x17f42fc8c0f19ce 0x2b1c50e8a77022a 0x15fc4e081ce938f 0xa7c1798a7b0022) (w 0x54c14382a505ee 0xad4108821d14f2 0x77c32789791346 0x3c02789c70276))) (q (q (w 0x62c0d589970112 0x2c6c53b84a1143a 0x176c2eb85d3158e 0x17f42fc85cd14fa) (w 0x6e408a89bf00da 0x7dc04e8b1d1476 0x120c3af41ab893a 0xf6c25041f78eca)) (q (w 0x26fc0178997084a 0xf041d989868907 0x6e4003800f03ee 0x2220d5c1ab153a) (w 0x6e408a85d70906 0x6ac24e809d1476 0x7de2fe8cea8357 0xad2241ccc90dc9)))))))) (q (q (q (q (q (q (q (w 0x193c4bc86a505ae 0x25f410e818b1502 0x173436287c90d0e 0x1a142eb85db0ba6) (w 0x2b244db8ae10f8a 0x1f408a806d0bfa 0x12760dc81ab0106 0x230c3b88b3515a1)) (q (w 0x12fc24a84d111ae 0x2a0432886190982 0x5140dc806d0316 0x15f458983749383) (w 0x2a1433a8273097e 0x19444d189730c32 0x8742fe85f90c9e 0x7f4517437585ae))) (q (q (w 0x1ed41ba81dd03e6 0x1db44788321071e 0x270446788ed117e 0x26fc036809d0bfa) (w 0x174c2ed81b9022a 0xdd60a284650b9a 0x7cc0fe85551091 0x1304372865703ba)) (q (w 0x212c1908495071e 0xdd442188470eb2 0x26fc03685fd028a 0x174c2ed81b9022a) (w 0x159c1de8adc86eb 0x134462586dd148a 0x16141e0880f166a 0x8741bd879d12e2)))) (q (q (q (w 0x20543aa8321092a 0x20243fc880d1022 0xdd440387fb100a 0x4544df8401013a) (w 0x176c22881b90356 0x116c23285cd0ba6 0x7dc52588e286eb 0xe3c3d982d70782)) (q (w 0x2394190818b043a 0x21143b588e111d2 0xdd43e088bd1016 0x2444df806d013a) (w 0xfe42e685d30bb6 0xcc419181130e72 0xf7421081ab084a 0xdd60dc8115093a))) (q (q (w 0x13440f984830975 0xf044168b350aaa 0xc840c58495071e 0x20ac40b882f1046) (w 0x209c3fb87571052 0x26fc036809d0bfa 0xfe42e685d30bb6 0xcc419181130e72)) (q (w 0xf7421081ab084a 0xdd40dc8115093a 0xdd4672828886eb 0x109421083f90662) (w 0x45408983dd0e72 0xdd624e81b90356 0xa941c7c44f0841 0x2745878289015a))))) (q (q (q (q (w 0x6e40d58083022a 0x1b7c540445b893a 0x116c5474483828a 0xe2c1d083230906) (w 0x4544df806d0642 0x18744c981b90356 0xfe4210438b95aa 0x45424e838b07b2)) (q (w 0x62c0d584290372 0xe2e1ba8ad70c3a 0x120c5478231161d 0x2741ef84250646) (w 0x6ac041811500da 0x1b7e56a861d0372 0x2b3c2828a071545 0x13dc2fb85570a2e))) (q (q (w 0x2b5417b82a305e6 0x168c5e38427051a 0x2b5c4c989bf1832 0x108411386df0852) (w 0x6ac0418b0f015a 0x2a3c144849d013a 0x187456a83230906 0x6e408a837500da)) (q (w 0x1ce418d845a8e73 0x1b41918483151e 0xdd42148ad50c3a 0x2bca39cc1b90356) (w 0x2c3c5478a81043a 0x1ce421283c3015a 0xe2c36f8afd0bba 0x20c08a806d013a)))) (q (q (q (w 0x2b5424e81b90356 0x2b5c30e818b055e 0x97c05c438b86ea 0x97e2bd80af07f6) (w 0xa3414b85c1178d 0x186425f84d104e6 0x514540865112e6 0x2a3a36fc61d0bfa)) (q (w 0x8442b686df0462 0x1084191861b04be 0x125457e83df084a 0x44c036818b0716) (w 0x1874368849d022a 0xdd456b8ad50372 0xe2e5f781dc84bf 0x2a54372828d0cae))) (q (q (w 0x10940a283230982 0xafc11680ad151e 0x45403685fd0422 0x2f1a36fc1b90c3a) (w 0x542f484f30afe 0x155416f82e10a2e 0x7cc0fe8acf0aae 0x195c4d182cd03ba)) (q (w 0x60437286dd0596 0x17e419184830982 0x264c089806d0bfa 0x175457e81b91336) (w 0x51436f85cf132a 0x2f9c2aa44838c3a 0x18740f981fd159e 0xcb405f82768e73)))))) (q (q (q (q (q (w 0x1704325861b051a 0x13441a48bc7135e 0x15f42bf858505fa 0x158426084bd0956) (w 0x194452289730c32 0xdec39c81dd0c9e 0x108c1e183f50642 0x2a3c0a28483084a)) (q (w 0x265424a86df161e 0x2b342ea85cf15fa 0x2b5456b842904be 0xdd44c9861d1336) (w 0x1b4200809d0bfa 0x20c1c98115137e 0x97e24e81b90356 0x1ce456789ff0641))) (q (q (w 0x264c4df81f303fa 0xfd40d5899b0c3a 0x6e408a8423084a 0x2f1c6218c1886eb) (w 0x193c522856519fe 0x51410e837503ba 0xf0c0568b0f151e 0x2742fe84250846)) (q (w 0x20c08a89bf00da 0x6ac30e8993093a 0x174457e8ad50372 0x120e2eb85d9159a) (w 0x17042d2825316f9 0x2a3c10e8273051a 0x44c2fe845b089e 0x172c24e81b9022a)))) (q (q (q (w 0x176456685d115fa 0x105c0d583310bae 0x2a3a20bc25f0906 0x16cc14682970512) (w 0x105c2228bc719fe 0x6e408a85f9084e 0x12fc26889731232 0x2b5424183230c32)) (q (w 0x105e12f85d70c36 0x2f1c10e829704e5 0xf6422d8b03151e 0x17f430d84170842) (w 0x172c24e81b9022a 0x2b342e88afd1326 0x25cc0d583310bb2 0xc8c30c84bf09a2))) (q (q (w 0x97c2eb8ad50906 0x16d42698ace882f 0x2f1c27b8557084e 0xa8c17b85a107fe) (w 0x27c056828d054a 0x2c3c144822708b6 0x11ec0a28a8f08b7 0x17e43288919082e)) (q (w 0x12740418115013a 0x172c56a861d0ba2 0x97c24183310bae 0x116a20bc1ab0372) (w 0x20c08a809d0bf2 0xcc456a85d1093a 0x11ec0d581b90906 0x116e12f85cb0bae))))) (q (q (q (q (w 0x30641398297178d 0xf6437284210cce 0x14bc2688321097e 0x7f428a8acf0aae) (w 0x2a040ee818103e6 0x1b42fe8145043a 0x18744c98115137e 0x186e30d81b91336)) (q (w 0x76c28b81810a29 0x2b3c0fe84d30a9a 0x2f1c27b870b0aae 0xa9415182f70e56) (w 0x186c547828908b6 0x45403685fd0bf2 0x2b544cd861d093a 0x2b342e88afd093e))) (q (q (w 0xcc419185d70bb2 0x6ac12f8483073e 0x334a12fc4170372 0x108c1fa85730746) (w 0x2cec26784cd0f82 0x26fc12f84b50672 0x97e0dc81ab022a 0xdd60d5833906e9)) (q (w 0x159c10e85d91599 0x98c1b784930942 0x2bf41e18339013a 0x1f40908b3b07be) (w 0x4544df81ab0106 0xdd40ee864f148a 0x17f430e825f0276 0x10a220bc1b900da)))) (q (q (q (w 0x2f1c22785b319fe 0x2a3c143828d054a 0x7743288919082e 0xfd4056842706ea) (w 0x17f42fc8b3b12ca 0x97c090813b00da 0x4544df808300fa 0xdd60dc81ab0c3a)) (q (w 0xc6c5e385a50b81 0x155c567854109a6 0x125456b85150b96 0x2b5409d84c1097e) (w 0x5d40bc8177044e 0x584098822d0346 0xc8c1188afd093e 0x2c3c0568425073e))) (q (q (w 0x48404e837502ca 0x26fc041807d04be 0x105e0dc81ab022a 0x7740fe8557159d) (w 0x5d420b86e50cae 0x266c1ba816102f2 0x1b404e85fd0c3a 0x6ac041825f0276)) (q (w 0x5d453743758372 0x89c0988177082f 0x2cec0b28161161e 0xdd41ee85db0b9a) (w 0x1f4041825f0242 0x6e408a89bf0356 0x2744c741ab813a 0x32c4b541b98356))))))) (q (q (q (q (q (w 0x6ac553425f81a2 0x3c06c43758902 0x7f43b0445b800e 0x127612f81168907) (w 0xb5c2a0c5cd118d 0x6ac1ba89570f5a 0x6ac2e689568c37 0x6ac2e989568c3b)) (q (w 0x2ab443585068dbf 0x7dc15a806d0ce2 0x33ec0d58a990bfa 0x6e40c5861b06ea) (w 0x1b7c46141f78a32 0x175c45f81f7043a 0x187446381ab12ae 0x7de1ba882306ea))) (q (q (w 0x75c15a813b186d 0x336a30ec6570c42 0x1b7e144828501a2 0x16cc39cca350bd1) (w 0xa9446284350afe 0x6ac44a85f9051a 0x1704462486b8f16 0x17a4268857d0afe)) (q (w 0x1874387873d0a9a 0x230c463851910d6 0x174c2e68cdf117e 0x17e430d81f70bae) (w 0x6e40d589570bfa 0x26c20fbc37519f6 0x6ac4ab81f70bb6 0x227c24088c083ef)))) (q (q (q (w 0x22f21bac1f70356 0xd441d3461b828a 0x331c4d8497190c2 0x255c2e688c70bb6) (w 0x139c265498f8356 0x51452888bd1327 0x30c13c82750276 0x2174250889506ea)) (q (w 0x19bc4b985d30bae 0x176c4d8898f056a 0x255c0dc8cdf0bfa 0xfec22449958356) (w 0x139c43385c10b8a 0x266e1ba81ab1532 0x7cc4e0c13b03ad 0x145c26885530996))) (q (q (w 0x15fc21a85e90b5e 0x19bc48c8671130a 0x266a4e3c66b0e6a 0x271c4628a05854a) (w 0x230c44a83750bf2 0x217425085cd118e 0x263c15a85d30bae 0x337c2fe85db1362)) (q (w 0x208c0d589570372 0x1702503c78b132a 0x12ec46284d1054a 0x158c204857d0afe) (w 0x281c45e84950ace 0x24bc38a89951046 0x17f415a86710cde 0x337c44a85db1362))))) (q (q (q (q (w 0x230c2eb88bf0372 0x255c2e688c70ba6 0x10263c5898f0356 0x4cc20bc131082d) (w 0xa1c14280d102c2 0xbdc50a886a932b 0x231c1ba809d132a 0x208c108898f0b9a)) (q (w 0x176c4d88409043a 0x6ac4ab85d31186 0x39c01d8b14940f 0x102c06081070ac2) (w 0x1d044d180b30cea 0x1cbc39187250c66 0x21ac2d9851f0a42 0x1f6c45c885b051a))) (q (q (w 0x85c1108765117e 0x15fc204821d1046 0x271c15c80ef086a 0x2174250878b140e) (w 0x230c2e688c70bae 0x17e41ba88950ba6 0x263c2fe81b919be 0x6ac4ab85db1362)) (q (w 0x32c534403b8f5a 0xec143811501a2 0x208c1088a99118a 0x176c4d88409043a) (w 0x6ac4ab85d31186 0x8744118a07140a 0x230c2ed89b10812 0x174c2eb885d0942)))) (q (q (q (w 0x16ca01dc1ab12ae 0x39e2bf843d194e 0xa3417b82a51146 0x15fc21e8726820f) (w 0x15f462485c28813 0x1c54284856306ae 0xad4338866f155a 0x226c4ca84950422)) (q (w 0x128404e85fd1336 0x175c44e818b10aa 0x176c4d882d70372 0x1e1c3d48473020e) (w 0x174c45085cd114a 0x2a6401d848112ae 0x2762fc81ab06ea 0x24640f98a0b0b5d))) (q (w 0x19d439e873b0c3a 0x274451857f087a 0xdd42fe85f9020e 0x22740c585d31142) (w 0xb5c3c381b90bae 0x1ea423985db1362 0x173401d8481114a 0x4ec1ab12ae))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80273610948624),(14,95663820357678),(27,64987400504012844940984455),(29,786527),(50,139104396075184),(78,1499231),(89,3122240455364105195389349438561857214248787978),(90,16616688732438838669006218255830958086),(115,40046563394061266818772143070404608025),(144,873790146729820294),(145,873792345753075846),(146,873796743799586950),(147,124804368777350),(148,14905419600110310195234),(149,873791246241448070),(150,873793445264703622),(151,873797843311214726),(156,107214464712872),(160,13208413748962376736809),(165,10847144907794660253702),(174,819750800968704134),(175,1035927981531660455),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(182,38690090808160015501213752),(200,2028384577127457100133599765872650),(209,837765199746654346),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(213,1761375),(215,16616688737389691836617105506075492358),(220,778286),(221,124523344187269095199424524),(230,8744666513181148037259),(251,925791),(253,139100435464246),(273,11289668611578937106450),(282,837769598330101906),(283,1089973376620331187),(284,1089971177462849682),(285,1089973376486105234),(286,1089973376620322962),(294,13651113095329265180727),(303,963870935705796694),(376,1751934893556154414),(381,80273610948675),(390,11693295535792812055510775241630536066174116446242),(391,14794739153262386675778),(406,12027664488512367419398),(407,6937391252185562137352696987500616),(410,113812943519879),(411,623996742093032377857938645192),(416,963883583378350214),(417,1035941177416278150),(418,8486466158039662133442),(426,8892371093803075444872),(428,2028466290842674116885172300431366),(431,9298226494919463903404),(433,12175256455500821782538),(434,2150183031385254387290908018622474),(438,981902926401323098),(439,8523413684433464967302),(440,103366736668787293322403865),(442,1966175),(443,1053955576194228362),(444,1053962173263995018),(447,1630361895557636173),(451,93695994050526330485137446),(452,7627077366491404415415201427030093),(453,91280836185372636932784142),(455,9150553451042149302422),(461,9187564045974489211056),(465,128107534688406),(488,12470404365078758055954),(489,2312442308819152052944432278290450),(496,1089990970954121427),(497,981902380739747986),(498,1089988771796639890),(499,1089990970819895442),(503,4237315833064303522959802078134545244209348674),(516,2596457950851484390713204094205977),(523,9297996783847455662247),(532,1053962174002225353),(533,122408203798455938494070850),(537,8486470663288824971407),(549,16644776150),(550,4192714342501109059612010883309064809450373186),(557,117659959222411),(558,118211392954503),(560,1410059044387383643946543365179932155905448422151082295430),(573,16913244378),(574,932353984919879819),(577,963832448436019247),(581,15369437304),(587,194620672491619),(588,194621209362531),(589,194621209395299),(590,7896030706951422820438),(591,16242229475),(592,133056612294850),(620,20106703344301110340738612848971055138),(621,1022601038604063690028279857239),(622,20771641885508748347590385332159676450),(624,7627077366491404415415201427030088),(625,13282196222757367775272),(626,13282196226605859799080),(630,70126220951343373106135234),(634,1080992019110232232),(635,1117020816129196200),(636,1117024664621220008),(638,851282596369686674),(657,20771479616325677961960456857401491490),(658,1878064824006098994),(659,14610325769466728251436),(660,13429788191944845393964),(661,13429788193594314162220),(669,1135039063399416012),(670,1135039063399415980),(671,132506990739625),(672,14697857120),(695,819754099772031030),(710,2434178864865468816033824912195636),(711,316949223900487379383126261798),(712,13724936103172250435636),(720,1135043461982863540),(721,1117027414004408500),(722,1135041812513849524),(723,1135043461982617785),(739,9335174030109896458286),(754,599232499111764944048062873743),(759,1121528813870399686),(767,237503102304318),(774,14351864145614343323654),(775,120410415939723),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3449191),(781,1035880694544719911),(782,8782738975626274227393163868626986),(783,12654745688531666354198),(784,3547451),(785,75264635363109006095352008),(786,1135039612953886923),(787,3350799),(788,1135040712935071945),(789,3514641),(791,3318039),(792,3514649),(793,3547417),(794,3416349),(795,3514653),(796,3547421),(797,14499591230488700059682),(798,14647165183078376472610),(799,14794739135668052885538),(800,14499591248083033849922),(801,3187043),(802,1053944573828915243),(804,38689906390261073732845630),(805,3187015),(806,247614002861602096447494873094),(809,166584602312766),(811,3547439),(812,3936251688831021646868733900778557884997058589),(813,11326598117525976858630),(814,13893157015),(816,1914089222441615402),(819,3547447),(821,3383611),(822,153522700935622380045549748238),(826,114852675792889122835365948),(828,14647165200672710262850),(829,80273610948709),(830,3318099),(831,2028448957264014187361744988487686),(832,14942313105852063088706),(833,8486470663288824971398),(834,1035908187906162790),(835,1089951383434608754),(836,15052993570294320398402),(837,1080944184179867760),(838,16617094442534865912609816581914107919),(839,9187564043226314367183),(840,9187564044322335940742),(842,13208765036330985783399),(843,3088719),(846,3481935),(847,3514703),(848,127558852821031),(850,80273610948636),(851,3383639),(853,12655042948649678766168),(855,3514711),(859,3383643),(860,2842935),(863,3514715),(865,1116972981198831736),(866,1053922586415644778),(871,3514721),(872,15705358563),(874,136355079839911),(877,3383655),(879,873799495061913738),(880,13893189827),(885,13318999627365622546498),(887,3383659),(888,69519986937908557633470598),(890,264948790558054204299589271594),(896,13466573562360965169186),(897,94905289007684416478355482),(900,3088753),(901,3481969),(902,264948790558054204299589312554),(904,3121523),(905,3039535),(906,3449203),(909,1040432681274695830),(910,13761568335255637671942),(912,7896138818633998917771),(916,1040449725315760270),(920,563003285842886718),(921,12359741918334014865482),(923,316950433269001833483308859421),(924,13909421561056567590972),(927,38690090862203211029659704),(928,3383667),(929,228707009282110),(930,230906032537662),(931,233105055793214),(932,2596433186609757704566984049025086),(933,9187316319954550644782),(937,94905288935628472513347613),(942,7932937716893443678254),(956,80273610948632),(961,9298280542513307254996),(973,68915929865480813025755282),(978,190773858123838),(992,125908511481958),(994,819735405792378934),(996,837749804301860922),(997,316944992291134308760995618878),(998,8486331036855090684078),(1000,927821796849270862),(1002,963869287847886934),(1004,981864992377716826),(1006,7584088143),(1007,1035943925054292115),(1009,8006855317920656318642),(1011,21270183533375360018037615293094092825),(1013,1080959574590472209),(1015,2332732148481149351820365128089626),(1017,1053962173465329862),(1018,1135006073687965820),(1072,1135039612953886924),(1073,199569951146046),(1075,1121523315976560841),(1081,316950432973840415854866948125),(1151,95665095704625),(1152,1117005965339533409),(1153,196819561537603),(1154,196819561537571),(1155,118761685925959),(1156,1089990971155439762),(1157,2548015),(1158,2941231),(1159,13245041494491788558374),(1160,113813010866315),(1161,1117019159009239136),(1162,136354877718617),(1163,136355548889177),(1164,3449209),(1165,118761685901447),(1166,1085494518957400233),(1167,13909421545661928276056),(1168,13872496542763753201752),(1169,227057741840446),(1170,120410952851598),(1171,194072393007166),(1172,1049465169229701254),(1173,131956831207521),(1174,2028448957264014187371642338213922),(1175,3481959),(1176,1914086473058533414),(1177,15975159617400802197542),(1178,207266532540478),(1179,316949224343254281396377288766),(1180,118211594215559),(1181,69520023853914703256535174),(1182,100615380738099),(1183,127008023109834),(1184,74962256293719262832951494),(1185,13892804747),(1186,91277699689437103546294314),(1187,136347495833697),(1188,16643981425),(1189,16644964472),(1190,1080983764853334109),(1191,235304079048766),(1192,113808983547975),(1193,13892698183),(1194,113811266068646),(1195,14631485535),(1196,91277847263391892245962766),(1197,118209782169742),(1198,1040449725315334227),(1199,113813212414091),(1200,14020088512500382261301),(1201,13577348635934796931113),(1202,1040450275608486035),(1203,1044962122311065775),(1204,3121505),(1205,963850593868234838),(1206,819733752497750062),(1207,9297816617319285096494),(1208,76171219020321291960393870),(1209,3449143),(1210,2892123),(1211,2842939),(1212,3416379),(1213,316950433268988321034756644893),(1214,1134987379708313724),(1215,80273610948704),(1216,981863339888590894),(1217,8043438020307035308110),(1218,3481903),(1219,657604169670852686),(1220,981904030141407383),(1221,78621524475950),(1222,1053937981860438159),(1224,118761685926023),(1225,1121528813870399654),(1226,76170812975766242443280558),(1227,127008760782983),(1228,3449175),(1230,38689094494803559316766734),(1231,792729753295634571),(1232,2892119),(1233,3416445),(1234,9187573042176412975271),(1235,113811198787734),(1236,2974055),(1237,1135006074023149614),(1238,113811266068650),(1239,14315123807345938333762),(1240,117660227199034),(1241,13825351776),(1242,78624410157102),(1243,7932924192900087103622),(1244,102814740168794),(1245,96217603424395),(1246,102816082477195),(1247,14430003350),(1248,11142585555746422120490),(1249,132503769120943),(1250,2580791),(1252,2892111),(1253,3416411),(1254,232760233695066539720165605402),(1255,284754622187009192525403045914),(1256,127008023109774),(1257,1135004421198839854),(1258,9187528005075795230806),(1259,16644055165),(1260,16644964481),(1261,136351656714294),(1262,2941271),(1263,257522661479598424338324570134),(1264,1035945575462789254),(1265,136905573990589),(1266,1040432130981970062),(1267,810743601982406702),(1268,8929260079443331440723),(1269,842269348726947979),(1270,15503745190),(1271,783706608773414958),(1272,1053905541636317280),(1273,136354877939814),(1274,842269899086741643),(1275,134702658117778),(1276,100617059377294),(1277,16711983288),(1278,842274297670189203),(1279,132505715417264),(1280,517250467903347459517702984790224400875586),(1281,138553095618653),(1284,127007485706375),(1285,16174678121),(1286,113647919167122581708537912),(1287,981886983751155847),(1288,136351858475181),(1289,3039547),(1290,16174678125),(1291,132506721845357),(1292,132503567728809),(1293,118211392684167),(1295,977399330801049742),(1296,1695939),(1297,8486484158686758821927),(1298,3039601),(1300,41376927422658410936198717563786805270),(1301,316949224232528776009641082936),(1302,131955757424726),(1304,1135037413930401964),(1305,113809588076679),(1307,13909421561056567591004),(1308,153521491862228812826698629134),(1310,1080983763376791569),(1311,2028404384168011861222355525255174),(1312,2170465435547780508135207559380998),(1313,13872496542762679066649),(1314,3416435),(1315,316949224343263285846450257976),(1316,1697920838911410226),(1318,91277847263391892178780174),(1319,896376796195283413657660768326),(1320,136345884762167),(1322,3039591),(1323,14020376746725965987948),(1324,2941243),(1325,38689094629935189450014746),(1326,16175136943),(1327,14020628948305098670140),(1328,113810661818503),(1329,13651153631026661179442),(1330,284744949599716521441556217878),(1331,120406926213216),(1333,1053944579265749130),(1334,2973999),(1336,76171218804135863852040361),(1337,1135039609732268201),(1338,9150422825756194070571),(1343,16107815008),(1345,114852675792886372848066589),(1347,10335928343),(1348,13893189807),(1349,136904768684201),(1350,13208332681418425950255),(1352,129207314800782),(1353,114852675792886373586575389),(1355,131947838431249),(1357,532376785629993634439898423430),(1359,13023977843318680387640),(1360,1080977166776778769),(1362,13651108582383788974135),(1364,16107814990),(1366,3481963),(1367,103915594293390),(1368,96218677321870),(1370,94904919870141509616984090),(1371,13355929156954310008879),(1372,3416427),(1373,2974007),(1374,7158124910807975280774),(1375,963836846482595895),(1376,103366375375017),(1377,15975159623998677336106),(1378,132506990731465),(1381,93695551328666912121307183),(1384,1090003058870198289),(1385,16175136817),(1391,9298086821201158496334),(1392,113809252540462),(1393,11437733460926311882774),(1394,114852675792884724251983932),(1395,101167351906355),(1396,91819556847751),(1397,65591974179868388673896595),(1398,8412710712439907877058),(1399,932356184748441735),(1400,118761685573767),(1402,64987400576084182874284166),(1403,9150670557827942875336),(1404,968389382498336903),(1405,153521189446297461233054695446),(1407,8412692695292619317442),(1408,100616455241779),(1410,113643749955257344492765209),(1411,930969599781064652067789275161),(1412,6973661989615506342030),(1414,1035929630799093894),(1415,8486326530506415587462),(1416,136905573728361),(1418,245127845437653925773738852358),(1419,981902372282785819),(1420,136905372786863),(1423,977398780709625990),(1424,316950433453550339013697060920),(1425,828762948898046099),(1426,4722803383716721393726),(1427,38689094629935189986885658),(1428,101167352135827),(1429,4612122917624525439038),(1430,84629271881429188815798289),(1431,13356005721448725102666),(1432,136905372786864),(1433,16174096433),(1435,596757225045783636285458874541),(1436,129206845071506),(1437,1040449725517127830),(1438,38689205310399632647012378),(1439,113261375397934),(1440,106390195037559124554121241),(1441,1035925232752582790),(1442,38690238350587407786033181),(1443,209465555796030),(1444,38690238436163497690366014),(1445,38690238350587407987572798),(1446,1040449725315375251),(1447,113809789468811),(1448,38689094494810157191938074),(1449,38689094494809606832078874),(1450,132503702012077),(1451,38689094494807957900247062),(1452,316949223531480426020239458329),(1453,7600842241334185615406),(1454,133603012305043),(1455,132503769120937),(1456,15975159621249294188566),(1457,69521204589670402503540930),(1458,118211594469465),(1459,8486331036855090659496),(1460,95665095712814),(1461,13208413754460270772294),(1462,316941969976585270539126980630),(1463,1121523315976634537),(1464,1044962122311065769),(1465,1121523315976364201),(1466,70126220951341723301773506),(1467,1121530463808970968),(1468,8671005660219421860034),(1469,8855486620552901755047),(1471,7302553858654636807934968194465862),(1472,837765192430837806),(1473,12349472829),(1474,316941063208429076372567580701),(1475,1040450275608510671),(1476,136905372827879),(1477,1612380482799722594),(1478,136905573990583),(1479,1117010361103884343),(1480,136905506611347),(1481,13893132463),(1482,8929206035155875651785),(1483,11811659833),(1484,1040449725516931207),(1485,38690238436155800974508092),(1486,2332724719933924086383570313297926),(1487,3121511),(1488,17780534069267299817583672046115242063),(1489,1121498023719174190),(1490,129204293681198),(1491,316950433268988321583170281501),(1492,4650209049288385189583074884517069763633700946),(1493,15680155844453767626766),(1494,74962256293719262833090758),(1495,517286693199637728055689100903967705489437),(1496,76473745650164372365574357),(1497,132506923172013),(1498,940873120095320660024565923891),(1499,824254399454986286),(1500,3039575),(1501,873790146729861258),(1502,1544798451580813394),(1503,2271899778577775247328590166507564),(1504,2974039),(1505,2332744531810993868252225357930575),(1506,121510666272969),(1508,9297942706013082640430),(1509,118761685434451),(1510,1085496718383251629),(1511,136903694131257),(1513,118211594076231),(1514,968389378673074311),(1515,1666456664415027250),(1516,940873120095347694268727517276),(1517,8929206035155875692742),(1518,8929264583050610270409),(1519,1612398074985767010),(1520,1085494518957662409),(1521,100067437764751),(1522,819750800968704143),(1524,139099898593326),(1525,127558852821063),(1526,1067481768373346442),(1527,12617973809),(1528,103367400751576146292432918),(1529,127008761258150),(1530,828762947153215635),(1531,846785747288966696202599587919),(1532,132502963200105),(1533,132498466873393),(1534,1135039612953878729),(1535,103367400751576146292432966),(1536,139099898331182),(1537,1094477526137757862),(1538,132506721296433),(1539,136901815623856),(1541,316950432973853928304224698428),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,8929264565456209068167),(1545,911199133549168778855748345964),(1546,132506923630797),(1547,75264524651118265860980930),(1548,9187505488733838868674),(1549,232760536037201907819716591638),(1550,76171514204273961640591561),(1551,76171514204260216671240372),(1552,1139547610493149365),(1553,842273746773524627),(1554,1612416766616059942),(1555,1121529912375042229),(1556,1135041812513849533),(1557,1121523865061089449),(1558,5111783787408652626005325860470984),(1559,316941969976585272188461465626),(1560,12802319643320634392602),(1561,9150368735829206351897),(1563,101167352037427),(1564,2974049),(1565,1914087023150121030),(1566,102816686669997),(1567,73450729886136926427529384),(1568,118761685827767),(1569,129206509478086),(1570,136904768422005),(1571,1044962122311327951),(1572,8486479672687170502850),(1574,120410416398475),(1575,1121515068766748853),(1576,13893156879),(1577,8412710712439840768194),(1579,129206508961931),(1580,1094493471136735379),(1581,4198775735366149240767292233154647),(1582,119311374639304),(1583,1139547609419415733),(1584,623997044324487280414646960322),(1585,1085466478122483758),(1586,1094493471136465043),(1587,13825851438),(1588,76473745654669068081676334),(1589,15975159623998677270554),(1590,131953073070126),(1591,316950432973853928303956033565),(1592,16107552814),(1593,1135041812513890484),(1594,76171514204269013099806900),(1595,1121523863249158325),(1596,8929061902373466046630),(1597,131953543487662),(1598,104575551798932480008347677),(1599,950366185211486346),(1600,927841585306451985),(1601,12214738998),(1602,16107618358),(1603,131953609793590),(1604,12214460470),(1605,1080963972637048849),(1606,100065155137582),(1607,1116992769656299574),(1608,114852675792881974466011165),(1609,599232499111764944048062873734),(1610,1040428282691272873),(1611,13651153631026661310546),(1612,132502896591014),(1613,38689205305894383349112858),(1614,1085463729074946190),(1615,8486322025257252274310),(1616,8633913992245169733770),(1617,70729023428980979902234762),(1618,132506923172011),(1619,113950150622026239270879324),(1620,13893157039),(1621,8707908137971828523062),(1622,842273196279382070),(1623,851283146125410358),(1624,4612122919274464084030),(1625,94905289007702009469853725),(1626,16175169711),(1627,96218677100583),(1629,8892393614000101343370),(1630,1616856045618741330),(1631,1103514961828012178),(1632,7969961822627082592394),(1633,14697627706),(1634,132506990272685),(1636,15975159617400802197518),(1637,78622665474094),(1638,16308322400),(1642,73148055835491134084399250),(1643,73148055835488931839885447),(1644,1117024664419115104),(1645,873796744135131270),(1646,968391031765778567),(1648,113809520967819),(1652,8633913992245169840270),(1654,1040455773166624934),(1655,75264635363109004216041640),(1656,8929206034604978520210),(1657,69823804979453883109982342),(1659,981846847213936687),(1662,17115838850114959986196219847254360074),(1664,1630414672719790122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15440f9894513a9 0x17b445185170aaa 0x19ac4c287350cea 0x207c10e82b50ce2) (w 0x1ea416b8473013a 0x227445088a50316 0x17344d8803b0902 0xdd42ed85d70ba6)) (q (w 0x6ac4ab81b903ee 0xad201dc5f90bfa 0x276175821305a2 0x1412083c0831411) (w 0x6e60c581ab892a 0xd444f041f7915e 0xdd60e7801085a3 0x2782205c5190bd1))) (q (q (w 0xb0c14545f9869e 0x18451f472783e2 0x12542b1406180be 0x21ae27885508e5f) (w 0x1d7a4abc4cf09e9 0x77a4c7c3c1075e 0x5144ce499b8ca6 0x186e30d8822933b)) (q (w 0xbbc4d8cc891039 0x2816565801c938f 0x17fa503c4730921 0x2c3434a099586) (w 0x2a50ec8d70022 0x1e6a513c2050402 0x1f22517c2050402 0x28d642180110016)))) (q (q (q (w 0x28ee3e282eb0f91 0x292e41e82eb1041 0x7aa529c2ef1701 0x4400581230242) (w 0x1b3c38b4a698272 0x7ac0288bba94df 0xf2c59e4a7783da 0x20e41d8875894f3)) (q (w 0x29f600a8a3494f7 0x2a0616585d50471 0x16c2534c01514d1 0x1ce42d84a499492) (w 0x1ce628c84d30bf6 0x45a542c2c103d5 0xb240f84a8f81f2 0x1ec040812e952b))) (q (q (w 0x2a760e085549533 0x58248fc91f0b65 0xd02551c02d010e 0xf2c4bd434197e6) (w 0x5ec0bb81ea92f7 0x125436d84bc954f 0xf8e21183e29557 0x20fc559c3b11071)) (q (w 0x2b1e0438ac38eb2 0x2b260f881971941 0x2232565c3b11121 0x14d46624acd8762) (w 0x2b561e08848959f 0x2a8256bc081022d 0xf043a74aa18762 0x1ef256dc7b715b3))))) (q (q (q (q (w 0x20fa56ec46b08da 0x21243ac8af38782 0x2c0e07e8a7a95fb 0x1f42585c0f914f5) (w 0x2c6e00c8b138762 0x25fa581cb031616 0x2c2e41f80fd01f2 0x2c7642483c10eb1)) (q (w 0x2c2a59ac5d51021 0x154c63882ed163a 0x2c3c0de81c1098a 0xa2c05584250346) (w 0x68e06a89b70152 0x55c1a184611511 0x68c1a780d50516 0x2ac212842101f6))) (q (q (w 0x3544db80a90226 0x118617b81ec8347 0xbb458541a38346 0xbb458e4b7d900a) (w 0x155c5be8b81967e 0x2c3c5a684c505ee 0x1094054828b0346 0x68e06a89b70156)) (q (w 0x2d3621981570111 0x326a0d1c1130345 0xfd42274bbb8bf6 0x1edc1d787a6978f) (w 0x21fc1d788b097a3 0x30265e88bbb17cf 0x20f4426843d1775 0x2cfc176877f0f42)))) (q (q (q (w 0x3a45878b7d0e52 0x134c4804c3581aa 0x115435e892f097e 0x10f43bb49018bfa) (w 0x11b44804c4b8f76 0x22d421e87889203 0xf0c0f68c3498ab 0x9ec07f805900ae)) (q (w 0x68c02882f7054a 0x326e5448682986b 0x2e0265cc0d502ae 0x2c3c5be87290aae) (w 0x30d421286d51972 0x16413d82a505ee 0x2e0606a81a300a2 0x2df458182ed167d))) (q (q (w 0x2e040f881a31286 0x1460d1805100ae 0x68e0288ac712b5 0x2a5a59fc3a309ed) (w 0x2df61d88a978aae 0x2e064c585571541 0x24025bec95b16fa 0x155c3a7876f01e6)) (q (w 0x1d943b1876b054a 0x7941a183a316fa 0xc8c145813b02ae 0x108c1e183dd015a) (w 0x26dc04381d10842 0x240606a895b00f6 0x1d8c5bec0f31775 0x177261ac3c307ba)))))) (q (q (q (q (q (w 0x17dc1bbc37708c6 0xc6c1fd83f91973 0x113c11881c1032e 0x2d341a7828b03d6) (w 0x1d3c00a8c35084a 0xa7c15182f705e6 0x21c3b28769054a 0x3544ad807b136e)) (q (w 0x1440d18901084e 0x7040cb8cb8969b 0x540f5831b07f2 0xbdc17985a3089e) (w 0xec444282a50546 0x8c40568425069e 0x168e0ab828b049e 0x2f440798a3d1301))) (q (q (w 0x109c59f85571812 0xa2c0bb83dd0786 0x3544ad8433015a 0x2b414581e5054a) (w 0x74406a85a30866 0x168e4ad807b010e 0xa944408b3f152d 0x155427c4a3d8546)) (q (w 0x1094250834f0996 0x8c405681c1032e 0x28f40ab828b03d6 0xa7c15182f7002a) (w 0x2d342d188bb054a 0x26dc04389bf1202 0x354028895b00f6 0x10f45be41a38346)))) (q (q (q (w 0x200c3ce877b100a 0x2b0c2d1c2ed1026 0x8ec09283db00fa 0x26d2480c3c3015a) (w 0xbb43aa88050762 0x2c3c19c80891586 0x26fc21084231202 0xf0c2d1490181aa)) (q (w 0xbb45708b3b07ba 0x2a5e1d887fe947b 0x1faa5a6c2ed18cd 0x2d3451e8b3f0aae) (w 0x3541768755100a 0x21223f5c2a3054a 0x35459f83c10aae 0x2cec5614a3d8eb2))) (q (q (w 0x113c4ff8ad4969b 0x20fc51e8b4d07ea 0xbdc48087eb0eb2 0x68c152829f0546) (w 0x14606a805112b6 0xcfc1458579099d 0x354608815b1732 0xfd459b41a38012)) (q (w 0x26fc01a89391982 0x2aca2bcc843000e 0xa2c607857715f2 0x1d641e088490af2) (w 0xa7c17b8a35107e 0x68c00480d5167e 0x2040f741a380a2 0xf0c1ed85a28af3))))) (q (q (q (q (w 0x168c57c8a968b47 0xbb42bc88050eaa 0xa8c60781a305ee 0x15e6028800901aa) (w 0x1d544028335152d 0xfd40d1844f05da 0xd401689391982 0x3544df857902aa)) (q (w 0xa9402882a3000e 0x20403d8a3a80a3 0x68c17b81ee8347 0xbac2b741a380a2) (w 0x3c5644335946a 0x26c41758ac28af3 0x20fc23687a08b47 0x15e404385a28fd7))) (q (q (w 0x15bc17588428af3 0x68c2bc8901802a 0x68e02882a90556 0x15e60f682eb1919) (w 0x15bc10089ff83a2 0x14415482ab05d6 0x45c22f8102947b 0x117e09180311272)) (q (w 0x240b189d11901 0x79c3ab882308be 0x206c2b78a3d032a 0x14415482ab05d6) (w 0x27445814a3d8346 0x240668163022e 0x7b40ca845e952f 0xaa41558a97066a)))) (q (q (q (w 0x20fc17b88370346 0x2aca0caca3d00a2 0x20fc0ca81a3810e 0x205a0caca3d0eb2) (w 0x654529874b05da 0x14b42a9419580a2 0x1fdc17b857888bf 0x15e602882eb05da)) (q (w 0x20bc16b84730811 0x17ec2e685d31066 0x1374655440985d6 0xb5c2c585ed0a2e) (w 0x1f0c41288190bf6 0x320251ec4d105d6 0x172c0d480071536 0x16cc1f68a3d1066))) (q (q (w 0x1b2c4d189190b6a 0x11b45dd84910d92 0x17ec2048a4b01e6 0x10f43cf82f71422) (w 0xbb43fb87571046 0xbac3be81951062 0x15e42fe828d00a2 0x2040bb81628813)) (q (w 0x294a2bcc1ed03d6 0x14340d441a38346 0x5dc0b18555000e 0x28f40d181ee947b) (w 0x294c50883c11092 0x1ca455941a3902e 0x2a6c55947298a26 0x7bc0ac87290352))))))) (q (q (q (q (q (q (w 0x294c50881a3158e 0x10240ca8051102e 0x2ce05f80b2832b 0x294c0ca8ac703d9) (w 0x6562048051102e 0x294c0ca820915a9 0x6562048051102e 0x68e30b86d90931)) (q (w 0x1d642048195107d 0x1ec00c41958812 0x67423044098102 0x10240ca80d30032) (w 0x24e401a8cd48e53 0x4042ea81f1147b 0x3f400c82c9022e 0x6542048729022e))) (q (q (w 0x292e1d7876e8e53 0xe72393c1550e4d 0x11bc1ae84911392 0x1db43b18323084e) (w 0x176c21284210eea 0xb2c05685cf0bb2 0x10824e4c5fd0bf6 0xc8c1ce4a5395d6)) (q (w 0x1af43b5869d099e 0xf0c37a8453092a 0x1284237835d14a6 0xb143ba87630ee2) (w 0x17f42e785db0baa 0x1db40c0874f002e 0x124461c85088deb 0x17f42fd846d06ba)))) (q (q (q (w 0x79c0cf86f4952f 0xbcc3a787651392 0x45c03680870ebe 0x65439480f9019a) (w 0x1ca60698ad68deb 0x22fa4e4cacd1185 0x294a54dc8890762 0x2ace09180cd058a)) (q (w 0x2b0e0ca819d0e52 0x22fc564c3c111d5 0x280c24a870c95ab 0x17f444088bd114e) (w 0x2b544e48aa10e1b 0xab40bf84cb0aae 0x221256ac1950b9e 0x2b5e15580150762))) (q (q (w 0x2bae45d82ab0029 0x247a56acad515ae 0x1e14447843d0afe 0x17f42fd846b0762) (w 0x2eac35e4ad7851a 0xd7426784530646 0x2b5c4408a030e1a 0xec4453470d8bfa)) (q (w 0x1c36036870d1302 0x2722565cacb118d 0xaa45658a9b0e1a 0x1bd40e885cf15aa) (w 0x176c0cf81930302 0x79c0f18087032a 0x33408b81e70516 0xf7c25080ad0786))))) (q (q (q (q (w 0x67439481231586 0x2172386c195033e 0x27265c988510762 0x1c3254dc0d5136d) (w 0xa2a386c6f51392 0xb2438649c982aa 0xaac005470d832a 0x1ec2304ac38552)) (q (w 0x2040aa81e888c3 0x2a0256ac0d5136e 0x44c5a6c2cb049e 0xbdc1798ad503da) (w 0x11860ca870d08c2 0x22ec1d98b371181 0x111400b83b115d6 0x21c0e88b810842))) (q (q (w 0x109426286f5022e 0xab40f580cd015a 0x93c17b8579192a 0x3e417982cb045a) (w 0xab623081950e1a 0x1186029802f136d 0xb0c4db89390515 0x1094230895b01fa)) (q (w 0x8b4529446181aa 0x118606a846101f2 0x2e8a2bcc2c50515 0xaa4152856f05de) (w 0x17541f346f58556 0xb2c0568a808e1b 0x26c41778c6695ab 0x31c41778c849363)))) (q (q (q (w 0xa942de855715d7 0xc825bec2f7055a 0x2e541cf86231976 0x22467985a508f6) (w 0x108c08b84a10b9e 0x2406683d907be 0xbc08b439f8612 0x48c06984231703)) (q (w 0x66c0e08199073e 0x66e184813715aa 0x108c096833b1361 0x66c08880fd01f2) (w 0xaa4152819516fa 0xc2417982ad0dea 0x45a0cdc1950bb6 0x2b5666d839f8112))) (q (q (w 0x2a5a5bec0d31701 0x1b141d38851092a 0x48c352897f0d0e 0x6040cc868506da) (w 0x16f4540815d099a 0x3340698115084e 0x176c1558425083e 0xbcc0cd85d50bb2)) (q (w 0xab415282a90dea 0x334529436d832a 0x2a5e0cc8ab294a7 0x11142de8b3715d5) (w 0x2a5c54080cd0842 0x6541b6830516fa 0x1bd409b82a9054a 0x66c17982f7055a)))))) (q (q (q (q (q (w 0x4b457c89b086db 0x44407e80f9137e 0xa940ca819b06da 0xe3a0cdc2ad0dea) (w 0xdb618a831b07ce 0xec443f8ad71119 0x15fc653438f9596 0x1dc43b9846b0b6a)) (q (w 0x17ec1c787750ec6 0xe3e2108427051a 0xd742da86970739 0x22fc44088a7118a) (w 0xc8c26584d1071e 0x10842128433084e 0x1b414685fd0bf6 0xe721c7c9bf0942))) (q (q (w 0x280c1ae84338e66 0x17f445f8881114e 0x10ce2fe84328d2f 0xd7437ac3b10ed9) (w 0x2b5c44844338866 0x2b74219875f111a 0x21fc1d887628867 0xc8c34b84330e67)) (q (w 0xf0c1f383f50846 0x73c1b6853b071e 0x1f413d85cf0bb2 0xb2c2ed806d009e) (w 0x3f40cc895b0baa 0x65450880d5136e 0xe3e17982f70336 0x10ce40182ef1041)))) (q (q (q (w 0x10cc151829f0021 0x6542ed87d91156 0x1c342104697855a 0x4418c831f089e) (w 0x354151829f136e 0x31c407388108e1b 0x17ec3bd88151026 0xe944e340e7851a)) (q (w 0x14c02d85d501ce 0x114438682f7055a 0xe3c34b8add0336 0x1c3407e8b4d032a) (w 0xe3c179869708a2 0x1f124d8c1950336 0x20ba54bc9ef05de 0x16cc2bf8ab38baa))) (q (q (w 0x2b2e24886cb1232 0x114438689b1152d 0xab40cd838f0d2e 0xbbc41149b1832a) (w 0x173c4d84aeb900a 0x1a5c228870d15d6 0x66c1568195071e 0x11cc21e8aca871f)) (q (w 0x1df43cf88311066 0xa342fe85fb05de 0x205423980e68d2f 0x10a422740e78f3a) (w 0x294c2ed896507b2 0x3e411685d9161e 0x1a5c073470d819a 0x173c2ea870d15d6))))) (q (q (q (q (w 0x3e406681170112 0xab40ca838f001e 0x2cd2073c2f70336 0x1b2c48c85b30afe) (w 0x204c239843d0922 0x17ec3bd879d102a 0xab40ca828d0bfa 0xec43b9438f8336)) (q (w 0x22da4d8c88f0e1b 0x294e56e87ab08e6 0x2232565c3b110fd 0xf043b84add95be) (w 0x251e4a388f495bf 0x1dcc47e8ad711f1 0x15fc3b84b35916a 0x2d361d88b378eea))) (q (q (w 0x247e2fe85fb123d 0x1e543cc8ad70e99 0x2d3448f843d0f12 0x2b5e529828d166a) (w 0x2cd621e857f123d 0x1e14446888f1122 0xa342ed8a5315ae 0x2b5e0ca819b0baa)) (q (w 0x33744ad810107cd 0x175456b8af90106 0x66c0ca838f0d2e 0xe3e07380d30012) (w 0x159234bc5db0329 0x115410886bb0e2a 0x2df401a80e90516 0xf0c1f383f50846)))) (q (q (q (w 0x2b5e06980090bfa 0x73c2d98517146d 0x2b5c4c88461084e 0xdb44538a0300d2) (w 0x2c461857f0d2e 0x2bac151829f0baa 0xe3c45d88c5118e 0xab40ca828d0bf6)) (q (w 0x1c17982f70336 0x39e07380d30012 0x39a0cdc3f908f1 0x2a5a073c1950b9e) (w 0x1754678438f9536 0x17f42fd87e688c3 0xbbc4074479886a 0xbbc4004697905a))) (q (q (w 0x29454047e7903e 0x1aac5f849918596 0x1dec40884310d57 0x271a51bc5fd0bf6) (w 0x1fdc417843118b6 0x10cc2fe85fb0efa 0x28da4e3caeb14a6 0x271c177877b0186)) (q (w 0x176c2ea843314a6 0x20a24e3caeb0b9e 0x271c3f34a37892a 0x17ec5b649c781ce) (w 0xbbc3ab4a978bfa 0xf043a64ad78eaa 0x2e0611582ca96db 0x1d823eec7dd1181)))))))) (q (q (q (q (q (q (q (w 0x23025d1c87d0762 0x292c3af4bab8762 0x2f4653f8a4b9542 0x7ba501ca531405) (w 0x132a604c99702b2 0x30d62ec85d50942 0x30e6015803103dd 0x17042e1835316f5)) (q (w 0xc5c5bd85c498b7 0x329e62d85a507f6 0x6a2655c1e10509 0x4c455381ef00a6) (w 0x15320bbc17b02ee 0x139c2a9417b89a6 0x32e62798556954f 0x115a65dc2070aad))) (q (q (w 0x32f425d4cc186ba 0x2f6c0048342997b 0xd4c27c4cc787ce 0x1412667c5bd02fe) (w 0x13bc2654cd18316 0x33761528c3c99a7 0x275c463860911f9 0x337e152828493af)) (q (w 0x49409085cf1476 0x24c43a34a3b8272 0xf2c60d4931892a 0xbb40798a5a9837) (w 0x208c1048c8a94b7 0x17c41744ce38eae 0x6542e1825d19cb 0x339e17582af103e)))) (q (q (q (w 0xbe467381bf13fd 0x10c440f819519c6 0xbb43fb84271046 0x208a0cac2eb055e) (w 0x1df40ca8831087a 0x72c2aa419585d6 0x339e15285c493ff 0x1e2a675c1210dbd)) (q (w 0x2312678c42f086a 0x33d667887970862 0x33e644a843d0f0d 0x94c2b880ad0475) (w 0x33ee1ab8a888ae3 0x33fe07d80ff0241 0x2ac53b80570205 0x33e44514d038612))) (q (q (w 0x341e1528d0599ea 0x15c08180a9050e 0x44c08881ed0842 0x2312681cd03084e) (w 0x2a241a14d098782 0x108c2bb83e7062e 0x245c6848cf90842 0x27dc02c8b8d19ea)) (q (w 0x55c0aa80a90206 0x109c0888289050e 0x65468182f70412 0x2e346824059855e) (w 0xa1c21080a913ee 0x1dca684c4270222 0xa1c2b8843d171a 0x1d340888d090eca))))) (q (q (q (q (w 0x109c68182f700b2 0x23c202cc195055e 0x10c443e4d0386ba 0x94c1424d098f0a) (w 0x10842b882869a17 0x343e4db896a9a1b 0xa2415682a51145 0x3ec07f8d0f02aa)) (q (w 0x344621e84310222 0xab41528cf50f0d 0x3fc3bc81550512 0x2252689c11101f6) (w 0xa2415682a519ea 0x34440888a6702aa 0x1660ca80591a26 0x118a388c7110bd1))) (q (q (w 0xf740904a679a02 0x1ca4210828900f6 0x35402889bf12b6 0x34062aa8ca680a3) (w 0x17ac5cfcb9f0979 0x228423982d7092a 0x1ea444e889b114a 0x1e42688c5fb112a)) (q (w 0x1e62689c8bf0862 0x2a0e21887771506 0x158415983c314cd 0x17ac23284950ac6) (w 0x1eb446388c305ae 0x2ae452289a31506 0x10c44614a678bf6 0x2aac39a4d158f2a)))) (q (q (q (w 0x17ec2188a830f1e 0x125436e84bc9507 0x345454188bd14ce 0x174c2eb8d111a26) (w 0x13445c6857d0b9a 0x109c0ca8d0519ce 0x2254550876094cf 0x4ec0ab8a669507)) (q (w 0xabc0ca805900a2 0x32c4fb4a67884e 0x2e345338289050a 0xabc02c80511a0a) (w 0x34141528427032a 0x654157842700a2 0xab4683405180b2 0x1ec05689b6855b))) (q (q (w 0x256c3948421050e 0x72c6804a6781aa 0xbe453485f10ada 0x7940a6815704a6) (w 0x27ec08b8289050e 0x2c241744aab971a 0x4e45174b0985ea 0x2c2417c82050402)) (q (w 0xa04129823b0b26 0x80455782f89613 0x2abc53449a5934a 0x27ec65382091386) (w 0x1e3c1938c1a9a03 0x17f42188d090f12 0x1eb44bd88c69a0f 0x17ec68a8d07114e)))))) (q (q (q (q (q (w 0xd5c5418a030bfa 0x48403583a700ba 0x2dec0f08311062a 0x4d412e89c305f2) (w 0x53405d857d1a02 0x26940688ce705a2 0x27ec584828502ae 0x2aac0658115055e)) (q (w 0x1645338d05171a 0x109c0288195055a 0x8040088a3a80a3 0x16744fd85f105f2) (w 0xc46008812080d7 0xa140a6806b00a1 0x32c06881151612 0x2e344fd82af1556))) (q (q (w 0x1641568a671a0a 0xbe2028c427032a 0x29a202cc20105ce 0x7aa035c5550396) (w 0x35468642ad80a6 0x204c400874b171a 0x1dec402843d0862 0xabc213819500a2)) (q (w 0x1fc57a405185da 0xab615681ee832b 0x1d2e63c82bf0509 0xf2c5f88bb90acd) (w 0x5f40bc81ee934b 0x2a0e0668abc94cf 0x256c07e80f91a1d 0xb441d34af581aa)))) (q (q (q (w 0x25c618a89709613 0x2dee18a83790749 0x2b0c00880150d89 0x2b0e15582a9119e) (w 0x27f2564cac90ed9 0x1ec4fa49fd8196 0x2ee607e811693eb 0x25fc5c98b03022d)) (q (w 0xabc5478bb90242 0x109c2e28d04951f 0x12bc22485be9773 0x340618c84b3063e) (w 0x341e0908b930fa1 0x3436106820b0add 0x1282688c3a51039 0xc2463f44a18616))) (q (q (w 0x262620c898898ff 0x97a1afc4b106bd 0x33c467c425f81aa 0x314e1838c5299e3) (w 0x19d23cdc0150f35 0x180c57246758c02 0x2fc62428bf095cb 0x272264ec1971939)) (q (w 0x240419a49c981ae 0x24062438bf6866b 0x12725fbc3191839 0x47c58a449d92b6) (w 0xf4e18083d2823f 0x304258ac31f1761 0x12ac2c64bb18012 0xd9617f83648b1b))))) (q (q (q (q (w 0x6523a4c4870e91 0x27ec62d4195800e 0x24de30389369823 0x148a590c6011641) (w 0x121c3f745238952 0x273624289cc8fdf 0x1cda26ec4a709b9 0x46467e4c1d8c0a)) (q (w 0x136625384d898b7 0x18725d0c4891741 0x11fc186461d85da 0x1e6e09c879a861b) (w 0x2ffa1b8c48106e1 0x111c5ca4bff890a 0x11862ed8460972b 0x1f2a5ecc60717b1))) (q (q (w 0x12144e747cb890e 0x31a61048c68939f 0x2f0a60dc4851835 0x121426d4bc38912) (w 0x88c025865a99f3 0x114c04980c1048a 0x2fc42b3856108aa 0x88e2fe84950796)) (q (w 0x2f5232dc84314f9 0xf2c5dd4a7d8056 0x2f560368a869777 0x29e267ec25d14d1) (w 0x345e2368a7981e6 0x29e602885fb14f1 0x283a68cc4950979 0x29aa507c117000e)))) (q (q (q (w 0x7bc0f8805b0a26 0x8246434513874a 0x1fdc289881d03de 0x144e17582af05da) (w 0x24a2535c2eb1911 0x322601a8c87898a 0xe9c64485571909 0x144c1758a6b103a)) (q (w 0xbac17687f719c6 0xbae17582ed191a 0x1cb423986cf0921 0x204c29a85b5102a) (w 0xa8c152829f13ce 0xbb42fe85fb051a 0x31ba289c2eb00a2 0x2052535c5fd0bf6))) (q (q (w 0xbe41668a6b0be6 0x144402879d0a26 0x155428b855709a2 0x1ec651451385da) (w 0xbe2637c9f9029a 0x29a4646c29f05ca 0x14d42968c6f19c7 0x22441d887749a37)) (q (w 0x1d3c1d887a69a3b 0x347c16b8a6a9a3f 0x6a2690c0511a3a 0x143c02d8d238382) (w 0x21c54481ed1a4b 0x256c2248b8c9a4f 0xc5418d805709ee 0x34a60e08a310352))))))) (q (q (q (q (q (q (w 0x34a40d08b2912fd 0xa7c17c825d04a2 0x55c0aa81c114d2 0xabc0f781ed14ce) (w 0x12fa0d0c4af05d6 0x22f41ca87350db6 0x4ec0ab88730bda 0x175c0f588a71406)) (q (w 0xbac2fe85fb194a 0x145c46387ad05ae 0xe562ab84d10aaa 0x230c44a80e716b9) (w 0x12f425f8495064e 0x159c1e1846290e7 0x141428182b306ae 0x280c2e988c3092a))) (q (q (w 0x29144d185ed08ca 0x22f443986dd1572 0xbac2fd813b02ae 0xace46387ad05ae) (w 0x22fc1598d2303d5 0x20403d897f072a 0x348444081a10226 0x145c2898d1b1a4e)) (q (w 0x155c2aa84d1095e 0x348a0d0c2eb055e 0xbe2159c1eb055a 0xa7c5344395853e) (w 0xc5451845138546 0x21ce65281ea8dbb 0x2c8a594c327097d 0x4ec0f74b238196)))) (q (q (q (w 0x1b6424d4d1b80da 0xa8c14f89e69a43 0x8ec00481609a47 0x12bc25885529a53) (w 0x34b62ba84a09a57 0x1552697c3430845 0xac1444d318566 0x1b7636e84f69a67)) (q (w 0x1cde2fe85fb0e6d 0x1ec4b78c1d12fd 0x2e446388aaf0102 0xbb415785fd05d2) (w 0xb340d082eb00a2 0x25be12e85930afa 0x2abc040807b0d49 0x25bc5c88c7105d2))) (q (q (w 0xbb4157859304ba 0x30424b7c1a105d6 0x4541444b9182ae 0x31c469acb9103de) (w 0x684176896f054a 0x25be1758c0705d6 0xe9269bcb7b13c1 0x33f469a4d3980b6)) (q (w 0x122c60389f9155e 0xbb463882a50b52 0x31c267ec2eb0342 0x17c46394d3b85da) (w 0x45469a8aab04ba 0x34ec1528c070226 0xbac0d0896f19fa 0x29e62368a7892df))))) (q (q (q (q (w 0x201440888011006 0xa22555c2ed0f3a 0x15c4db4cfd9722 0xa24054815514ee) (w 0x34d607389bf050e 0x277a69dc05714ed 0x144425049df8bfa 0x132c5f984f89a7b)) (q (w 0x2fce065812289f3 0x263e176898f1995 0x2eae3b78bab1115 0x7bc0d08087131e) (w 0x332e1d8888e931f 0x5269fc3af0ec9 0x134c47e4d419646 0x17ec2c74d4391d2))) (q (q (w 0x22545ff88a68b1f 0x230c4d38d3501f6 0x1b8c5ae80cb0d5e 0x163c25f8121051a) (w 0x2a240f6832300b6 0x22044c58b931952 0x244c45e87650766 0x25bc02882ed118a)) (q (w 0x263c0ab81550276 0x11b43b1458f85d6 0x1b3c4d3849101f6 0x12fc09086e30196) (w 0x2a240f6832300b6 0x134c0438b931952 0xf043b9875f0e9e 0x17ec2c7892b075e)))) (q (q (q (w 0x25bc0d080510bfa 0x263c0ab81550276 0x144c5ae458f85d6 0x2dec53c819711e6) (w 0x3ec4f0889f1162 0x1a2c06589a71a6a 0x32a454481ed00b6 0x23043b78aa1010e)) (q (w 0x6842c788d30f6e 0xbac4c7815702aa 0xb5c2bf8c1c832f 0x256a289c0510bfa) (w 0x684638458f99fe 0x2da20cbc2ed032e 0x128426441a185da 0x11b45f489d28dc7))) (q (q (w 0x17ec248896f88e6 0x65c2a180510bfa 0xbb40d0880f05da 0xbb43ce88050d8e) (w 0x263e1768c6c8343 0xbb40cb880518c6 0x25be2a1896e94f3 0x2cf406a895d18cd)) (q (w 0x17244018aab01e6 0x25bc02885fb0b9a 0xbac3ce8805131e 0xea24aec2ed032e) (w 0x319c14284c715c2 0x29e459182290af6 0x1442fd8b3d0786 0x17f4079845706ae)))))) (q (q (q (q (q (w 0x25bc40181a10d6e 0xbac3ce8805131e 0x17020d0c2ed032e 0x10944098289098a) (w 0x2044555851301aa 0x3cc59e83c30342 0xbac4b785fb1006 0xb5c2fe8c1d0afa)) (q (w 0x65c3ce8805131e 0x17020d0c05105da 0x144c409896f89ce 0x15f40d085d31022) (w 0x1442fe82d7183a 0xbb43ce8805131e 0x6844ae89d28343 0x65c402898f0a86))) (q (q (w 0x6860cb82f705da 0x24ea4aec2270505 0x172455580d515f2 0x3cc59e8c670786) (w 0x17ec2e6880308da 0x1e7440281a100a2 0xbac1058d23041a 0xa2249dc2ed032e)) (q (w 0x2cf406a855d1716 0xbac4018aab01e6 0x1b6c3ce81a11016 0x17f402884910d8e) (w 0xbb440888050bf6 0x31345ad8800931f 0xc8c14486df0eba 0x125425e84bb0276)))) (q (q (q (w 0x13444c785d7101a 0x204428988130b82 0x15f436382290db6 0x11cc39b8491132a) (w 0x17ec49d881505ae 0x68440580510bfa 0x279c3ce88050ffa 0xbac1058d23041a)) (q (w 0x31c41768197055e 0x55409041a185da 0x11b461742ed8dbe 0x2af23aec0f30a27) (w 0x1d8a49dc0cb01a2 0xbb41b9874f0eba 0x1442fe85fb1a82 0x1da4102820105d6))) (q (q (w 0x6840cb875f1726 0x1d7c54482f706ae 0x6840cb83c1075e 0xbdc6a082ec8ebb) (w 0x81445d88811726 0xbac3b283b30402 0x263e3ae81a1032e 0xd3c4ef8ce71225)) (q (w 0x1c8458488bd0276 0x27940f880bb112a 0xc8c02d89a712b6 0x22046548a891286) (w 0x1c03d87650766 0x6841758051131e 0x21451947218eba 0x170412982868ebb))))) (q (q (q (q (w 0x239426988f8931f 0x29e600a8abc93bf 0x81409c8a270022 0x543424aa18402) (w 0x8141008a270022 0x4400a86c2944f 0x133a555c8db0016 0x32c5fa43418682)) (q (w 0x21c176893b134e 0x97c4df4b5b9726 0x22525b4c00d12d6 0x230c5bdc8a717e2) (w 0x22842bf88a497d3 0x30be1ae850897eb 0x144e2fe85fb0a25 0x2d6a631c0e7050d))) (q (q (w 0x234c0438aa1053e 0x65c0d087210412 0x144a633c94305d6 0xd5c1b988b101e6) (w 0x24ec1d288c10f6e 0x21c5c98c67022e 0x82439082eb00a2 0x8245d581970342)) (q (w 0x14639081970342 0x15520cbc43d123d 0xb344e141a18a6a 0x1c862228b8c85d7) (w 0x7bc5d5c6d5074d 0xb8416f8a6898cf 0x34d60288a7a98db 0x2b026a2c20b19b9)))) (q (q (q (w 0x10f45354ac1841a 0x35261e585609a8f 0x352e21e8473123d 0x146424a8b9f0bd1) (w 0xefc2914b9f8bf6 0x30fc0ba8c028a47 0x235c2bf88de987f 0x15fc50e48db91b6)) (q (w 0x4400a86c312fa 0x73a46fc8db0016 0x1a02034c53b00d2 0x540934d4d877e) (w 0x353e256800b0022 0x4826a8c2250f35 0x4e40088d53802a 0x355e1008c3c9aab))) (q (q (w 0x23ca6acc3f70b49 0x22d26adc8f70afe 0x31b26aec7bb08de 0x28942a64d5f829a) (w 0x17ec24a84d30ac6 0x35862bf8830944b 0x358e155820505f1 0x16c2370c6e11891)) (q (w 0x35441434c4989a6 0x12820a8c03102a2 0x17ec5244d658bb2 0x17f42fd8b409493) (w 0x26fc1a78aec8bfb 0x2fc2576c421084a 0xfe42e14b41886a 0xb46994d678b36))))))))) (q (q (q (q (q (q (q (q (w 0x8bc11285a49a67 0xb2c05182869ad3 0x134c5cf40a3845a 0xf2c5d04b9f8afe) (w 0x35ae0f085569743 0xa1a36ec6dd0aad 0x55c1424d6d819e 0xa240a98d509adf)) (q (w 0x2d1c33a4d71850e 0x25a433a4d738c02 0x31d467346758922 0x155a6bac4f312d3) (w 0x35de10684eb89d6 0x17126bcc2051929 0x13bc6bdc5c118e6 0x67c6bc4d7d8556))) (q (q (w 0x35fe15585c09af3 0x9d26c0c0d50e35 0x1c442b14d83843a 0x35fc1548d4e8e23) (w 0x33ec2834d7f8b82 0x3443bc4cfb8302 0x21c6334d858196 0x4400a877898cf)) (q (w 0x361e3c6800b0f1a 0x54008800b0d89 0x2c09148cf919e 0x2c3e84d89802a) (w 0x362e44280150022 0x363644381451039 0x51425e89a919a1 0x363e2a785c09353)))) (q (q (q (w 0xe84589cb1312fd 0x4c00b83070032 0x12f26c8c00d060a 0x8740a282bb14b2) (w 0x1254079818b0f8a 0x1f643428a3b18f2 0x28d434386a50d8a 0x20e251dc12f13de)) (q (w 0x1b43ac83a500e6 0x29660eb81dd0316 0x1dc446183a11599 0x12f425f84950646) (w 0x87407982ba959b 0x21143d988e50316 0x19444bc8619159a 0x2b361778a590c9e))) (q (q (w 0x125452c890d0979 0x205c417882900a2 0xb4c62d4a59959a 0x18e44ac810f00de) (w 0x51c03080510cae 0x193231cc119027e 0xf2c1e3835d077a 0x1b9463e84570976)) (q (w 0x12540a386390d82 0x20943ab882901e6 0x1e7c40b882f1032 0x221a31cc03b1046) (w 0x25640368073074a 0x3cc15d8671130a 0x23944648a41043a 0x21143d988650ed6))))) (q (q (q (q (w 0xbbc0a28143027a 0xa1231cca590c72 0x243c25e46c1844e 0x208424a818b028a) (w 0x10cc459883d115a 0xef41b246398c72 0x115c0c483c70762 0x25e44e582bb18fa)) (q (w 0x209602880f30c9e 0x1b403983a51111 0x8740a2882503ba 0x22fc47688af00a2) (w 0x238446688471056 0xec31c87b50eda 0x7402887f88c73 0x232605b8260904b))) (q (q (w 0x57c51d823d0016 0x5411f8638921f 0xec412890f0122 0x5434886c08c73) (w 0x12545d0490f8012 0x34cc57486de94b3 0x2b343488a3a959b 0x7cc31c890f0206)) (q (w 0x11942e685cb0b92 0xdec62984e709a2 0x122c2e084f10642 0x82c6c88d670b52) (w 0xbe42fb85c316be 0x112231cc9c30b9e 0x28ee649890f81aa 0x4451d823d1191)))) (q (q (q (w 0x139c31c8007001e 0x122c2e085c309e2 0x173c2e485f71ace 0x2d7c17c820b0b52) (w 0x18e617c8d8f1386 0x3032464c2851a19 0x1c4c0eb4a3b89ce 0x12540a287138ac6)) (q (w 0x98c10e8a3b0d0a 0x4846a781f31192 0x82c4f3818b0272 0x233c2e787c900a2) (w 0x440058a1d0b96 0x164c2ce879b002a 0x270c31c857d0966 0x18e617c820b16be))) (q (q (w 0x12f42b184d11889 0x12540a2892f0e2a 0xad434286710cde 0x1440e8818b1476) (w 0x279a464c21d04c6 0x172c46788c91932 0x48c171865b059a 0x4846a785c9143a)) (q (w 0x122c00a80110016 0xb9417381390b52 0xa142b748c98c72 0x5400581211192) (w 0x16a424580110f36 0x18e417282e70272 0x12bc25885509193 0x17042fa8558959b)))))) (q (q (q (q (q (w 0x2324106863909e6 0x18e624a88ac8beb 0x2326440835d114d 0x2ba602882ef102d) (w 0x173c2e389a90cb5 0xa942b7851714d2 0x12542de854f09a2 0x2c34384e70d0a)) (q (w 0x12c42e48011002a 0xaa42968535119e 0x9ca2e3c5f50556 0x26a60a28cd11576) (w 0x4844f38c6903d5 0x4e4008800b0246 0xaa42588535002a 0x2aee2e385f50556))) (q (q (w 0x87417784951351 0x26a42e7865a9353 0x2aec0e88c0d0d0a 0x233c2e486870b8e) (w 0x353c00880150016 0x145c29685350ade 0xa94154828d0962 0x1baa296c5f50556)) (q (w 0x5c4272838107da 0x14242b385630692 0x26a40eb84bd0982 0x24bc4c284950316) (w 0x197c5228663155a 0xbbc0a2821d04e6 0x171c2e58ac28b8f 0x28742e7865b0dd7)))) (q (q (q (w 0xbec3428abb8b92 0xa342d485430cf6 0xaa415582a50ade 0x1bac50e42fb8bea) (w 0xa342d485430b92 0xaa415582a50ade 0x173c421467b8bea 0x128c42f88cb0cf6)) (q (w 0xaac15482fb0016 0x2aec46542fb8bea 0xbec00884a310be 0x15bc14685a90a86) (w 0x17d415482ab054a 0x172c2e388ce85f7 0x173c32d85c911ae 0x54251885f1196))) (q (q (w 0xa342d4854305f6 0xa9415582a90ade 0xa940e88a3b0bea 0x17d415482ab1a9e) (w 0x8246958a6885f7 0xaac15482fb13ce 0x58c15642fb8bea 0x4ec0c081ea8947)) (q (w 0x17d6039888c8adf 0x19ee40b818b1055 0x14b417d820b0aa9 0x33444ed886285f7) (w 0x14b624a803b1352 0x1824375c43d1649 0xec41f877f10bf 0x24544f98b2490c7))))) (q (q (q (q (w 0x1e524d4c03b117a 0x217e01d88c310be 0x1a944bf846d0fb1 0x54005897e9577) (w 0x14b445e4ac38022 0x14b641f88bf1186 0x7b21c3c051070d 0x2d7e003802d0352)) (q (w 0xbdc2ab4ba182c6 0x31a62f98552988b 0x2b0a64cc0110031 0x2c3424ac39176) (w 0x359e4658011002a 0x5140eb890b070d 0x20fc45f88bd0316 0x301457488c31046))) (q (q (w 0x14b641f80510a5a 0x242e6228c6905f1 0x18643a385ad0979 0x14b40eb8651130a) (w 0xec45e8495028a 0x14446288c31046 0x303441f88bf0316 0xec41284a103a2)) (q (w 0xe1c2d584bc8a5b 0x29144b986190ac6 0x5140eb864f0ca2 0x22b40c5821d092a) (w 0x22cc41e8821116a 0x28722d5cae9115e 0xbec29645ad802a 0x7cc2e485cb0b9e)))) (q (q (q (w 0x14b64858209041a 0xe9428b83570a0d 0x3545a08894943b 0xaec10882870176) (w 0x193c32889791332 0x269444a4c0580a2 0x2ec06a84951772 0x132c1448211117a)) (q (w 0x30140eb813b050a 0x62c3d6878b01e6 0x22fc462880500a2 0xec46188a7107e) (w 0x17342e782fb0a5a 0x31142e485cb0942 0x14b6485820903e6 0x2ee44468bf110f9))) (q (q (w 0xa2405d80d5074a 0x1b409d835706ba 0x1afc4ac81d708ae 0x19c433989850d5e) (w 0x31a60c580510076 0x124430484131145 0x194432a89990d9e 0x13245dc81d70646)) (q (w 0x2d9c05d80d50276 0xaec1088287050a 0x62c028803b18d2 0x195c4e0828498d3) (w 0x18245a985ff0422 0xec634846d0f76 0x1dda4e0c18b00a2 0x45c3d480bb1682))))))) (q (q (q (q (q (q (w 0x195c4ac806d12b6 0x18243a285ff1332 0x3a407987bb0f72 0x2706028803b1382) (w 0x514499c9330bfd 0x1eec3cf87b30c12 0x87447c4c698076 0x1d1c15d89db0c12)) (q (w 0xec327898512f2 0x5144734d8f80a2 0x6ac42f4d919062 0x184c37f852b1352) (w 0x115415c809905a6 0x2ae417f835b06c2 0x296c5a986bf12f2 0x3644304894f0e86))) (q (q (w 0x25640eb81190042 0x31a423680f31b1e 0x150c0c589c1181a 0x1e42010c0510076) (w 0x1ed4304846d0dd6 0x177c028802111de 0x17242e584a105f6 0xec412820d03e6)) (q (w 0x242c10485cf0a5a 0x2ffc41d4021988a 0x2662648c470646 0x3542f28a1b1925) (w 0x26442282231076 0x1a9c35b874114f6 0xbbc57486c71646 0x1dfc431843d0bfa)))) (q (q (q (w 0x20d442687eb0cb6 0x84423884b0f8e 0x17242e584a105f6 0xec412820b041a) (w 0x242c10485cf0a5a 0x3ac62d4021988a 0x84416982cf16a6 0x16ac5b388ad0c3a)) (q (w 0x75c037813b0996 0x18242ff865712b2 0x22d43d5818b00a2 0x20f442b88a90ec6) (w 0x173417d8021115e 0x31142e485cb0942 0xec412820d03e6 0x242c10485cf0a5a))) (q (q (w 0x14430187468043 0x75c02381ae8133 0x1445a8404783ba 0x6ae04081f08233) (w 0x9e20d7c3fb0b4d 0xd6e02880930436 0x224a126c3cb0499 0x12bc2df452d8b9a)) (q (w 0x13c1ba45ab8966 0x514470437580a6 0x1bae0ee89591056 0xbb237fc51919a1) (w 0x115a431c9f513fa 0x24d42d8490b9862 0x11c623884d8926b 0x14a24d4c55b18f1))))) (q (q (q (q (w 0xed62a683b50362 0x14a62658a6709f1 0x270614a82910c2d 0x14124facbf50b61) (w 0x29bc2b149fd955a 0x29be4cb834094cf 0x22525a8c37318fd 0x3e44b54a2d945a)) (q (w 0x30c6028892292d7 0x334a634c52f0aa9 0x18f42934c7f829e 0x14644fe80988a4f) (w 0x31ae63585fe99a7 0x363e10382030fa9 0x155a6c8c4d90979 0x7b40168d939252))) (q (q (w 0x3a44d34d9583d6 0x3a408b4d978176 0x140422b4d998176 0xfcc2c645018bda) (w 0x4342f583850696 0x43623984910bda 0x1d841c2c3c11129 0x1636385809887e7)) (q (w 0x170a6cdc2091459 0x2c926cec5970552 0x349c2aa4d9f9a0a 0xe141d8889f10fa) (w 0x349e6cd88950ec2 0x270a6d0c5d3162d 0x24a26d1c251049e 0xac45ab4da5805a)))) (q (q (q (w 0x4ec0f542b180a2 0x36a62368c7c9b4f 0x7b26d5c3ed0b21 0x3dc5a94dad80da) (w 0x2ad60288ab49b5f 0x364a6d8c21d0231 0xb4c3084db396be 0x13041a484e49b6b)) (q (w 0xd6c08c44e5897a 0x1442ff86670436 0xa5409e827286b7 0x1ea46828b44852b) (w 0x14444a86050076 0x1ea26dbc8a51076 0x9142f54db985ae 0xb5c239810d0232))) (q (q (w 0x1b3c31b88530f52 0x18143a189a3129e 0xec41d8da100a2 0x36dc2d488a5112a) (w 0x11ac2f5410d8ab6 0xad40c18bbe848b 0x10ec21b83b70bda 0xe14592873512f2)) (q (w 0x214c27d89230e86 0x181401d8051112e 0x28221c2c89508e6 0x1e1a504c0510316) (w 0x22743b087a9070a 0xec44a86051412 0x4346dc88a1043a 0x349c400881f1076)))))) (q (q (q (q (q (w 0x34840a0410d914a 0x2d610d80b50c2a 0x4321c2c45f113d 0x36ac2b34d218b92) (w 0x1c7c24b8da18ac6 0x184430b86431b57 0x184c0c48dae8c87 0x159c2c0809507a2)) (q (w 0x1443a18a450ac6 0x3dc296467d8cfa 0x2d40fa87608a5b 0x1f4c44b8853003e) (w 0x2afc13b4daf808a 0x75c0ef8daf1b6f 0x36be0a280510572 0x7cc26884d30709))) (q (q (w 0x7c01381dd097e 0x7740f9845e870b 0x13442698023113e 0x1b6424d84bd0982) (w 0x2d41c282771382 0x22746d781890306 0x1443e9889710a6 0x1b46cc40b5828a)) (q (w 0xae40ef8db708bf 0x28fa24dc0510316 0x6240c18291070a 0xad414a827304f2) (w 0x1443e9889710a6 0x87405a4385828a 0x186424d889d070a 0xd6c4bc86570cce)))) (q (q (q (w 0x5143a185ff0e8a 0x2afc1c340b580a2 0x125c2c1856286b7 0x1ea21c2c6d70252) (w 0x50c1c2861301d6 0xa540c4818306b6 0x87455a8a09056a 0x291433385c91142)) (q (w 0x2d43a185ff12f2 0x1443e9889710a6 0x349c400881f1076 0x228c304803b021a) (w 0x172c44e40b5912a 0x3484450821d1412 0x200401d881f1076 0xbec44f860b1a4e))) (q (q (w 0x2d644a810d016a 0x1440d9818303ad 0x2d4c22f81de852b 0xd6e02885ff0cae) (w 0x17fc3338b8f070d 0x126e02888a30c12 0xeec37d864b0659 0x182c25f83b5075e)) (q (w 0x19a405e829c865b 0xcb426b863f008e 0x91c0a281dd003e 0xa341ad818b17de) (w 0x1c1414a838704f2 0x248c32b86670c32 0x227c30585ff0e8a 0x87424d85a905f6))))) (q (q (q (q (w 0x214c0a28d211142 0x20ec02887d3112e 0x177c6938801103e 0xb3444a803b021a) (w 0x290c0644047816a 0xcb62e488a0853b 0x207c01d88950936 0xb721dac10d1076)) (q (w 0x290a16ec67701d6 0x1b6406486170496 0xe14317867d092e 0x117c04981db0366) (w 0x29143e9889710a6 0x24642ff86570e86 0x14410e8b530e8a 0x2afc15840c98c12))) (q (q (w 0x8745a984fb0192 0xa72064c60900a2 0x6cc31686110496 0x24c4ac80050c1a) (w 0x225c4298d8308be 0x17fc33386570fa6 0x14430487451232 0x32444e852d157e)) (q (w 0x874028860916a6 0x160c30b40059142 0x25424b85650db2 0x1d0c52283850cfa) (w 0x2e3c5ab409380a2 0x60c1c286130126 0x874002818b0312 0x50c09e85c91142)))) (q (q (q (w 0x18243a18a45076a 0x1f4c44b88531146 0x200440f883b00a2 0x225401d810d1a4e) (w 0xcb2002c047016a 0x36aa049c81f043a 0x7c03c40c98db2 0x5bc0ee83af0782)) (q (w 0x62406486270c2e 0x9e4123835b0316 0x1f4c44b829504e6 0x199c32b8743148a) (w 0x1e630580510bfe 0x14422f848303b5 0x185c16987a88193 0x138a0b7c7d3112e))) (q (q (w 0x6cc0db854d069a 0x18fc16e811e8367 0x1c7c6d0852d0366 0xac4123816f0dda) (w 0x1f4c44b8b530192 0x227c2d485df103e 0x17fc32b8a4505f6 0x1d0c04989230e0a)) (q (w 0x2546c140c980a2 0x125c36c8615048e 0x190c12585630aca 0x3240c581890306) (w 0x228403c8143027a 0x291433380931a42 0x225c42987430bfe 0x207c41d80510fa6)))))))) (q (q (q (q (q (q (q (w 0x16a405a803b0bbe 0x182c6938801008e 0x43400282fb113e 0x1cc43e4005912a) (w 0x190435a8440808f 0x155c29b8c1680f3 0x62c15a40938aaa 0xab461c8cda816b)) (q (w 0x3260ab871b050a 0x329a086c49519a5 0x159a0b7cc1104a6 0xab465141b3892a) (w 0x13d41a985c2836f 0x2dc214acc210b3a 0x1c04295429d82fe 0x1d0c55c85088563))) (q (q (w 0x95414242dd892a 0xd7455b432d84a2 0xd6e0a68c78869b 0xa94273820916cd) (w 0xed62178cca870b 0x1592220c3cb14c5 0x12c1b244838796 0x125e1e088f68097)) (q (w 0x23ba1dac3b50921 0x105224dc3271262 0x72271c2fd0602 0x1b409d81d303de) (w 0x70c55341d383e6 0x10bc3b941c38396 0x34721dac3b50922 0xed4296cd1f08e6)))) (q (q (q (w 0x18561d88770876b 0x180c4604627911a 0x12442358aca8c5b 0x18fe23586aa8c5f) (w 0x3622321c46b1735 0x3032334c1390022 0x11b4186467782ea 0x23b43da88690fca)) (q (w 0x5141938930861b 0x16b646b85ac8cfb 0x143e02d850f17d9 0x126e47c849b11cd) (w 0x22c235acb1b12fd 0x1d8a36cc8f708d6 0x1832380c77508d6 0xe5c22b8453012e))) (q (q (w 0x1e9a03ac07700ea 0x31e203bc87f01e6 0x129c2d7409782a6 0x139c2e243978956) (w 0xc2c18284c88e3f 0x1f966a88b668617 0x23bc457842f0619 0x27061c98a4a861b)) (q (w 0x3262521c3b10e9d 0x31e2553c00b002a 0x29d44774ab782f2 0x12e1be804a94eb) (w 0x22fa1becd690b85 0xd743da4abf9192 0x5c3434b1b8f4e 0x4ec4994b71801a))))) (q (q (q (q (w 0x115c5ce84549737 0x2ca60a28b28973b 0x4400580150d49 0x2c00a868a97db) (w 0xf2c2b34c178022 0x11ac4574c39843a 0x165c4b74c9991e2 0x3d407b86129947)) (q (w 0x332e2cb85c081eb 0x154a241c2110905 0x126c4474d218396 0x349e0a28d188937) (w 0x23ba6b4c13b070d 0x362647888eb05f6 0x21144248c491099 0x36661058d4e9893))) (q (q (w 0x368617382e51555 0x23f43dd8cb31169 0x347a6d5c84d11de 0x23da6d7cd1d168a) (w 0x23aa6dbc60b0c0a 0x19b26dcc8490316 0x181468e466d8316 0x36f603987609b77)) (q (w 0xbe26dfc1b90f65 0x2c3ec4dc18416 0x305a6e1c0150022 0x82c0d04c1791a6) (w 0x1e1421e888e9b8b 0x372648b83af1b8f 0x21326e1c8ab1b85 0x10f43a64dcb887a)))) (q (q (q (w 0x12446e383b10ee6 0x20ec58b82b69b9b 0x2a9e3b48aa6962f 0x373e3cc843d11f9) (w 0x1dfa6e8ca031649 0x11cc3dd4dcb9b96 0x1e9c23988909ba7 0x12442358d1c9bab)) (q (w 0x23dc23987b69baf 0x1c041e086d89bb3 0x37342358dce8db3 0x1e6421888a49bb7) (w 0x374e6e988fc9bbb 0x25a26ebcddb1bad 0x4cc0ba817d1806 0x37242484c038546))) (q (q (w 0x376e5018d9e9b93 0x1d8a6efc4310f1d 0x16b26f0c87f00e6 0xcb463c4de39642) (w 0x21fc5dd888c9bcb 0x22ca6f3c87d0f4e 0x22dc3eb88b10cb2 0x196642b88b50f56)) (q (w 0x22944518bf50bd5 0x37ae245879a9bd3 0x24645a485470b5d 0xf043804ded8e8a) (w 0x24641f8844c9bdf 0x134c49b83bb0706 0x23ca226cb250e8a 0x18fe47b88b10c7e)))))) (q (q (q (q (q (w 0xa2421280350d05 0x31340938bac9be3 0x2cec19c8b87019e 0x31543174c4d9732) (w 0x37346eb8701116e 0x15dc3f18b8c8c5f 0x130c2bd47018ad6 0x16dc26447e38b82)) (q (w 0x13146734df3883e 0x1f8c2b48df30836 0x15a6380828719be 0x1f8e140841b099d) (w 0xa246fac4c50849 0x15b45c685c10fc6 0x15a638085690aea 0x1c061058d2105f1))) (q (q (w 0x113c21184c50aad 0x15ea3f1cbe10416 0x1b642484be187f6 0x34865d684228db3) (w 0x1f0421485731281 0x174425a8b3b0672 0x33c06b81268853 0x1fd46f18aaa81af)) (q (w 0x378e1ab8462824f 0x37de152898f12d1 0x22746fcc18b1265 0xdcc49f4dfb9076) (w 0x286a6fec15b1a1e 0x37ec6fe81610bca 0x944113839503e6 0x526fec13b03a2)))) (q (q (q (w 0x33b41bb40159766 0x2cfc2ab43778942 0x1e6c10583771bff 0x113c1fc831f0636) (w 0x2b42128421069e 0x303c145800f0152 0x2aac21e812686ef 0x3414398889287f3)) (q (w 0x2c844794e01914a 0x1f046904e0391ee 0x62c4784d218672 0x2d4449f4e05909e) (w 0x2eb44a08b8717ba 0x13e425a83390f82 0x29d408688f48f83 0x23f447c88e711de))) (q (q (w 0x56c687410d909a 0x12d4690493f981e 0x17945308c929283 0xd464945e5981e) (w 0x25a3efc7df181e 0x15fc2f440978266 0x1d6428c81b896a3 0x1db43b787710eea)) (q (w 0x27ec6a287e48373 0x380c47a47e5854a 0x176c4a08e00975b 0x307a5eec5d90942) (w 0x25a427a831706a6 0x307e1528b67044a 0x24ac3b78b371241 0x54c3a54c938ee6))))) (q (q (q (q (w 0xa8c10682f90266 0xa8c0998d749a43 0x38060bc874a9aeb 0x3702703c3390845) (w 0x2c5874dc185ce 0x2c6a94e098f36 0x826a9c0110272 0xe5412985f70a9e)) (q (w 0xd3c2274e0b85ca 0xbe2227c421084a 0x38361428b6702ea 0x2b42b8872107cd) (w 0x1fae3f5883c8e43 0x3132707c2a50ad1 0x2adc2ac4c4d87b6 0x384e6ba87e49c23))) (q (q (w 0x2c7a70ac3c10ee9 0x2e6a58fc0330836 0xf043b44b9b8316 0x38662738ce69c2f) (w 0x386e63d825d180d 0x329e4fd8ca718f1 0x34a65b38d2918f1 0x23cc4758d5b0e5d)) (q (w 0x102e2bf840a9c3b 0x238c47488e511c2 0x38861058bb29c3f 0x132a711c5191691) (w 0x2f62712c15302fa 0x1a1c35286c508e6 0x2e8a713c97d0d16 0x38a649186c7076a)))) (q (q (q (w 0x37623d8c7b117d9 0x1c8c5928c930782 0x10bc5164bed9246 0x1122516c5a917da) (w 0x25bc7078bfd0b2a 0x113a6ecc5d11c32 0x8a42bb879b063e 0x37d2707c0d5050e)) (q (w 0xa1c14487010aee 0x376a715c0d51c1e 0x35dc7158e2d8ba6 0xe45204e2f9bb2) (w 0x124c058850901c2 0xd5c2cc857b07fe 0x1f44af83a90642 0x33ac1e183cd0646))) (q (q (w 0x34454b8b2d0826 0x8fc11482870176 0x1a9c369863316ba 0xe62fe86c70dde) (w 0x2c610589ff05f1 0x18a401c80e1946a 0x2134235847b14f6 0x1d64423883d1076)) (q (w 0x210441a8837109e 0x38bc02888430efe 0x37647158d050896 0x17445ae85d31aee) (w 0x82c4ff8c068073 0x8a41e6c5a91bd6 0x166601c81d1132a 0x1c69981030939))))))) (q (q (w 0xa241ed8161106f 0x2d7420080d51be2 0x1c0470748439c52 0x18a42e984f71bb6) (w 0xe40e885991086 0x18a60988a708b33 0x18a42cc805101c1 0x2d7401c89950452)) (w 0x3983a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,117660227911766),(5,1026919682631073927),(8,1026919682631073931),(10,72846451628415734164816019),(12,80273610948624),(14,95663820357678),(16,16980517096),(27,64987400504012844940984455),(28,41875611089501858127774362571073372207),(29,95),(35,7896134252353080664079),(37,32040223946947669726396443),(40,516155),(44,139100570378413),(48,16616688715103144019930474951534026758),(50,139104396075184),(52,5111761502068765495178037701197962),(53,72846193198358316763701416),(58,64640729241524933835080174279869087759),(59,981897973699403803),(60,2434136767347830231678982132613144),(73,75264524628591470422917293),(75,8929264565456276480169),(76,1909594969065898043),(78,11585118260682304167978),(81,6936818046012461760659),(88,16174743725),(89,25577393810342749760629556947743772732714110763015),(90,94904624722236330264117295),(100,8523269561548874842287),(107,1022435325195247754),(115,14429921343),(122,122407096840672632358789126),(131,15503843463),(134,41875712504042078808148148795432960094),(140,4722789854223926706202),(143,29922832695026112912244742),(144,873790146729820294),(145,873792345753075846),(146,873796743799586950),(147,41875712504023942633178390457624281144),(148,14905419600110310195234),(149,873791246241448070),(150,873793445264703622),(151,873797843311214726),(156,107214464712872),(160,13208413748962376736809),(165,10847144907794660253702),(168,68915671629080378624761991),(174,819750800968704134),(175,1035927981531660455),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(182,38690090808160015501213752),(183,5111783787408652626005323712716967),(187,1053944579802652841),(189,111225898316026438285582384),(200,2028384577127457100133599765872650),(202,968387731553378443),(203,36574286124867378768969753),(205,121510666379468),(208,139104395591853),(209,282281160255261575416230772770),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(213,96218677297287),(215,1135043461982658745),(217,13651108587333000773682),(219,8633913992795529773222),(220,7342856271450572102912474077323280),(221,124523344187269095199424524),(225,1121528813870096557),(230,8744666513181148037259),(233,423372453121941519),(251,7342811698350990658017191619158063),(253,139100435464246),(273,18582342366498421890572724843370519975576434993427417890308121),(282,837769598330101906),(283,1089973376620331187),(284,1089971177462849682),(285,1089973376486105234),(286,1089973376620322962),(290,114852675792886372848328764),(294,111829918476942290041921591),(303,100615448510550),(330,626472924366146514227314466984),(334,1040455771153162409),(342,96768768655499),(344,2515296122368525333366585419956258),(345,8744810635517526139046),(360,1049465171377447046),(366,316947410622438425180424880170),(373,132503500611645),(374,7158165463547801387146),(376,1751934893556154414),(381,16980582641),(389,15571148995),(390,41210976791878305329831500558063296590),(391,14794739153262386675778),(392,564559297457987292910505312390),(406,103916131229862),(407,6937391252185562137352696987500616),(410,6863008549519725232191),(411,623996742093032377857938645192),(416,8523413693231168536710),(417,1035941177416278150),(418,8486466158039662133442),(422,109411771653779054783848495),(426,8892371093803075444872),(428,2028466290842674116885172300431366),(429,73146875104243433854066857),(431,1135037413930541228),(433,12175256455500821782538),(434,262473514573395310948597170186),(438,74962330022141614280065170),(439,8523413684433464967302),(440,12618009843415447429145),(442,584376614251204040031361687691),(443,2810231495336879599418366389251908814874394774),(444,1053962173263995018),(446,623997043402050974995499638963),(447,1630361895557636173),(450,75264524651093524567433384),(451,11437499272096421175334),(452,7627077366491404415415201427030093),(453,91280836185372636932784142),(455,7932883658303880609855),(458,103366375415984),(459,1693423836756484184),(461,9187564045974489211056),(463,7600842269375960531078),(465,128107534688406),(474,871585959134056307625420374103),(486,75264524430417142960513192),(488,12470404365078758055954),(489,282280555275775397087943393298),(496,1089990970954121427),(497,65894427117316265315844242),(498,1089988771796639890),(499,1089990970819895442),(503,4237315833064303522959802078134545244209348674),(505,14362222678),(508,343045836832964138050997388142955528126489),(516,96217066496016),(517,940873120095347694268727517244),(523,9297996783847455662247),(532,614091710584567811828033904790),(533,122408203798455938494070850),(537,981884786002575423),(544,111830250545370408986271794),(549,16644776150),(550,1427416492866838577283415079489927483971092542),(551,1117010919316668566),(557,117659959222411),(558,118211392954503),(559,1812127759),(560,968382784086392978),(568,170161290163813531935665755039884986646562),(572,309521584070549423609587621913),(573,16913244378),(574,932353984919879819),(577,13651396822657760190551),(581,15369437304),(587,1135039055814991889),(588,194621209362531),(589,337600321879096811397787721985908256784422),(590,824243403734728790),(591,16242229475),(592,16242262243),(593,69519950035413760782459014),(620,2454431560583041301546289728946210),(621,1022601038604063690028279857239),(622,2535600816102142132265419658395682),(624,7627077366491404415415201427030088),(625,1540282755446235158),(626,891425031574052344718489354278),(629,132506654736553),(630,70126220951343373106135234),(634,1080992019110232232),(635,1117020816129196200),(636,9150666051479267508390),(638,851282596369686674),(640,517286689427102108695301729244003095109658),(647,130305953980587),(649,29319808829433625991946266),(657,2535581007851665233704727221649425),(658,1878064824006098994),(659,2271899778577775211286597128749090),(660,74962256293718159898493070),(661,13429788193594314162220),(662,138552290320477),(669,1135039063399416012),(670,1135039063399415980),(671,132506990739625),(672,14697857120),(692,9187573050424830656695),(695,96768767647783),(696,134704335896755),(700,842273747109200022),(710,1661896989560520763),(711,66196621597651586654519430),(712,13724936103172250435636),(720,1135043461982863540),(721,113262181400639),(722,1135041812513849524),(723,1135043461982617785),(725,16711983320),(726,1089970077414260850),(739,163354646046384696539016463816118745096239),(754,599232499886541710892159123602),(759,1121528813870399686),(762,8929151935873978343439),(764,1035947225669755014),(766,12987052816778924646425),(767,237503102304318),(774,14351864145614343323654),(775,120410415939723),(776,14315123789751604543522),(777,14942159955973048975366),(778,133048558166095),(779,15089887040847405711394),(780,3449191),(781,1035927976296177703),(782,1072111691360620170398830813226),(783,12654745688531666354198),(784,3547451),(785,75264635363109006095352008),(786,1135039612953886923),(787,133054732320865),(788,9298244482926741192873),(789,3514641),(790,131950053400672),(791,871585959134110393703982702686),(792,3514649),(793,3547417),(794,3416349),(795,3514653),(796,8486484121854260568154),(797,14499591230488700059682),(798,14647165183078376472610),(799,343044839871496550299525007243483502272534),(800,14499591248083033849922),(801,316950433269001833483510202428),(802,1053944573828915243),(804,38689906390261073732845630),(805,3187015),(806,247614002861602096447494873094),(809,166584602312766),(811,3547439),(812,480520577804869152488502212512459199807551),(813,837768498281513018),(814,13893157015),(816,1914089222441615402),(819,3547447),(820,1026919682631098536),(821,3383611),(822,264937908971150434294726705166),(826,2596457950851484390714305753579580),(827,70126220951324129169359015),(828,14647165200672710262850),(829,8633913996085943459883),(830,21269980674613375623865864887892107311),(831,2028448957264014187361744988487686),(832,14942313105852063088706),(833,8486470663288824971398),(834,1035908187906162790),(835,1089951383434608754),(836,15052993570294320398402),(837,1080944184179867760),(838,16617094442534865912609816581914107919),(839,9187564043226314367183),(840,9187564044322335940742),(842,13208765036330985783399),(843,1080963977804906559),(846,3481935),(847,3514703),(848,127558852821031),(850,80273610948636),(851,3383639),(853,2596433184796368979650289248952342),(855,3514711),(858,113259496685702),(859,3383643),(860,2842935),(863,3514715),(864,828762948898177171),(865,1116972981198831736),(866,1053922586415644778),(871,3514721),(872,15705358563),(874,136355079839911),(876,871585958838962445641595994200),(877,3383655),(878,5111781311226231937892171847663784),(879,873799495061913738),(880,1035947225669820618),(881,1089999768255258822),(885,6125867125761139547940346212507662),(887,3383659),(888,69519986937908557633470598),(890,128649974784079),(895,109412398870107956040917039),(897,94905289007684416478355482),(900,3088753),(901,3481969),(902,136347495702607),(904,316950433269082905973854011442),(905,2353044269853599608671035514503206),(906,3449203),(909,1040432681274695830),(910,13761568335255637671942),(911,1121528813870317752),(912,616567287619954868033043226803),(915,56524034363530048621887623),(916,118209245298823),(919,13651113095330943262770),(920,563003285842886718),(921,119860592648282),(923,37783211944479808920453149),(924,2535600817008984079946625629782072),(927,38690090862203211029659704),(928,3383667),(929,228707009282110),(930,230906032537662),(931,233105055793214),(932,316947410474810426097557692478),(933,8929075413172348158118),(937,94905288935628472513347613),(942,113811198763143),(956,80273610948632),(961,9298280542513307254996),(973,1026919683100868776),(978,190773858123838),(984,98967590600732),(992,5030636817228700979763500968902807),(994,819735405792378934),(996,837749804301860922),(997,38689574245281106435366974),(998,8486331036855090684078),(1000,927821796849270862),(1002,963869287847886934),(1004,981864992377716826),(1006,16106913871),(1007,599232500034174211926862971030),(1009,5030634338628354797888050981822614),(1010,75264524637584925044097192),(1011,963870387493060671),(1013,119859250438202),(1015,284757342233196325944452268058),(1017,1053962173465329862),(1018,1135006073687965820),(1042,102266259095598),(1051,65893320186555656523800662),(1071,1089937637928304702),(1072,1135039612953886924),(1073,7158178974896976429231),(1075,1121523315976560841),(1077,136905372827849),(1081,1085496714625147046),(1124,981897975645864011),(1127,1053941280395296874),(1133,1135043461781430389),(1135,76171477310752275358351477),(1151,95665095704625),(1152,103367400792108542938767439),(1153,196819561537603),(1154,196819561537571),(1155,118761685925959),(1156,1089990971155439762),(1157,1906774311216278323433512003518490),(1158,2941231),(1159,977397680795213975),(1160,113813010866315),(1161,1117019159009239136),(1162,136354877718617),(1163,136355548889177),(1164,3449209),(1165,118761685901447),(1166,1085494518957400233),(1167,36574286124867380446748728),(1168,13872496542763753201752),(1169,227057741840446),(1170,120410952851598),(1171,194072393007166),(1172,1049465169229701254),(1173,131956831207521),(1174,2028448957264014187371642338213922),(1175,3481959),(1176,316947410622438425180156444710),(1177,38689094494803559316799526),(1178,38690090862208708990451768),(1179,36574286196931022201487422),(1180,118211594215559),(1181,7158160955548516860042),(1182,100615380738099),(1183,599232801343219834510948515926),(1184,74962256293718162583183510),(1185,13892804747),(1186,91277699689437103546294314),(1187,136355548954721),(1188,16643981425),(1189,16644964472),(1190,1080983764853334109),(1191,235304079048766),(1192,113808983547975),(1193,13892698183),(1194,113811266068646),(1195,72544146377539579370864806),(1196,91277847263391892245962766),(1197,118209782169742),(1198,6789226077373867409555),(1199,113813212414091),(1200,14020088512500382261301),(1201,13577348635934796931113),(1202,1040450275608486035),(1203,1044962122311065775),(1204,76171514204269010885206196),(1205,7896048721899419648086),(1206,819733752497750062),(1207,1121530463808970936),(1208,9298244509316563935374),(1209,3449143),(1210,2892123),(1211,2842939),(1212,3416379),(1213,2596457949340327102683570799861789),(1214,1134987379708313724),(1215,80273610948704),(1216,981863339888590894),(1217,8043438020307035308110),(1218,3481903),(1219,657604169670852686),(1220,119861331779735),(1221,78621524475950),(1222,1053937981860438159),(1223,9187523484988258820246),(1224,56826413423925238221193367),(1225,1121528813870399654),(1226,76170812975766242443280558),(1227,127008760782983),(1228,3449175),(1229,38689094494803009225408526),(1230,316943783365179566349508534286),(1231,792729753295634571),(1232,2892119),(1233,3416445),(1234,284755831186615783449415794710),(1235,113811198787734),(1236,6863017558368784269427),(1237,1135006074023149614),(1238,113811266068650),(1239,14315123807345938333762),(1240,136353267253345),(1241,13825351776),(1242,78624410157102),(1243,7932924192900087103622),(1244,102814740168794),(1245,96217603424395),(1246,102816082477195),(1247,14430003350),(1248,16106922063),(1249,132503769120943),(1250,2580791),(1251,842274847359090751),(1252,968374537145409671),(1253,3416411),(1254,27506309415048039130251290),(1255,34760011924706101771681818),(1256,127008023109774),(1257,1135004421198839854),(1258,9187528005075795230806),(1259,16913465473),(1260,16644964481),(1261,136351656714294),(1262,2941271),(1263,9150675058121249792105),(1264,1035945575462789254),(1265,136905573990589),(1266,1040432130981970062),(1267,810743601982406702),(1268,8929260079443331440723),(1269,842269348726947979),(1270,15503745190),(1271,783706608773414958),(1272,1053905541636317280),(1273,136354877939814),(1274,7626810005900735780738608136896568),(1275,134702658117778),(1276,100617059377294),(1277,16711983288),(1278,1914089222441812010),(1279,132503836164269),(1280,517250467903347459517702984790224400875586),(1281,16913219677),(1282,767575416430541658444316205106),(1283,106390195055573523063570461),(1284,38689574254271261716135983),(1285,16174678121),(1286,113647919167122581708537912),(1287,981886983415644295),(1288,136351858475181),(1289,3039547),(1290,16174678125),(1291,132506721845357),(1292,132503567728809),(1293,118211392684167),(1294,13356510176286385987626),(1295,977399330801049742),(1296,1695939),(1297,8486484158686758821927),(1298,20106926480521241346459497879342301232),(1299,8486529193589360418918),(1300,41376927422658410936198717563786805270),(1301,316949224232528776009641082936),(1302,41875590804629673688105881589722628158),(1303,68915929865480813361356946),(1304,1135037413930401964),(1305,113809588076679),(1307,8486321992267675230262),(1308,153521491862228812826698629134),(1309,75264524642109965081100456),(1310,73148055835466941607329927),(1311,2028404384168011861222355525255174),(1312,2170465435547780508135207559380998),(1313,6510207004),(1314,3416435),(1315,316949224343263285846450257976),(1316,299616552599050415966396022834),(1317,16107815009),(1318,91277847263391892178780174),(1319,896376796195283413657660768326),(1320,136345884762167),(1321,138553095626845),(1322,3039591),(1323,14020376746725965987948),(1324,284758551638698843234070356047),(1325,316941063208429071974319644701),(1326,16175136943),(1327,14020628948305098670140),(1328,113810661818503),(1329,13651153631026661179442),(1330,284744949599716521441556217878),(1331,1589834447854518322),(1332,8412526042313250930856),(1333,37782916796574629567627293),(1334,2973999),(1335,8523413693231168536719),(1337,1135039609732268201),(1338,9150639005139001606187),(1339,7158129430352400441490),(1340,4624869764775942602002249773301894),(1341,113262180704314),(1342,118211594018951),(1343,16107815008),(1344,56826413423925238221193362),(1345,64986920929199874894807174),(1346,851283145722814630),(1347,10335928343),(1348,13893189807),(1349,136904768684201),(1350,13208332681418425950255),(1351,6899870505321450553478),(1352,129207314800782),(1353,114852675792886373586575389),(1354,842269348727054478),(1355,29319845722928921511976982),(1356,873797845257437327),(1357,968374534997622918),(1358,132502963724459),(1359,13023977843318680387640),(1360,1026919682966675598),(1361,1035941725024346255),(1362,13651108582383788974135),(1363,98967590600720),(1364,16107814990),(1365,1116991675178483832),(1366,3481963),(1367,103915594293390),(1368,96218677321870),(1369,102816551944246),(1370,11585073225236054728730),(1371,73148609107194111763841193),(1372,3416427),(1373,981864992377716829),(1374,7158124910807975280774),(1375,1053962173397336139),(1376,132503769112745),(1377,98967590600800),(1378,132506990731465),(1379,102266326605882),(1380,131957099675745),(1381,981897974974726161),(1382,1974501),(1383,139104395583661),(1384,1090003058870198289),(1385,16175136817),(1386,62266837853094002950226054),(1387,100067235586064),(1388,7584096284),(1389,16106922012),(1390,9298248997517256466510),(1391,133048558297185),(1392,113809252540462),(1393,11437733460926311882774),(1394,14020088508102268911676),(1395,101167351906355),(1396,102266795712559),(1397,100067235856447),(1398,8412710711340798935190),(1399,932356184748441735),(1400,118761685573767),(1401,102262165159953),(1402,7932942225440269975638),(1403,9150670557827942875336),(1404,968389382498336903),(1405,153521189446297461233054695446),(1406,16107651130),(1407,8412692695292619317442),(1408,100616455241779),(1409,927826744382857274),(1410,113643749955257344492765209),(1411,930969599781064652067789275161),(1412,8597218683924583137414),(1413,85221144526906),(1414,1035929630799093894),(1415,8486326530506415587462),(1416,136905573728361),(1417,927821796849270801),(1418,9335174029561080512725),(1419,777492239024431990288211738674),(1420,136905372786863),(1421,1053955568609878044),(1422,131953878376506),(1423,119310837670039),(1424,37783396492988639521259576),(1425,101167352160403),(1426,4722803383716721393726),(1427,38689094629935189986885658),(1428,108202698242195238399959087),(1429,4612122917624525439038),(1430,84629271881429188815798289),(1431,13356005721448725102666),(1432,136905372786864),(1433,16174096433),(1434,309521584070576447956130922521),(1435,1135040155125456912),(1436,129206845071506),(1437,1040449725517127830),(1438,38689205310399632647012378),(1439,9150634525731381903510),(1440,103367622207080622914215958),(1441,1035925232752582790),(1442,38690238350587407786033181),(1443,209465555796030),(1444,38690238436163497690366014),(1445,38690238350587407987572798),(1446,9298248950787743686735),(1447,113809789468811),(1448,114852675792889122835497020),(1449,38689094494809606832078874),(1450,132503702012077),(1451,38689094494807957900247062),(1452,316949223531480426020239458329),(1453,932346290217803914),(1455,70729023428980979902242951),(1456,15975159621249294188566),(1457,69521204589670402503540930),(1458,118211594469465),(1459,8486331036855090659496),(1460,878302542450212950),(1461,13208413754460270772294),(1462,7584096280),(1463,1121523315976634537),(1464,133053994319986),(1465,1121523315976364201),(1466,70126220951341723301773506),(1467,1121530463808970968),(1468,8671005660219421860034),(1469,103371201321300480420937750),(1470,118210855911559),(1471,7302553858654636807934968194465862),(1472,6936818044362321772691),(1473,12349472829),(1474,316941063208429076372567580701),(1475,1040450275608510671),(1476,136905372827879),(1477,1612380482799722594),(1478,136905573990583),(1479,1117010361103884343),(1480,75264635363083714307678375),(1481,13893132463),(1482,9187568539678377894089),(1483,11811659833),(1484,1040449725516931207),(1485,413510662695571284177535238191),(1486,470969905499491962500187657180306317983750),(1487,2535600816706752625042968336105510),(1488,4746653355894328173782950527434919),(1489,117661569392726),(1490,129204293681198),(1491,316950433268988321583170281501),(1492,4650209049288385189583074884517069763633700946),(1493,1117020814585421966),(1494,5111781311528573523746344162279480),(1495,517286693199637728055689100903967705489437),(1496,1089998115900416135),(1497,132506923172013),(1498,940873120095320660024565923891),(1499,824254399454986286),(1500,127557711626329),(1501,284755528844466903999616098330),(1502,1544798451580813394),(1503,2271899778577775247328590166507564),(1504,2974039),(1505,284758853980834210783664201807),(1506,121510666272969),(1507,136354006196424),(1508,9297942706013082640430),(1509,118761685434451),(1510,1085496718383251629),(1511,136903694131257),(1512,1966286),(1513,118211594076231),(1514,10334953487),(1515,1666456664415027250),(1516,114852565094406983399596124),(1517,8929206035155875692742),(1518,343045836833112708688806724484228232953918),(1519,1612398074985767010),(1520,8966135552649935339698),(1521,100067437764751),(1522,819750800968704143),(1523,1080983771161567322),(1524,103372086783084842814472214),(1525,127558852821063),(1526,41875712504042078660114780110128349246),(1527,12617973809),(1528,12618090910408166268950),(1529,7158160953349493571718),(1530,9298249001915302977622),(1531,9298280542513911234761),(1532,132502963200105),(1533,132498466873393),(1534,1135039612953878729),(1535,12618090910408166268998),(1536,139099898331182),(1537,9298280512273448837289),(1538,412452804664061044500609060021307602845721),(1539,136901815623856),(1540,1040455770549117063),(1541,316950432973853928304224698428),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,9187577558973266985127),(1545,911199133549168778855748345964),(1546,132506923630797),(1547,1080962878159519856),(1548,9187505488733838868674),(1549,34760011924705551143452694),(1550,37783211944483109133058077),(1551,5111783787408652625982783657197736),(1552,1139547610493149365),(1553,842273746773524627),(1554,1612416766616059942),(1555,1121529912375042229),(1556,1135041812513849533),(1557,1121523865061089449),(1558,5111783787408652626005325860470984),(1559,13355924648408021327914),(1560,227057741840443),(1561,9150368735829206351897),(1562,1044962120163614886),(1563,101167352037427),(1564,111829881506892948957519927),(1565,1914087023150121030),(1566,102816686669997),(1567,73450729886136926427553966),(1568,118761685827767),(1569,129206509478086),(1570,16175136953),(1571,1044962122311327951),(1572,7626800101776549144912080545464376),(1573,136345952133148),(1574,5030639293108779559533449582338231),(1575,1121515068766748853),(1576,13893156879),(1577,1026942225639629000),(1578,1117012560865607769),(1579,129206508961931),(1580,1094493471136735379),(1581,2089335797133173826439968242941962),(1582,119311374639304),(1583,1139547609419415733),(1584,623997044324487280414646960322),(1585,968374537145204799),(1586,1094493471136465043),(1587,1117020814585495727),(1588,132506923409584),(1589,38689094494810157191872538),(1590,8412566580757278351528),(1591,70729023460506727251017897),(1592,16107552814),(1593,1135041812513890484),(1594,76171514204269013099806900),(1595,1121523863249158325),(1596,8929061902373466046630),(1597,131953543487662),(1598,104575551798932480008347677),(1599,1121523315976298665),(1600,927841585306451985),(1601,12214738998),(1602,16107618358),(1603,1049448126799470726),(1604,128106460790951),(1605,1080963972637048849),(1606,139100503318704),(1607,1116992769656299574),(1608,114852675792881974466011165),(1609,7626810007715158032291760813309968),(1610,1040428282691272873),(1611,13651153631026661310546),(1612,9298212975316300472413),(1613,69521167673659856820289670),(1614,1085496714558021774),(1615,8486322025257252274310),(1616,8633913992245169733770),(1617,9187573055923462537397),(1618,132506923172011),(1619,5111783787408652625982233968566452),(1620,13893157039),(1621,6789226075725338370219),(1622,842273196279382070),(1623,851283146125410358),(1624,4612122919274464084030),(1625,94905289007702009469853725),(1626,16175169711),(1627,96218677100583),(1628,136905372336297),(1629,132506721837225),(1630,35063091988392191936053318),(1631,1103514961828012178),(1632,104576031423286146071388186),(1633,14697627706),(1634,132506990272685),(1635,4908912642396202648349303235002568),(1636,15975159617400802197518),(1637,1121529913448792245),(1638,16308322400),(1639,131957033476281),(1640,13355929156955920621615),(1641,37783101309056862575353898),(1642,73148055835491134084399250),(1643,73148055835488931839885447),(1644,1117024664419115104),(1645,873796744135131270),(1646,1121499123834814637),(1647,136901480038566),(1648,113809520967819),(1649,76472970630178407433207976),(1650,1103485825038319788),(1651,136904768684215),(1652,8633913992245169840270),(1653,7158165463545855164550),(1654,1040455773166624934),(1655,75264635363109004216041640),(1656,14362288217),(1657,69823804979453883109982342),(1658,16643727447),(1659,981846847213936687),(1660,124829228345221518832894039),(1661,13356375050707324993643),(1662,75264635363083714307678358),(1663,986394982230483078),(1664,16711983318),(1665,9298212923638247186507),(1666,16644751449),(1667,6457112607209724887118),(1668,963883576465236046),(1669,1103483076057931942),(1670,1085467577835462710),(1671,6752183951195412414550),(1672,909827189817065526),(1673,128649974718551),(1674,133048558100567),(1675,316947410253449497213042909213),(1676,13208386729564038815782),(1677,96768767614991),(1678,138552290541665),(1679,13825220636),(1680,1090003616478453929),(1681,833266548055834670),(1682,130305752514731),(1683,108203104088588605979025455),(1684,599232499111769452597506064552),(1685,16175112368),(1686,15705333939),(1687,69521204589668203077222534),(1688,8892384588107202551974),(1689,101167351849095),(1690,113262180704319),(1691,4746653365566915461945481910894726),(1692,113810930253963),(1693,7158129430351393734795),(1694,16242204843),(1695,7583948816),(1696,8412544060559849750675),(1697,9298276032309361516649),(1698,1121528810917257389),(1699,309521583812322014981077049369),(1700,13651113095330339184727),(1701,309521584107469920160161439769),(1702,122407908650548009623896081),(1703,124806650757288),(1704,8412557571359201657000),(1705,1026919682631073959),(1706,8412526040113757872262),(1707,102816686661805),(1708,1135041812513841332),(1709,9298249016208954138736),(1710,1117012562744901725),(1711,68915745429567472613580967),(1712,9150404784419448447030),(1713,136901815558313),(1714,16242204859),(1715,1035926881885814886),(1716,11437733490063571353655),(1717,1085495065290563751),(1718,968375087236792467),(1719,1040432681274720431),(1720,69823878640316744065187990),(1721,37783396492988639789695036),(1722,9298280542513910964393),(1723,16175128745),(1724,1058472918575866025),(1725,9298280542513306992820),(1726,9298280542513239851177),(1727,1121530463204958380),(1728,1040449723772100783),(1729,93695994050526330485137430),(1730,100615448510488),(1731,98967590600728),(1732,1053910490579599466),(1733,927840490828922958),(1734,8486430115490425069607),(1735,8892294512816187367510),(1736,487304456093550977346198510397108112375842),(1737,8892366571509669748870),(1738,8892366571509669814442),(1739,113811197747223),(1740,1085492316847087784),(1741,117659623874646),(1742,136905506881717),(1743,74961296599084641446232126),(1744,1139547057851531384),(1745,132503299317935),(1746,1049465169229701263),(1747,96768768688167),(1748,104575662488404121520398365),(1749,777502516148493557006649458735),(1750,96768768688143),(1751,76169927270794091268079678),(1752,38689869402176441069002778),(1753,4888640139938535766528438799007911),(1754,960671695881713977011655163933),(1755,138554572284001),(1756,8855491099955487432747),(1757,138552290582625),(1758,963817604559265807),(1759,896338105920480744745296322588),(1760,139104395657389),(1761,981883686357368922),(1762,16980517037),(1763,1117005963795832910),(1764,871584749913088787816892842076),(1765,1116994968679555130),(1766,106394622638959825804574812),(1767,1135043453861503065),(1768,76170369992651860297318462),(1769,1135043453593067613),(1770,1135020362305347662),(1771,871585959134056307625420374107),(1773,623996741244392022390866690110),(1774,1135024762163830873),(1775,1035883995898519639),(1776,981897974504611855),(1777,990912328638873675),(1778,8929075414271926919334),(1779,4908882930625964513233667612991514),(1780,7707939646129764596837884078243900),(1781,6789212565475876470904),(1782,2596457950851521356260047210610750),(1783,1135026960448888925),(1784,69521167673662056447795350),(1785,75264672216062556972400838),(1786,8597223188074167853206),(1787,9298280542513306984598),(1788,316944992290999183177706496038),(1789,38884259772916354448671441134471733286),(1790,12153903539429030273048382938342939035488327099724590821654575),(1791,74962293182696660443398294),(1792,73148609120704910645952681),(1793,5111766455639248864286187912151096),(1794,9298212957725321977899),(1795,1040450275608486038),(1796,569521333595312034896233693334),(1797,9335137989765790867635),(1798,8486349051803691532462),(1800,4908939882516126170709226281107625),(1801,623997044361412294857291391150),(1802,138546787524705),(1803,15368855649),(1804,1121528813870317751),(1805,9187582062569740214446),(1806,7505115548279785466268318564147250),(1807,63143441566239147381290725659529494588),(1808,16175161517),(1809,316950433269073898224575283262),(1810,1040455771018895529),(1811,63143441566239147380912428789261082721),(1812,623996741096782041004171313214),(1814,623996742166729226076344270910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c562850b0bdd 0x37dc1fd80d50892 0x38670c84e712de 0x1f45f88b7119d5) (w 0x104c19183a91306 0x3842eb8dda869f 0xfd40568b388b33 0x1c0619c8b3b0846)) (q (w 0xa1c38089271b99 0x175c501859901aa 0xe222ccc03901c2 0x179c30b85270dda) (w 0x246414d829905b6 0x1b2c6a587371346 0x372c2fe857f0d92 0x213c3d0884b109a))) (q (q (w 0x1443bf87c71082 0x175c50180e10b32 0xe425a854309f6 0xfec20d844881c3) (w 0x17bc5fe8df70713 0x128470c84e712de 0xc1c1b98cea8a4f 0x1f41828cea8b33)) (q (w 0x16662cc83a50742 0x7cc1b38d2b0641 0x2b40ee83ff08c6 0x168409d806d013e) (w 0x2c8c36f8117050e 0x5c00780fb0196 0x195c1aa84650b32 0x112c2ff8e29164a)))) (q (q (q (w 0x17745d8803f1a0a 0xe407085271a42 0x195c128838a807f 0x3c369823b013f) (w 0x1b40e880891b9a 0x37f41ee823a86ab 0xd9e2008d211676 0x3c11d809f0bfd)) (q (w 0x45c03683670112 0xa244df813b19fe 0x74401f80d5050e 0xe407085dd1762) (w 0x1bb41de84e0807f 0xa6416d89190c2e 0x352c39b86cb0536 0x372c239857f0bfa))) (q (q (w 0x1d643d0884b109a 0x1dfc3e38841109e 0x384293803f00a2 0xfe01c8543096a) (w 0x35439085e51be1 0xec426d8838813f 0x1d64425883d1076 0x1b1c04f8dd100a2)) (q (w 0x280c5c684270922 0x34a45b38b2313ee 0xfc01c81d11aea 0x2c8c41b409f8bae) (w 0xa242008d2902c2 0x1d0422040e181aa 0x212c41e884d1076 0x124402886c7109e))))) (q (q (q (q (w 0x29cc0708d051bb6 0x27c4ca8a030422 0xfc01c81d10bae 0x17940688598813f) (w 0x38469a8dae81c3 0x2c8c5c684270bba 0x26545398d2904a6 0x11cc625436783a2)) (q (w 0x36bc6e6838b9b9e 0x17721ffc9230d8e 0x17f2070c3ff01c2 0x1254239857f14ce) (w 0x21143d0884b109a 0x1443bf884f108e 0x34a4591836701c2 0x7444ca8a730422))) (q (q (w 0xe601f809f0072 0x227a01fc0511639 0x22c204fc7930862 0x2c7465982d715ca) (w 0x1dd2070c62115b6 0x2b240708367892e 0x1b6436986c91346 0xe9c52540e19406)) (q (w 0x112e689889c8883 0xa1408a84c50881 0x2ee42e1856d050e 0x174c2b480e1084e) (w 0x10a2070c0390ba2 0x292c2e98ddb01aa 0xfc01c80e1092f 0x10c441d40e18072)))) (q (q (q (w 0x2d1456d44db8efe 0x2b6a2b4c36709c3 0x1ea2246c48d174e 0x12322ccc7770862) (w 0x377426d85c30afa 0x582246c569084e 0x30442b88af9082e 0x292c24680d50512)) (q (w 0x7444ca82290072 0x34142b4441781c2 0x23dc0fe8932891b 0x1d4a2b8c7751c0a) (w 0xf6c62a8da912ee 0x109c62584210786 0x4ec2b88b1d09c2 0x105c24680d50512))) (q (q (w 0x7444ca82110072 0xe401f85d101c2 0x37dc3908df481c3 0xf6e06a82870512) (w 0x2c5c20bc4310f11 0x45414382110ea6 0x17ac39e86210882 0x13142cc84db05ae)) (q (w 0x170c2be8e1b18f2 0x37442138ddd1772 0x74401c80e107b6 0x1c041ff43db9406) (w 0x175c1ed80d5050e 0x175c50183db1b3e 0x31ec12882f887b7 0x2db2220cca7132a)))))) (q (q (q (q (q (w 0x15c64a38917087a 0x7441ed844117da 0x17021edc0e10072 0x1d822d0c9691c36) (w 0x27c1e0874d0862 0x169426283f71be6 0x109c2e18e1b18f2 0x12840e885a10ad2)) (q (w 0x38401c803f07b6 0x17741aa858e8bd7 0x26fc211813b0672 0x11cc06a82870512) (w 0x109c6e78c4b1a0a 0xf6c5d885eb0ad2 0xd5601c80e1007e 0x245c55683c10371))) (q (q (w 0x11045f68747122a 0x38401f83db06aa 0x292a01cc1d10072 0x56c36f40e180fa) (w 0x15fc49b41b999d6 0xf6e16b811886ab 0x25f42e98b4b0fb1 0x110606587c900a2)) (q (w 0x188448c8a0d1b55 0x163e24886d30d96 0xbdc14685d31406 0x174401c82a51a0a) (w 0x17b408285128bd7 0x20f431989a301c6 0x1b243bf884f0f42 0x124402883570da6)))) (q (q (q (w 0x376c0088517039a 0x174c69585551406 0xbdc151829f051a 0x73601c82a51a0a) (w 0xa9458e8051092d 0xfc27044978072 0x341422081cd06ce 0x2ec06a81150222)) (q (w 0x163a0e6c039054a 0x2f82220ca031a0a 0x131e212844f098e 0x8c41ef8c590516) (w 0xa342e98441136e 0x73401c82f7054a 0x1445a244418ba2 0x1f244be86a5087a))) (q (q (w 0xa2c11887790d86 0xa940e8844102c2 0x11060e680390546 0x138411880510f91) (w 0x125c0b083670516 0xa8c15281d11a0a 0x131c58744e18072 0x8c41ef8c590516)) (q (w 0x74422084e1136e 0x11060e68039054a 0x29ec263c07d19c1 0xe41528e2d00a2) (w 0x1e9a270c441039a 0x144e3d587b5069a 0x23c445b834d1121 0x1b1c37785131922))))) (q (q (q (q (w 0x28541a6c6c91346 0x163e03e89d08a27 0x280c2e882f70a25 0x124453d85138ba6) (w 0xe42c785d31406 0x372a376c44109c2 0x163c376862f0a26 0x110401c82a50ba6)) (q (w 0x285c1a6451389c2 0xa8c59f8c44869b 0x138428981cd0ddb 0x125c270c039054a) (w 0x1c062bb86828a27 0x312a390c0510ad1 0x3a43908dcf07b6 0x1234380807d12b6))) (q (q (w 0xa2c1088b1d00a2 0x1104270851302c2 0xa8c15281d1039a 0x15dc5cc41cd8072) (w 0x3440ad828b0bd6 0x40a1edc497039a 0x1c04181170ba6 0x34d471444418012)) (q (w 0x18bc1a68a7a892f 0x125c2e98b3f1406 0xa2a1a6c5d10882 0x45c212802d0aee) (w 0x12342e9810316fa 0xf6c1a68b1d00a2 0x734003800901a2 0xe415182a505ee)))) (q (q (q (w 0x1c8c5068dd28207 0x352a0e6c923164a 0x212c42687a10afe 0xd36028877f109e) (w 0x1eec47c8baf1169 0x7321edc84d11fa 0x40c1a682f71a0a 0x110601c828d054a)) (q (w 0x2cec23180550111 0x15618d83d515da 0x113c3f183dd0621 0xddc67f811700aa) (w 0x26fc5d885d70942 0x34ac00a405581aa 0x4845d98010802b 0x1542ee8015181e))) (q (q (w 0x34ac22080d5137e 0xa8c152829f03a2 0x40c5d8803905ee 0x12844a083fe802b) (w 0x5424680d50bae 0xa94081828d069a 0x2ac1cf43118072 0x10045d8893f12ca)) (q (w 0x18ba055c0d50842 0x31f419c86b70d8e 0x315421084230786 0x15a42138c4b1b96) (w 0x123406a83111406 0xa94081834d002a 0x2bc200ac039051a 0x2c3449c8aa3143e))))))) (q (q (q (q (q (q (w 0xa7c0e8837707fe 0x5422080d50546 0xa94081828d069a 0x14c470443118072) (w 0x35469585550622 0xa8c14f81d10882 0x5601c801505ee 0xd3400a85710ad1)) (q (w 0x40c01c82a5051a 0x9fc4f6812c802b 0x176429340398196 0x1f62081c2a51c26) (w 0x2ec343825f0d56 0x1cc447425f8196 0x2fac20943118ee6 0x247c2da8bf509a2))) (q (q (w 0x1b2c48c86c70d4e 0x1aac45a43778922 0xdde1bb88f91146 0x1d821cfc5f50ee1) (w 0x37841cf86ab008e 0xf3c0768b3c808f 0x1c416d81290c26 0x228c4498de9165a)) (q (w 0x22943e98853112e 0x1e1c3b088a10f52 0x7640238393069e 0x4ec0f9818100b6) (w 0xb7c14282f90596 0x18cc32b823f044a 0x268c36386a70da6 0x32c05d84910d92)))) (q (q (q (w 0x34412f80430222 0x176c50181031a0a 0x10e0e880150baa 0x1f545558b411b85) (w 0x10c023cd870b5a 0x1b1c3538d210176 0x17540818d050922 0x2d542ed8a0303a2)) (q (w 0x236c2414043802a 0xa1c46b88ab1132 0x1d045aa80431ae2 0x40c68284910d8e) (w 0x176c50181d10baa 0x6643344043802a 0x9ec08b82cb0112 0xd3e15783411606))) (q (q (w 0x361c55588df032d 0x1b0c59a897c873f 0x1cda1eac6870ef2 0x184c094858705b2) (w 0x7e40608bbb01e2 0x21d43f888d9116a 0x1dcc3cb87bb11f2 0x76426885b511fa)) (q (w 0x6040e0806d0aa6 0x308c16581170276 0x2ec048822d01f2 0x3f45a740c1835a) (w 0xa34250834f07aa 0xa2c163811681e3 0x65a1a7c15b132e 0x3043c388a317ea))))) (q (q (q (q (w 0x2ec1cf834f01e2 0xbcc17b83771a56 0x248c021828d053e 0x1b1c36586571232) (w 0x40c68284910da6 0x17542ec84a11a42 0x542ed8a0303a2 0xc7c1f3844e8087)) (q (w 0x2d541438d71045a 0xce41ff40c18bb6 0x39c59284270846 0x280c02180d50182) (w 0x542ea81030bb6 0x88c43f404383a2 0x222444687850f9e 0x104c27189e9064e))) (q (q (w 0x1adc3538ba3152e 0x65e24886c70e82 0xada18fc0d518c5 0x14415c42b780a2) (w 0xaee02882ba8573 0xbc215ac0510569 0x1443a942f180a2 0xffe0098b6886ef)) (q (w 0x289a220c05112b1 0x100457a444f9196 0x123623f8da88907 0x263a24bc31316f1) (w 0x4cc6be44e18542 0x144e3028a9289c7 0x5ea1c2c4f30709 0xbec6ba417b8c0e)))) (q (q (q (w 0x64608d81908ae3 0x242a2f5c4a9177d 0xbbc4ce45f580a2 0xac625482b08c27) (w 0x2d4a01cc0d10071 0x14437544a980a2 0x24e09b80928dd7 0x31aa321c6050c85)) (q (w 0x11fc355470180a2 0x1226244867c8d57 0x2eba33ec2a512d1 0x27ec0b7472180a2) (w 0xed624083b482df 0x196203ac48700e9 0x14411144819152 0xffe00b83fe8447))) (q (q (w 0x91232cc0511b05 0x121c66042458c0a 0x2d602880b48ea7 0x190a242c4851349) (w 0xbbc244447f88fe 0x121e2438b9c8913 0xb2c1068225008d 0x1552023cb5505f2)) (q (w 0xdac518804705ea 0x1b1c1d286a700b6 0x97c5928491032e 0x2d542ec85db1406) (w 0x341402182af04c6 0x74400a85d50206 0x34408881150176 0x280c0e0839e808f)))))) (q (q (q (q (q (w 0xb2c2ed81cd0aaa 0xa7c17b82f304fa 0x444023828d0546 0x542ea81031a0a) (w 0x2d3448f404783a2 0x65e5018de71362 0xbe4699820d02c1 0xa1c16382bf022e)) (q (w 0xec456e46438512 0x1f3e4d8891f166e 0x1f3c041807d07a9 0x341408b82cb045a) (w 0xde4577828a8f9f 0x3e4163819707aa 0x1f3c074811301fa 0x15541cf85370382))) (q (q (w 0xa8c14f82f705e6 0x280c5928643051a 0x341402385d90bb6 0x542ea81030086) (w 0x1bb4321404783a2 0x40c021804701aa 0x10e0e880150baa 0x361424e843104bd)) (q (w 0x18fc44f404781a2 0x1ec428c8512832f 0x233c60b87f511be 0xf560688bf284bf) (w 0x127647a8e1d11c5 0x23aa29bc3c11925 0x1fa444f88e30446 0x23cc3c9886d0c7f)))) (q (q (q (w 0x1adc3a089190a6e 0x1b1c36584810d4e 0x280c68284910ad2 0x5e43a58c068ddb) (w 0x168460f81331806 0x10c2ea82630dda 0x542ed85d903a2 0x1d2c0a9825e8ddb)) (q (w 0x1f3e2ec82e105be 0x292c03e8e270d85 0x28c1658281022e 0x83c27c81bd02b6) (w 0x268c3e782f91c4a 0x128468284910d92 0x176c50185d90baa 0x1f3e28c876c8d87))) (q (q (w 0x65c3e9c3c10a9a 0x12441b386cd0e16 0x179c1e087ce832f 0x15f43e987071346) (w 0x109c6ee809f171a 0x10c2ec85d5032e 0x65e00a85db1406 0x30f460382df0021)) (q (w 0x454023819703e6 0x34042ed8a030176 0x13442ec84a116e6 0x175437686c30b42) (w 0x65e0e88043002a 0x1c2c3e980e10d15 0x1b3624883670d9a 0x1694684831b0fe5))))) (q (q (q (q (w 0x109c04f8b8d075e 0x131461e81f30d9a 0xd3c6b88225045a 0x65c08b82870512) (w 0x1b0c68085a109a2 0x10c2ea85d90942 0x542ed8a0303a2 0xb1c14341978dda)) (q (w 0x65e00a81970222 0xd3e36589190a6d 0xd3c479863f0f25 0x1adc3538d050ad2) (w 0x214a1a7c6c70e82 0x169617e887117fe 0x1dc43b98bd90ed9 0x2c1231fc1fd0eea))) (q (q (w 0x1e4c47a889f1ab6 0x1b40c081d88d87 0x3e431f81170596 0x9ec0ad80f10d86) (w 0xd3c27c813b04fe 0x268c48c81370b4a 0x12041cf86570d4e 0x1b4c36386c90d96)) (q (w 0x128450186d90ad2 0xbcc68285d90bb6 0xa34151829f054a 0x98c0e885d5032e) (w 0x6e2078c043002a 0x38409041978022 0xa24143822d1a66 0x256c20083ff01aa)))) (q (q (q (w 0x40451e848281c3 0x3840ecc0d50226 0x3541448287045a 0x73c1fc878c81c3) (w 0x343c027805306ea 0xdb4230853b16fa 0x13e4ad80d50802 0x8b40448bdd161d)) (q (w 0x10040e88009001e 0x73c2ed804e839f 0xa8c14680d512b6 0x13e15280e7053e) (w 0xb0c03483f91b0d 0x3e40ec836d0516 0x354027810101fa 0xbdc14f82a3051a))) (q (q (w 0x176417982a501ce 0x3c4021801501c2 0x29f40178cd48087 0x542ea8042809f) (w 0x1d8c236874e802b 0x2c944a683c10087 0x3c60e0866881c3 0x196a0e7c5cf0029)) (q (w 0x1f542d687b11a2e 0x33e453d41d99b86 0x14441d884b107a 0xd3e2488b250d8e) (w 0xdd63dc8dbf0f69 0x11b445681f71165 0x62c18641f786ea 0x1444998dfb075e)))))))) (q (q (q (q (q (q (q (w 0x12d41a7894d0fd6 0x31e409d81751a52 0xc360f981d118f6 0xe9c0ee85af0621) (w 0x45409d86571232 0x15f42ff8745098a 0x1445b38287050a 0x11943f58e0b0bee)) (q (w 0x764268854f069e 0xc346e0820d0042 0x34140e781d10b9a 0x172c00a82f903e6) (w 0xfc070430d802a 0x1d04111403f8b9a 0x17f436386a70d6e 0x21343bf883d0fd6))) (q (q (w 0x20d4422884b0f8e 0x341402888471076 0x384428b81f68447 0x2c943a187eb1572) (w 0x247468282630446 0xfc17a85cd0942 0x73c682830d05ca 0x17340ec41f7802a)) (q (w 0x34140e781f703b3 0x5418682e705ca 0xc362e5801483ef 0x762070c5cd01c1) (w 0xa7c17b803f0342 0x5418681f70546 0x520eccd05039e 0x301a0fbc1cf007e)))) (q (q (q (w 0x3044186c1750be2 0xa94099809718f2 0x35040cb431185f6 0xbec01f41398272) (w 0xfe00a81d9039e 0x136c0288df90895 0xb9c17c81f3007e 0x31e4694813b0272)) (q (w 0x76418882a513f6 0xfe0e88015039e 0x65e1728c7b0729 0x7440cb85cb007d) (w 0x172400a81d905f6 0x6f40d3403f802a 0x2b459d8ad4839f 0x76611d800f0152))) (q (q (w 0x11b424689751b91 0x1f7c19c85cd18aa 0x372c21184210786 0x3540fb84271896) (w 0x74400a803f0b9e 0x2ada0fbc0150b92 0xc4659f81330546 0xd3e2e485cf0042)) (q (w 0x5401f80d503ee 0x2cec5e380aa86eb 0x108a055c0d50b1e 0x382c36a836d0336) (w 0x37041448d410272 0x34842e680d5050e 0x4e601084af0b92 0x1b542118bc70849))))) (q (q (q (q (w 0x4e414f81d90516 0x17240108bb10746 0x7440fb85cf06ea 0x10041ff80d5002a) (w 0xc34694419b807e 0x8ec00481d91822 0xa1c20083ff0b9e 0x65c06a82a50512)) (q (w 0x7440cd85c905f6 0x22fa00ac03f002a 0x13742f4403f8a32 0x24644d184750b5e) (w 0x1d143a18d730532 0x15fc02882d71642 0x2f6467c87348337 0x26cc2ed88a71406))) (q (q (w 0x231446385d9117e 0x231c461819b107e 0x1e2c3ed889519ea 0x543d6885b118a) (w 0x148a0ecc0151182 0x15342c585890536 0x229a0fbc5af0b6a 0x17fc3108cb30ba6)) (q (w 0x20fc666830d80a2 0x1eb40ec836d8baa 0x2ef20ecc015118e 0x176c4538be90796) (w 0x22fc24a88950176 0x291a1bac8c30bb2 0x190c453828d0796 0x22fc24a83750bb6)))) (q (q (q (w 0x230c44a81d10bb2 0xad21bac015117a 0x2d9c26c82110362 0x11d42d785e914e6) (w 0xa3414c862108ee 0x17fc6b987230e6a 0x14416b8c311642 0x74445e8375107e)) (q (w 0x1f6c3c5885b0f5a 0x5446388c30afe 0x272c5228ba886eb 0x2ec5aa8d7087f3) (w 0x1aa42d98be9051a 0x280c1e583f90e4a 0x17642ed88bf114e 0x230c2bf88951176))) (q (q (w 0x2ccc30e4475918e 0x17fc391828d0b5e 0x22fc0c589231642 0x14400a88c70afe) (w 0x175c4bd88a68903 0x11d441f82d70902 0x15fc44a87ad06ea 0x231400a88c71186)) (q (w 0x76400a889519ea 0x543d688c706da 0x22fc28e812883b3 0xa6c2c085cb0d02) (w 0x16bc1dc83bf0532 0x1f6c42d854d02da 0x1c2c3a289191172 0x1a8449942998e8e)))))) (q (q (q (q (q (w 0x172c45f84a10316 0x14414c84d11226 0x230447f85cf107e 0x1e2c462876503a2) (w 0xdb600a88c319ea 0x2ec0b6893d0575 0x229c5f484d101e6 0x18844cc85cd0042)) (q (w 0x1440c585ff0e8a 0x172c45f85cf107e 0x33d446287ad06da 0x172400a81d9112a) (w 0x172c45f41d983b2 0x14140ea84bc86db 0x109c67c41d5892a 0x114c2be88c90b86))) (q (q (w 0x229c50183cb0bce 0x1c1c35b89a30bb6 0x23fc268854d0e0a 0x40c46085a10a32) (w 0x230c4638895054a 0x40e00a88bf03a2 0x23fc4ca85271181 0x17fc504861d0422)) (q (w 0x20fc02882d70316 0x76415287ad0206 0x5445f81d1118e 0x280c1e58b848207) (w 0x230c3d685d7114e 0x542ec883f00a2 0x40e00a88950206 0x20fc63c80511735)))) (q (q (q (w 0x65c15288bf0b9e 0x40c17d88c111fe 0x172c00a81d103b2 0xc343d641038206) (w 0x22fc00a883f118e 0x5408185d50ba2 0x248a081c1030b92 0x1c1436d86ef03aa)) (q (w 0x229a0eac51902f6 0x1443d241d98e42 0xefe07987bc86eb 0x21341e5837518f9) (w 0x1eec47e88b51aba 0x5b45908d4286eb 0x231c5018d7288eb 0x1f52240c8c51186))) (q (q (w 0x2aac0938d87086a 0x19f2093c28d053e 0x22b226cc13302fa 0x13762098bf1064e) (w 0x68a291c51902f5 0x1bfc4b18961094a 0x282441f41a38a32 0x244c0b64527917e)) (q (w 0x3cc456453b99e2 0x81463845a18f66 0x7a608a81e88b5f 0x31e41428289057a) (w 0xbe40998c71029a 0x16be15181030b5e 0x125409d8c370e21 0x16ce5cf857f0a32))))) (q (q (q (q (w 0x204c40688151016 0x18fe408880f003a 0x1a060bd87091241 0xaf615e81150505) (w 0xf5414182c3134d 0xf565c981e1033a 0x3f4350c2810595 0x28c0aa8d07151e)) (q (w 0xe4c04383d503e2 0x24ec023885c87ab 0xb0c08b40478222 0x6740f180470506) (w 0x444350404783c2 0x78e0f88155151e 0x1ec20480811625 0xf5402380a303c6))) (q (q (w 0x88c41f404785ee 0x98c028804703c7 0x23042bf8dec808f 0x11c5f6885f118e) (w 0x492023cd051406 0x1a41658313045a 0x7b403d81130102 0xe7c09340698326)) (q (w 0x78a093c28d1586 0x14ec70141e380a2 0x49c03481e317da 0x11c1ca82f9051a) (w 0x40c63885af04c6 0x11e4a58d051406 0x22f428c857f0d01 0x231c46188c1117e)))) (q (q (q (w 0x1442ed8b1c824f 0x7cc0938a2d03c7 0x252c17c80471a0a 0x380c3918536824f) (w 0x341414681e31246 0x2c840288cc283c7 0xa340f188c71186 0x374c59241e39a0a)) (q (w 0x176c42680510447 0x49c68281e3118a 0x55c27c4047808e 0x16bc2508047024f) (w 0x2bf2023c10318e2 0x14dc45841e380a2 0x2c941b3872308d6 0x22f2141cd051246))) (q (q (w 0x231c46188c106aa 0x175c68281e30506 0x20fa161c5d91296 0x175c14143558bb2) (w 0x231c59088c28507 0xb0e161804686cf 0x7ac17b81150e35 0x55c27c851113ca)) (q (w 0x40c63880470586 0x11d44ef40478b5e 0x1cdc51642c382da 0x2b0c3d888df0fea) (w 0x341416682df05c2 0x1eb40cd883e873f 0x231c46188c10f16 0x28b40cdc85b0fb6))))))) (q (q (q (q (q (q (w 0xe7e682839f03c6 0x2fb41eac51914d5 0x23f447a88ef0f76 0xb34682839f118a) (w 0x10bc39b8dec873f 0x237c3fa8c1708e6 0xb8456187b10faa 0xf52204c2cd05be)) (q (w 0x212441f87a1085e 0x144423883b109e 0x11d62bf873687ab 0x212c41f87a1085e) (w 0x144204883b109e 0xa0c0cd4409859a 0xdd20cdc4091a0a 0x66c45188f90bae))) (q (q (w 0x1d2a0cdc39f0bb2 0x66c141c157065a 0xbcc2d7810318e2 0xb844f34047808e) (w 0x3220cdc82505be 0x352a1bac15713da 0x20142bf86110536 0xb6c40888070f7e)) (q (w 0x44c165439f85b2 0x7040f581ed04f6 0xa7c2aa8d2b14d2 0x9ee56089c30412) (w 0x307400e82f1073d 0x20143bd879d0afe 0x98c13d8811102a 0x11c682827b1026)))) (q (q (q (w 0xd3441f44098206 0x7341b3434d80a2 0xd9c24d88a286cf 0x4ec6828aa3069a) (w 0x70429881eb03da 0xa7c2aa8d2b14d2 0x20944e18209051a 0x40c0238ac10812)) (q (w 0x34ac54e8a68869b 0x55c104829f03d6 0xd3420488251386 0xd3602381031582) (w 0x205440284750f39 0x7aa1b3c811003a 0x31b40a689f9057a 0xaf617a82f31a56))) (q (q (w 0x341415e83671025 0xd3416680470206 0xd9e36e8554857b 0x213c41f8a6b0f41) (w 0x2d44461440980a2 0x248c6d78735118e 0x209428681ed010e 0x302a23ac5170206)) (q (w 0x11d446288fd1ba6 0x72c1b384090a2e 0xbd416685550a2e 0xbcc15e8a731a0a) (w 0x20941418047069a 0xd341798103057a 0x72e1618bac808f 0x1c14391891303ed))))) (q (q (q (q (w 0x231c46087650f16 0x2c94491885b0fb6 0x34140f185d31406 0x252c0f980470baa) (w 0x55c2ba82848507 0xbdc1028283024e 0x40c02385d5104a 0x134c495853a8507)) (q (w 0x2c9215ecd0502da 0x162c2c481ad08e2 0x23dc4718c171182 0x1cfc15e87e910da) (w 0x2312161cd0502da 0x14416182238446 0xa341518d0515fa 0xa0c2ea82f9072a))) (q (q (w 0xb341ea42c3808e 0x17542e88051109a 0x1e821a6c2c3008e 0xf56427883f168a) (w 0x3532226c44d118d 0x2b940ff81290706 0x1e2c45f81f70536 0x1cd438285690eca)) (q (w 0x16244918723072e 0x240c4828249089a 0xb3426982bd126e 0x1c8c1cb87450c32) (w 0x1eda0fbcd051246 0x7fe47b88c1168a 0x88a124c92b1179 0x34140ff824903ee)))) (q (q (q (w 0x11c2e8834d0ab6 0xe414541f78586 0x6a415181270aea 0x27b40f582ad0192) (w 0x174414181f702ae 0x11c08185d5104a 0x29cc4ff83668073 0x2b1a0fbc2091386)) (q (w 0x32443d641ff80a2 0x280c1ea81cd118e 0x7fc49187351a0a 0x145c0e081ed0412) (w 0xa7c1518a690aaa 0x82469581f7051a 0x7fe0bc81b6839b 0x732111c55706ce))) (q (q (w 0x40c2ea88250ba6 0x73602380390ba2 0x209410481571a61 0x174408181cd0baa) (w 0x209201cc0470072 0x11e2e885d503ee 0x231c45f891303a9 0x230c46088bd118a)) (q (w 0x2e2c14241cd802a 0x1c1410886db03ab 0x14642a68a2503ef 0x2034269857f092a) (w 0x204c40a880b1022 0xbdc0e6880f003a 0x23fc460428383e6 0x231c20588be8537)))))) (q (q (q (q (q (w 0x73215ec8c31182 0x19320e6c0150536 0x2dac014c4bd0052 0xd365c1863e8587) (w 0xa0c0e6801d01ce 0x102e2ec83d58072 0x231c2bf89131269 0x11c646188c1118a)) (q (w 0x11d647181fd0ed5 0x120a205c5d50815 0xa24176815500f6 0x35418f80e7045a) (w 0x2b0a176c40107fe 0xa24112814d04be 0x97a241cd57050e 0xbdc179847100d2))) (q (q (w 0x120c146829f0546 0xbb4491873501aa 0x305a034c40b0072 0x7cc22788cf0a46) (w 0x1a212fc201040a 0xd32034c5d90baa 0x34a20e6c283039a 0x97a141cc7902ea)) (q (w 0x196c4d58c170b1a 0x97e100820503a2 0x146451281f702f5 0x21142bf849509a6) (w 0x213c4258849108e 0x1f4c01f41f780a2 0x1c1412484d302f6 0x350c68c434d9246)))) (q (q (q (w 0xd3447d88f111d2 0x127406a8c0f0276 0x7cc01c8211044e 0x18643a18a4504be) (w 0xa1a1a6c0690e8a 0x7341a6840b81aa 0x1a401c81f303ee 0x1a4c228836283ef)) (q (w 0x63c26b863d0bba 0x153428183b9030e 0x8fc6698705155a 0x30c404c85190766) (w 0x23bc5558773092a 0x23f447a88e7109a 0x7dc47c87f111b2 0x7340f982050402))) (q (q (w 0x16cc42241cd80d2 0x1444258849108e 0x2b45e984be83ef 0x31e411d813b0502) (w 0x134c205823b84a2 0xb340fb87450c32 0xfac09d8d90869b 0x84410b8649050a)) (q (w 0x17a428f8521092a 0x23ac24e88491ae6 0x23cc3f4886d1ab6 0x291430c8e1f069a) (w 0x248c3a187450e6a 0x7520fbc2cd03ee 0x1443a286190476 0x23a46a1884f092a))))) (q (q (q (q (w 0x75647d88f711e2 0x12f426b84d51259 0xdfc0c38de50276 0x17b428285870b0a) (w 0x1cd44978aad0bd2 0x30c404c8519092a 0x23d4473884d11de 0x23e43f8887511b2)) (q (w 0xbe416681d503ee 0x61e0e6803900d2 0x1340c841cd85ee 0x14140bd8169009b) (w 0x1bbc38584bd0a06 0x1c8c39582430db6 0x1ce40d68c491492 0x15fc2698519092a))) (q (q (w 0x210442388450cb6 0x144427884b1092 0x1e5421e84708323 0x1c8c2d881cb0afe) (w 0xc8c62041d59246 0x23c424a8b6b03ef 0xe426981d511f6 0x72c21387450c32)) (q (w 0xa8c1ea81d10322 0x61c1468069053e 0x6440e58915122e 0xa3403483d503a2) (w 0x6460c382a3053e 0xdfc1f885871259 0x1eec16b8c910bd2 0x21d43f884d709aa)))) (q (q (q (w 0x6b424a851911b2 0x2645568c310e6a 0x72c6d384bc8397 0x24bc55685050302) (w 0x2aac04c8519092a 0x239c42688ef021a 0x64447c88fd11ea 0x61c14f82a3039a)) (q (w 0x5441f410d80d2 0x20fa0c3c051104a 0x1443bf8409087a 0x146412f82f9059a) (w 0x61c028884f108e 0x8a418f419180d2 0x64601c810d0322 0x174c1668a0315c9))) (q (q (w 0x14640bd81f305f2 0x736114840a8397 0x23744638dcf0899 0x134c3a286191206) (w 0x10f45a241d58ab6 0x72c3da8791117e 0x248c382873503aa 0x18720c8c10d0322)) (q (w 0x68e0c581a305aa 0x68c00e81cd089d 0x1443f0855b03e6 0x22b423588bc8347) (w 0xbe41668ae50ba6 0x1c2c55687350346 0x14404c85ff1246 0x644474884511c2))))))))) (q (q (q (q (q (q (q (q (w 0x26608680690072 0x324423785d31159 0x230448b8b448323 0x1edc424805111ee) (w 0x2bf204cc0690132 0x312c3d641a380d2 0x174c28c8a031922 0x1444918a2b0e6a)) (q (w 0x264146810d0346 0x28ac21e88be8397 0x72c423879100a2 0x72e04c828d00d2) (w 0x1445158dcf118d 0xa3403481cb109e 0x6443d940998132 0x14428c89230e6a))) (q (q (w 0x264474884511c2 0x1c0204cc10d00d2 0x22c423780f30a02 0x23ac47b82d70ba6) (w 0x1d0c4e589230e6a 0x26442487b700a2 0x357204cc10d00d2 0x1cd43dd8c910ba6)) (q (w 0x146442680511246 0x26447e88f511de 0x1d8a04cc069021a 0xf0416b8b3708fe) (w 0x1eb2086c05115b6 0x175c08688c303b2 0x1cd42ff86210132 0x1443a189cb1246)))) (q (q (q (w 0x31ec141410d8346 0x35cc23988c08323 0x23cc3db82d70f6e 0x17440d18051021a) (w 0xf04463410d8132 0x43608688f70eea 0xf6a0d1c13306b5 0x272c49187350bae)) (q (w 0x1442ff86210e86 0x4340348099109a 0x26ca034c0990ba2 0xc7c11681b90b1e) (w 0x26600a840107fe 0x388c086c5db1405 0x176445f88c30afe 0x5e43e041b9802a))) (q (q (w 0x72e6238ced1282 0xe403480990371 0x54463409998e2 0x26604c81b9902a) (w 0x258c15e82d90c2d 0x11dc38287350d12 0x388c491843f0872 0x14642bf8b21035a)) (q (w 0x216c3ed878b1586 0x22fc3d688c31172 0xa7c146801501ce 0x39c00e41cd8546) (w 0x540e688c683ab 0xe42ec809903aa 0x203c00a88c08133 0x389406440998132))))) (q (q (q (q (w 0x55c09389ed0546 0x1a42ec84a10132 0xb5c5a382bc8133 0x5446387ad107e) (w 0x20fc16b8480839b 0x175c0eac8c70f5a 0x209400a8187039a 0xa8c04b41cd8132)) (q (w 0x7ac17b8d8083b3 0x55c09384a10a22 0x76401c81cd0477 0x10a204cc0690132) (w 0x230445d89b3189a 0x1754412801501aa 0x73601c80690132 0x3242ba820509f1))) (q (q (w 0x7660ab89ed050a 0xab42ba80d70515 0x76415182f7024e 0xe404c81cd02ae) (w 0x195c220409980d2 0xa8c10280c8839b 0xbdc15680d68487 0x35e2ba81d90516)) (q (w 0x76640980151189 0x90c11d425f8132 0x97c01c809910ee 0x90c27c80d700d2) (w 0x26443b825f02ae 0x190a034c03900d2 0x109c5e5409981aa 0x39c39f864901af)))) (q (q (q (w 0x15fc24a8099051a 0x5445e88c3117e 0xe406a80690bb2 0x10f41cf8c1c8133) (w 0x20143bd82f10afe 0x26400e879d1022 0x378a04cc1b904c6 0x192428480e90786)) (q (w 0x188424a818b0e06 0x1443a18ab90bfe 0x8ec2eb88be8477 0xb5c0ea8d7308ca) (w 0x230c3d680510afe 0x5441f81b9117a 0x2660ec8099104a 0x75607380d50181))) (q (q (w 0x1d0c2138bcb07f1 0x280c146857f0e7e 0x6e446188bf114e 0x75400a80d50182) (w 0x1a404c85d90bb6 0xe40ea801d0072 0x149a060c0690132 0x1542eb829f15ce)) (q (w 0x35403480991a42 0x209400a88bb0072 0x1eb402882d70902 0x209400a883f0372) (w 0x22fa02ac1d90182 0x20fc0dc87ad061a 0x18a204cc825002a 0x262060c1330546)))))) (q (q (q (q (q (w 0x15602a85d50ba2 0x218c1518c6d04f5 0x1541048d2b07fe 0x26601c840100d2) (w 0x82406a83110aad 0x26401c806900aa 0x68e15181a28133 0x3314159827f1bfd)) (q (w 0x175402382230546 0x74401c80990ba2 0xe603480550412 0x32414f80f10aa9) (w 0x55c0f589ed0486 0x1541048d2b0072 0x11e2e7803980d2 0x15602382f70321))) (q (q (w 0xd2c21c868d16d5 0x125422083b30a36 0x22fc3b2817b1456 0x22f446288b90f16) (w 0xa6c41f88c11186 0x195c30c870b104a 0x39c2ff87450e8e 0x100400a82f9051a)) (q (w 0x15402388250206 0x22fc4898d1880ab 0x1a646088c3117a 0x37943a2813b0c32) (w 0x5402a82f3030e 0xe42e58047104a 0xa6202ac0390b92 0xb941ca891303e6)))) (q (q (q (w 0x230c462878b0eca 0x78c0708ac31182 0x68c01c80591a0a 0xad204cc055008e) (w 0x262064c2cd0302 0x231204cc0390b92 0xe407088c10a76 0x2640f18d05051a)) (q (w 0x11c0f14099808e 0x28ac146805882f7 0xb0a0c3c8bd1586 0x134c49084950b02) (w 0x6466b385ad119e 0x16043f088651259 0x28ac26f89df0b06 0x164146816d0e7e))) (q (q (w 0xebc1dd8191035a 0xe5c0c38b250706 0x61e3a286191232 0x384144813b00d1) (w 0x186404c803901aa 0x25240c3829f0e8a 0x100402381a302f6 0x15601c809900aa)) (q (w 0x2124460805101c1 0xe42e5804700aa 0x1e4202ac0390b92 0x35421187950d2a) (w 0x186421e842709a6 0x1dfc49580510e8a 0x2642e58055087a 0x12ea034c0470072))))) (q (q (q (q (w 0x12543a2861903ee 0x22fc48988c300a2 0x109c034883f117a 0xe404c85cb00aa) (w 0xe2034c949008e 0x15448b80690b92 0x40c06a834e80ab 0x11c41280550072)) (q (w 0x17240d18a6880d3 0x8245678d2b191a 0xe4023805500d2 0x1d94039844080ab) (w 0x22042ff86570536 0x20fc02884a10396 0xdb42e48825002a 0x11c41280150206))) (q (q (w 0x11e01c80550b96 0x173c25081a3024d 0x1542e580470b92 0x157c25440478072) (w 0x232407985b108b2 0x4e405587ad051a 0x40c01084e909a2 0x253c35f836d0316)) (q (w 0x1d1448c85cd114e 0x14446285c91186 0x173c4128015107e 0x1a601c8055008e) (w 0x82464681a114d1 0x8469084af00d2 0xe402a80470b92 0x11e0a682ac8073)))) (q (q (q (w 0xe9a02ac2311ad9 0x1bc461140699a6e 0x11b43554099845a 0x3865c98abc8157) (w 0x40e07e80f90d49 0x115c22a83ed06c9 0x5ee03d895a8273 0x6ba0c3c0cb134d)) (q (w 0x22320c8c57b0b92 0xfd469741a3864e 0x24420d7c3e7062e 0xf2c0d941b980b6) (w 0x104c0d188e48367 0x6bc34141a397e2 0x72e05d89ba835f 0x2bda023c207008d))) (q (q (w 0xe8418a831d071a 0x5340f541d58fe6 0x6446b641d9840e 0x7de24a8c2e8323) (w 0xa2a111c5cb14e9 0x133a11dc2c714c2 0x2466b42438942 0x13e004804e84bf)) (q (w 0x42070c08701c1 0x2d9213dcaa1133e 0x107a141c3230786 0x183a14cc309060a) (w 0x12bc31242bd80fa 0x1f462b42c3866e 0xb661d9876285ab 0x2ad204bc29d012d))))))) (q (q (q (q (q (q (w 0x4059429d9426 0x4542b98b3a8003 0xbc60668c648167 0x12186c00706f1) (w 0x1dc15c43118b9e 0xcde5e48810863b 0x32e21a6cacd18c1 0x28ec27384cb02ea)) (q (w 0xd6e2ec8004869f 0x327a1b1c215147d 0x21bc190436d833a 0xec491437f91a6) (w 0x22443a988b68707 0xefc45b439f91e2 0xeee3d287528773 0xbe017802b0845))) (q (q (w 0x1e921dfcd1d118d 0xb5c2fa43d58076 0xf6e1ae803b01e6 0xf6a1f5c3af107d) (w 0x5144cd43db8316 0xeec45f43ff8076 0x30aa1ddc03b1102 0x16ac311440989e6)) (q (w 0xfe01f88c08817 0xec4538c551649 0x10e618a8bc48853 0x10fe4408609111d) (w 0x113656186091555 0x62c53a8609117d 0x113e01d82af104a 0x11c645a8609114d)))) (q (q (q (w 0x124223bc03b1649 0x13cc3f2447f8076 0x5143ab448199ce 0xec32944838ed6) (w 0x220430288908923 0xfae1f588488937 0x20b224ec03f118d 0x231a26fc8e3028a)) (q (w 0x1d12288cdb70c5a 0xec593451b8076 0x148e4c482868a43 0x48a293cadd111d) (w 0x14c614589c9019e 0x115a207c03b081d 0xec22a44578076 0x114e01d845288ab))) (q (q (w 0x1052209c03b0825 0xec20844158076 0x116601d84588823 0x2d5a1cec03b0739) (w 0xec5ac45378076 0x15a601d873e8a77 0x1d0a2b9c03b0bfd 0xec4a745758076)) (q (w 0x160e01d87468b03 0x1c82254c03b0951 0xec00e45878076 0xcbe01d832e803b) (w 0x296a2c4c03b1409 0xec63e458b8076 0x163e01d89308b1b 0x2d222d6c03b0c91))))) (q (q (q (q (w 0xec41245af8076 0x46601d81188b67 0x14022fac03b19a5 0xec50445018076) (w 0xb7601d82dc8bff 0x24ca307c03b1961 0xec30946238076 0x74e01d81d28c27)) (q (w 0x3732314c03b0e01 0xec6eb462d8076 0x18fe01d8db08c7b 0x28aa00ac03b0029) (w 0xec71146438076 0x137601d84dc8c93 0x18ba329c03b140d 0xec0cd462f8076))) (q (q (w 0x5b601d816c8337 0xfe2340c03b1689 0xec01c43f98076 0x19d601d86748073) (w 0x4e20d1c03b0345 0xbec47d403b8076 0x4e6305860511e6 0x313a341c4f31515)) (q (w 0x31d4341468d8552 0xbec09984f30556 0x1a565b086e48d27 0x1042350c6af0825) (w 0x37aa30fc5fb0c3e 0x148c2bd46a78452 0x1b0e104801c8a47 0x2112366c20b0125)))) (q (q (q (w 0x34a236cc7b305ae 0x1b763f28b6704a2 0x3342016c02d02c5 0x25e455c82b50bc2) (w 0x12540c584410c9e 0x2d9c1298d288bc3 0x1bb61528e19171a 0x29a2378c9770b19)) (q (w 0x7b237fc2ab0552 0x28ea380c1eb1b4a 0xac02747039632 0x10dc21d8688809f) (w 0x102424086ec8d13 0xa8468585c28813 0xcf42ec82428ddb 0x230a121cbb102b6))) (q (q (w 0xe8c27a433d95be 0xa84685896e8747 0x2e240e38b308e0f 0x1c266738038838f) (w 0x17b4388c3830e69 0x1c960078d3a8e43 0x23e2395c18b0951 0x2eea09cc6090272)) (q (w 0x1fc09247378862 0x1cfe21880aa8e73 0x10c432989a10825 0x79c1a047438bf6) (w 0x1d1e0ab84ce8e8b 0x45a3a5c159151d 0x298454a478d952a 0x1ec61e585208f4b)))))) (q (q (q (q (q (w 0x29e214ec29d0499 0x1f0664e80110016 0x1f3e0dc85cf0351 0x2a240d3898d1a71) (w 0x1f6606184148fa7 0x21ac1908b89092d 0x1f7e10882ba892f 0x1f861e580f31399)) (q (w 0x30642fc830d0dc1 0x1d4a186ca210fe6 0x87438946e18d7e 0xc2a389c5fb028a) (w 0xc8c1ce47e389ce 0x27740d14825899e 0xa1c09d80bb097a 0x187a0d1c251065a))) (q (q (w 0x3cc14e461f843a 0x20ee14c8854906f 0x1832421ccc707c1 0xc2c5ba4863808a) (w 0x4c00b80188617 0x661ab839c802f 0x20e2465c0a9022d 0x184c40b48cf8b9e)) (q (w 0x4ba375c6eb108a 0xf2c20a48db898e 0x240688c0e91bf 0x23f6357841491cf) (w 0x17a2481c6670ae5 0x14942ba47118e22 0x198633085828a4b 0x1e92485c46b08fd)))) (q (q (q (w 0x1b3c2c04085810a 0x95612a8c768f4b 0x332a488cd8f1661 0xb843ea49138552) (w 0xaa417c491d85be 0x24865568582923f 0x15f428c86030e21 0x7b401681ea8e23)) (q (w 0x248e4978582805b 0x2b411c4927897a 0x5144818272925b 0x24c62ed88929207) (w 0x115a499c3230b1d 0x176444e493588da 0xb2c07e896a926f 0x954127855703c2))) (q (q (w 0x244648888a29273 0x132401a85c11272 0x132645184e70996 0xe92488c2591221) (w 0x13b42ab862517c6 0x1426489110e3e 0x139c265831110aa 0x17641f9889f1146)) (q (w 0x18f444a44c9800a 0x16c439686cf010e 0x16a448e89c3051a 0x140f688a50c02) (w 0x325450583f3113e 0x224c10483f3113e 0x141f9889f0bb6 0x1b3c2fe889489db))))) (q (q (q (q (w 0x11bc391872d0706 0xa343d485b10f0e 0x176c16088931386 0x366c2ab84d10c02) (w 0x142648bf509da 0xc4445283f3113e 0x5e454282f88993 0x64c1b3855702fe)) (q (w 0x13b610485a9033e 0x13b42fec2091b29 0xc441f9889f000a 0x247417c44ed8992) (w 0x22640c98cb90dfe 0x13b445185fd0412 0x13241f9889f000a 0x15a2264c0051aca))) (q (q (w 0x359400244ed852e 0x25bc639871e8ad3 0x7cc6de81da8bfb 0x22664fa88a28f0f) (w 0x247417c828d0552 0x2fd452b49118faa 0x13cc0bf88a305f2 0x153c45284d11222)) (q (w 0xf3c49849118a2e 0x28ec10f88a314c6 0x4f40a1889b1482 0x1cc11f81dd0c26) (w 0x8343c387610faa 0x225c00281f30416 0xfcc44f881f10a6 0x15cc32b85691142)))) (q (q (q (w 0x20043f3851b0e2a 0x275444c45698992 0x224c1ae8503092a 0x244461e828d0bb6) (w 0x155c2aa84d10a2e 0xfcc44f88a50ad2 0x1cd4391889d1142 0xd6c2c18aad0706)) (q (w 0x14264887d0fce 0x30d21adc0050b9e 0xc541d2834517c6 0x215400288610c4a) (w 0xfcc44f855706b6 0x1449b831109f6 0x1c8c5c785b08623 0x173c5fa88a30706))) (q (q (w 0x13243f3881f000a 0xc4427388a309a2 0x349a1a2c3f3113e 0x1764450889d1246) (w 0xc4426883451136 0x20043f3881f000a 0x181444a43118992 0x228c3048894868b)) (q (w 0x227c1a288a505f6 0x142ea831107e6 0xc461ae8660800b 0x20ca1a2ca9f0ca5) (w 0x3cc49a435b85f6 0x1326350858087e7 0x11522b4c57f0b5d 0xa9401c45af9796)))))))) (q (q (q (q (q (q (w 0x1a861c082b08cc3 0x1e1e478846f0f69 0x12a23eac9210a11 0xa5c3b944a9843a) (w 0x256c58448558e9a 0xa845ad80071286 0x140c4344861810e 0x13d244cc2ff0606)) (q (w 0x329c2e0813306a6 0x23b40c586229223 0xd4c1be491d9096 0x8bc6bd84f5062e) (w 0x80c3cd437d844a 0x8940ec81eb1243 0x248e16281f083b3 0x8b409283af10b9))) (q (q (w 0x1f962b887e49263 0x494498886f0fc6 0x2142498c22f045a 0xc1c18289310752) (w 0x24c608a822d024a 0x45449882811245 0x221c0d9887c9247 0x24c643f888d1112)) (q (w 0x1a0249ac9f11179 0x10c43a649378862 0x1c161c187049273 0x248a46fc32711bd) (w 0x6740ec492381a2 0x1cbe39788ae83b3 0x7643f2493b9166 0x17f44fd89230502)))) (q (q (q (w 0x766117827d044a 0x7622fecddd118d 0x1f41d341d98b9e 0x35449180070bf2) (w 0x24f603e89ea8fcb 0x171249fc5110029 0x1c13e83a705a2 0x248c06a87e500fa)) (q (w 0x1f962e7893e85a3 0x225249fc09f1181 0x280c45388c31836 0x1f961ab8c710fca) (w 0x1720e2c1c519b9 0x1e6c0cc81c50fca 0x2dcc19184af0b9e 0x24f416884cf0996))) (q (q (w 0xa0405d822500fa 0x248c07e80d503b2 0xdf20e2c22f0942 0xa0413e85cf0682) (w 0x248c06a81d9000e 0x136415f82f883b3 0x8bc25081d904fa 0xecc69f41d98b9e)) (q (w 0x7160e281d884fb 0x7662b283cb1275 0x712168c4dd10fd 0xf9a0e2c5db0bb2) (w 0xf9e48485c307ee 0x35ea3f2c41b13c1 0x5ba491c2a709e6 0xa9c49182891ae2))))) (q (q (q (q (w 0x714112822f0f36 0x348c3048014844b 0xa8c14f8ac31556 0xa9e35588b0845f) (w 0x22fa3cdc1a113ad 0x248e00a883f0bfe 0x1d9445f80730cd9 0xf6c3d6493b907e)) (q (w 0x229c45f88c71102 0x20fa1edca03107e 0x113e53a844f0c12 0x10fe21f82fb0935) (w 0x309a49ec2a11945 0xa8411485970a46 0x25063f1886e8a47 0x104a3a1c0c30e85))) (q (q (w 0xbe24a1c4310186 0x7b463681930dfe 0x229c1918c1a928f 0x230c2ed8a031952) (w 0x252605d85d50b9e 0x124a5c5db114d 0x98c06683571292 0x2af40ca80d89293)) (q (w 0x1d763ae80871726 0x22da4a4c2631292 0x253e3d587890e86 0x1e5447d87430f71) (w 0x280c191894f1836 0x17542e785db1952 0x98c06680050176 0x98c1ab89490eba)))) (q (q (q (w 0x3e40428abc8e87 0x2e4c3a18117137a 0x2bcc4244085810e 0x1d0e02887590412) (w 0x21243aecc890aad 0x20fc3ac83c1074e 0x2a24042874303de 0x2161318051010e)) (q (w 0x1d0e2ea85cf15b9 0x22442ab84d10689 0x14446743458bf6 0x223c6e38297068a) (w 0x8243c288810f4e 0x1aac43f43459552 0x342444685db0186 0x270c07385d5000a))) (q (q (w 0xbec6ea8cb918da 0x220444285fb068a 0x20e410482630f0a 0x2160428aa900a2) (w 0x13cc28b8d471025 0x66c16685570aaa 0xbe20cdc2ef0ef6 0x20143ce819b138e)) (q (w 0xbbc13180510ff2 0xbbc0288ba48337 0x352c2ea8336868b 0x20143ce877b052e) (w 0xbbc40a80510ff2 0x193401e80e4866f 0x9c413380018002 0x1b6c67c84bd0976)))))) (q (q (q (q (w 0xdec36986c70c66 0x1344213830d0ca6 0x15f42c285c10b86 0x130201ec4730bf6) (w 0x994136851f0002 0x144c1e583c704d6 0x1d044d183f90ac6 0x1b1c36486330db6)) (q (w 0x11cc2fd86530da6 0xdac1c74001892a 0x108408a80cd074a 0x246c1918cbd0786) (w 0x1f9c268834d17b6 0x109c21885c50d1a 0x176c401803d0002 0x204451d880b092a))) (q (q (w 0x8342ea89e70942 0x31c40cd820b05ee 0x1efc40a83371026 0x1ff440387fb1012) (w 0x20143ce87550ef6 0x203413180510ff2 0x617787ff068a 0x401ec0511801)) (q (w 0x8ea000c2ef010a 0x3e45db89ef15c2 0x1fdc02887f901fa 0x20c04c8ae0810b) (w 0x2e7c4094099822e 0x155c6bd82cd101e 0xa0409981790596 0x4ec5a18161161a)))) (q (q (w 0x20342ea8811102a 0x202c02887f90bb2 0xb2c179828481cb 0x2b841d2805b01ca) (w 0x2640688bb70196 0x121202dc0510ff2 0x16c10881c51866 0x2ec06a88010ef6)) (w 0x204440584950132 0x200c2ec880d0baa 0x16e02887f90bb6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5235007543),(2,14362787926),(5,1026919682631073927),(8,1026919682631073931),(10,100613904670767),(11,13087326224),(12,1504313881274138638),(14,11677450286),(16,16980517096),(20,487301631484064890391735115939970007236679),(22,8486322025807343861928),(23,118761685377159),(27,64987400504012844940984455),(28,16644497536),(29,470970237928200221631537325737655631298570),(30,139099898372142),(31,1080992561818869856),(33,119853277749264),(35,1085468127255666827),(37,32040223946947669726396443),(38,247610677356250354299502420008),(39,1089990971020664967),(40,516155),(42,1094492919300546707),(44,139100570378413),(45,623991300672235800642114281518),(48,16616688715103144019930474951534026758),(50,139104396075184),(52,579425459663930110096941596806),(53,72846193198358316763701416),(58,7890714018136336792444254701240335),(59,981897973699403803),(60,2434136767347830231678982132613144),(66,7637735758067296288814),(73,9187564032778806100141),(75,8929264587446643253417),(78,11585118260682304167978),(79,1080981565830078553),(81,6936818046012461760659),(85,316947410253449497213042663446),(88,16174743725),(89,8966158076145764524175),(90,11585037196439035723823),(96,1135039609732260009),(100,1414234198319259698),(107,118207567044691),(112,932341339932147846),(115,14429921343),(120,1067478468093370536),(122,122407096840672632358789126),(129,102814740168732),(131,15503843463),(134,16912965725),(140,576493741612089370),(143,29922832695026112912244742),(144,873790146729820294),(145,873792345753075846),(146,873796743799586950),(147,74962256293718160435437736),(148,14905419600110310195234),(149,873791246241448070),(150,873793445264703622),(151,873797843311214726),(156,133049564938337),(160,13208413748962376736809),(165,10847144907794660253702),(168,68915671629080378624761991),(174,819750800968704134),(175,1035927981531660455),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(182,4722911475605067776056),(183,623997044361407791257462661287),(187,1053944579802652841),(189,968374536943911051),(195,932345739924947091),(200,5030639288877022623496438497558675),(202,968387731553378443),(203,1139542659402473646),(208,139104395591853),(209,22107777130751814746162230067769695640298151673943),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(213,96218677297287),(215,599232500292500697545736077446),(217,111829881547431942942285874),(219,8633913992795529773222),(220,13892935819),(221,124523344187269095199424524),(225,1121528813870096557),(226,1121499123834839191),(227,136905372786861),(229,96217603334167),(230,15975362285431414972430),(231,1053939631262097546),(233,34088149114895),(234,74962293200719308108980422),(236,7505090787060335931266263843266610),(241,16107651135),(244,792729753094504599),(251,109412029908202684592807978),(253,139100435464246),(255,70730757467960454830981289),(273,9335169496270880309291),(274,76171514141193877023252652),(279,1116994424695799980),(282,837769598330101906),(283,1089973376620331187),(284,1089971177462849682),(286,1089973376620322962),(289,1089998117309702279),(290,14020088509750865256508),(292,16108011622),(294,111829918476942290041921591),(298,136904768463029),(303,8929206034605582499975),(317,8412526041763025109131),(318,925775),(321,118203473354823),(330,626472924366146514227314466984),(332,14497276099),(333,131953073061937),(334,287236849089221411937397956634),(339,39881261755788483058145475530374963222),(342,96768768655499),(344,307042983687456028022492430370),(345,8744810635517526139046),(346,1414163272303001642),(347,1414163272303001626),(348,1414163272302936090),(349,1414162721943142426),(350,14698537099),(353,76171477306278366437531848),(360,6937153602761000305435512970862614),(362,15772278923),(364,119854351466575),(366,38689869460746876731506730),(373,132503500611645),(374,968376736504209471),(376,133605160050835),(381,16980582641),(389,8560329705974331457736),(391,14794739153262386675778),(392,38689611206323248063561770),(398,94908720547948935797760042),(399,118209782366271),(406,103916131229862),(407,846849518089030855946956030024),(410,6863008549519725232191),(414,16241279089),(416,8523413693231168536710),(417,1035941177416278150),(423,9187564043226314096814),(426,15771369530),(428,2028466290842674116885172300431366),(429,1121528810581229622),(431,1135037413930541228),(433,156546505472354227302322950545310788698118),(434,262473514573395310948597170186),(435,623996742093032377854448730280),(438,69520134529876093897367686),(439,8523413684433464967302),(440,12618009843415447429145),(442,1040432681274704047),(443,11585118278274758623261),(444,1053962173263995018),(446,5111783786803820587637561634480296),(447,1080980472493310064),(449,27717009470),(450,9187564044322940010673),(451,11437499272096421175334),(452,1103501219140788375),(453,1135043452049530969),(458,103366375415984),(459,1693423836756484184),(461,9187564045974489211056),(462,1504245711217672206),(463,856730678146176996341057290266),(465,8855486620552029077654),(474,106394770402106482864431191),(476,1135026961186775067),(477,579418202788067001072802578458),(479,16913121404),(486,75264524430417142960513192),(488,12470404365078758055954),(489,282280555275775397087943393298),(490,23287824446),(493,76170960693846115024109615),(496,1089990970954121427),(497,65894427117316265315844242),(498,1089988771796639890),(499,9187568539678109270162),(501,131953878229050),(503,4237315833064303522959802078134545244209348674),(505,12765583798203610259485),(508,8458081755156015649691427482067026),(511,38689426536200734379425806),(516,75264561580636310078939310),(517,9187577558973267247304),(519,1540279456911474758),(520,1540279456911474710),(521,1540279456911376406),(522,1540278906820018198),(523,981838051121242199),(532,9150566915653623300158),(533,122408203798455938494070850),(537,981884786002575423),(540,14832845001),(543,132504976629838),(544,11142315338119512449038),(549,128657222615129),(550,1116991675178483841),(551,9150639005139001679915),(553,1558296054712647754),(554,1558296054712647706),(555,1558296054712582170),(556,1558295504352788506),(557,117659959222411),(558,118211392954503),(559,1812127759),(560,968382784086392978),(568,136354072633434),(570,1080990361251618863),(571,576514084792107070),(572,309521584070549423609587621913),(573,16913244378),(574,932353984919879819),(575,1585337444088905816),(576,75264524637600868231209134),(577,1035927973007777808),(579,57491443542417847953778846112267059206),(580,316947410622438421332469669935),(581,15369437304),(582,12765583798204147130397),(584,20335034430),(587,5050916749743495842771508758438082),(588,194621209362531),(589,138552290582606),(590,1135039063197065312),(591,16242229475),(592,16242262243),(593,69519950035413760782459014),(596,4722884429266077171738),(611,13892763787),(612,4722762847470307754006),(620,9298280542510018601129),(621,963872581348958266),(622,846820508149126327687409426454),(623,8855473083357954695207),(624,1121523862846480534),(625,1135044011537260713),(626,891425031574052344718489354278),(629,132506654736553),(630,38690090862199910749888537),(634,1080992019110232232),(635,1117020816129196200),(636,9150666051479267508390),(638,851282596369686674),(640,63145347830456800377835441619514777626),(647,130305953980587),(648,16913399937),(653,28186771518),(656,4722780864068645797914),(657,9187573047676252905653),(658,4722888963653842223154),(659,9298276038911934242894),(660,74962256293718159898493070),(661,13429788193594314162220),(662,138552290320477),(664,532372856547274895651708911754),(667,4722645736836559159318),(669,38690090731581227435180057),(670,1135039063399415980),(671,132506990739625),(672,14697857120),(692,38690238458685345057439806),(695,96768767647783),(696,1121529364296949929),(697,28992077886),(698,27918336062),(700,842273747109200022),(704,28723642430),(705,28455206974),(707,7708172398800220013494626989596701),(708,93698170950976262201860146),(709,38689020838445948128845853),(710,12765561280206010277917),(711,38689869460746876463071270),(712,13724936103172250435636),(716,117654254460956),(720,1035947767908229147),(721,113262181400639),(722,12618662935181008764995),(723,1135043461982617785),(725,16711983320),(726,4722888963654916128830),(727,104580053358461655569883162),(729,12483674158),(739,163354646046384696539016463816118745096239),(752,21436337017990776510984055863848067086),(754,599232499886541710892159123602),(757,277331515939597768003812868140),(759,1121528813870399686),(762,4612194984015730008106),(764,1035947225669755014),(766,138552827412569),(767,4722848401019082522671),(774,14351864145614343323654),(775,563003285909995582),(776,14315123789751604543522),(777,4722830383871055749134),(778,133048558166095),(779,15089887040847405711394),(780,3449191),(781,1035927976296177703),(782,1072111691360620170398830813226),(783,2616715591679679256470698315931670),(784,3547451),(785,4722645732437975711782),(786,1135039612953886923),(787,133054732320865),(788,576493741612023834),(789,3514641),(790,12987624833857400610908),(791,106394770402113085168943201),(792,3514649),(794,3416349),(795,3514653),(796,8486484121854260568154),(797,14499591230488700059682),(798,106394770402106482864431195),(799,4722884429816101527578),(800,14499591248083033849922),(801,38690090848697359949873208),(802,1053944573828915243),(804,38690238436166247341850686),(805,3187015),(809,12987084357369814777885),(811,3547439),(812,11437499272096421175318),(813,837768498281513018),(814,13893157015),(816,12416639104),(819,3547447),(820,1026919682631098536),(821,3383611),(822,264937908971150434294726705166),(826,316950433453550340663233151036),(827,70126220951324129169359015),(828,14647165200672710262850),(829,8633913996085943459883),(830,9298280542513306984628),(831,2028448957264014187361744988487686),(832,4722929486155286560797),(833,136905372663977),(834,1035908187906162790),(835,1089951383434608754),(836,123314123386405014953541657),(837,1080944184179867760),(838,136903694917813),(839,9187564043226314367183),(840,9187564044322335940742),(841,136905439977641),(842,13245041498340280549398),(843,1080963977804906559),(846,3481935),(847,3514703),(848,307042983687451524422865059874),(850,80273610948636),(851,73449032767664997121982584),(853,316947410253454002462005059606),(855,3514711),(858,113259496685702),(859,3383643),(860,2842935),(863,3514715),(864,828762948898177171),(865,132503029923886),(866,1053922586415644778),(870,1121528812595069101),(871,3514721),(872,15705358563),(874,136355079839911),(876,1035930177266040893),(878,5050919227134547044952727841259688),(879,873799495061913738),(880,15827788350986566361114),(881,1089999768255258822),(885,6125867125761287662362824324538382),(886,1121515066753458342),(887,3383659),(888,11621863147636018077725),(890,128649974784079),(895,9187505471139035340972),(896,8597218666330316988586),(897,9187564043226314096808),(898,24764219454),(899,9187564043223428407462),(900,127557845835904),(901,3481969),(902,136347495702607),(904,9039467608200689729596),(905,21436154476303134535663187721095340074),(906,3449203),(909,1040432681274695830),(910,13761568335255637671942),(911,1121528813870317752),(912,4722929492202868949052),(914,873795096478441611),(915,56524034363530048621887623),(916,118209245298823),(917,4722848400468722704410),(919,916146359274931756155043266610),(920,563003285842886718),(921,119860592648282),(923,284755528844462387203567468569),(924,62569069307998209462886534),(927,316947410253449496659394502678),(928,3383667),(929,927844335696650318),(930,571996610354788214841436921990),(931,1040455772025577647),(932,316947410474810426097557692478),(933,8523238031402606968974),(937,12765628834750780792858),(942,1085476923818508455),(956,80273610948632),(961,9298280542513307254996),(963,1135035756072116315),(966,842269348727013518),(973,1117025210551607425),(978,23690477630),(984,38689869393186286123597850),(992,596758131740044746872449204366),(994,819735405792378934),(996,837749804301860922),(997,38689574245281106435366974),(998,8486331036855090684078),(999,1139539362478129323),(1000,927821796849270862),(1001,1053956125815570603),(1002,4722848421910810181674),(1004,12617964804669589348377),(1006,16106913871),(1007,1414228693244788762),(1008,284753715345052506867613786141),(1009,136905372786883),(1010,8486479664990051819654),(1013,119859250438202),(1015,284757342233196325944452268058),(1017,1053962173465329862),(1018,1135006073687965820),(1042,100953829351488370453856270),(1051,287236849089221411937397956637),(1053,14497112150),(1057,599232500292505204447992463560),(1066,136343267500048),(1071,1089937637928304702),(1072,75264229489690740807606447),(1073,117570471080877648846643206),(1075,1121523315976560841),(1077,136905372827849),(1081,1085496714625147046),(1100,199027308986435),(1124,981897975645864011),(1125,98416358219918),(1133,7637825844359334084742),(1135,103367400792108542871592982),(1139,1089973376687325319),(1150,1932092074401251350),(1151,95665095704625),(1152,103367400792108542938767439),(1153,38689426536201284672176175),(1154,196819561537571),(1155,118761685925959),(1156,1089990971155439762),(1157,12987084357369814802520),(1158,2941231),(1159,977397680795213975),(1160,41875732791404047301230847084618776759),(1161,136905507012789),(1162,136354877718617),(1163,136355548889177),(1164,3449209),(1165,118761685901447),(1166,4908922536241863292571459472711718),(1167,136901815607472),(1168,72846193157825370428661928),(1169,70729023460480331253432367),(1170,120410952851598),(1171,4722834913862317752358),(1172,1049465169229701254),(1173,131956831207521),(1174,1089987120515678387),(1175,3481959),(1176,7505090787060779112545627602010162),(1177,60148782410283459019259942),(1178,1053968764360220768),(1179,38690238350583557750235161),(1180,53332287348752),(1181,4746544389966239576236831178874918),(1182,9187573055923462529205),(1183,131955757547609),(1184,136904701403248),(1185,12618009843414642122777),(1186,91277699689437103546294314),(1187,75264044828578176767950990),(1189,12550144090),(1190,1080983764853334109),(1192,113808983547975),(1193,13892698183),(1194,113811266068646),(1195,72544146377539579370864806),(1198,6789226077373867409555),(1199,113813212414091),(1203,1044962122311065775),(1206,819733752497750062),(1207,1121530463808970936),(1208,9298244509316563935374),(1209,3449143),(1212,3416379),(1214,1134987379708313724),(1215,80273610948704),(1216,981863339888590894),(1218,3481903),(1219,657604169670852686),(1221,78621524475950),(1222,1053937981860438159),(1224,56826413423925238221193367),(1225,1121528813870399654),(1227,127008760782983),(1228,3449175),(1233,3416445),(1235,113811198787734),(1236,6863017558368784269427),(1238,113811266068650),(1239,14315123807345938333762),(1242,78624410157102),(1244,102814740168794),(1245,96217603424395),(1246,102816082477195),(1248,16106922063),(1249,132503769120943),(1250,2580791),(1251,842274847359090751),(1253,3416411),(1255,34760011924706101771681818),(1256,127008023109774),(1257,1135004421198839854),(1259,16913465473),(1260,16644964481),(1261,136351656714294),(1265,136905573990589),(1266,1040432130981970062),(1268,8929260079443331440723),(1269,842269348726947979),(1270,15503745190),(1273,136354877939814),(1275,134702658117778),(1276,100617059377294),(1277,16711983288),(1278,1914089222441812010),(1279,132503836164269),(1280,517250467903347459517702984790224400875586),(1281,16913219677),(1285,16174678121),(1287,981886983415644295),(1288,136351858475181),(1290,16174678125),(1291,132506721845357),(1292,132503567728809),(1293,118211392684167),(1294,13356510176286385987626),(1296,1695939),(1297,8486484158686758821927),(1300,41376927422658410936198717563786805270),(1303,68915929865480813361356946),(1304,1135037413930401964),(1305,113809588076679),(1307,8486321992267675230262),(1308,153521491862228812826698629134),(1309,75264524642109965081100456),(1311,2028404384168011861222355525255174),(1312,2170465435547780508135207559380998),(1313,6510207004),(1314,3416435),(1317,16107815009),(1318,91277847263391892178780174),(1319,896376796195283413657660768326),(1320,136345884762167),(1321,138553095626845),(1322,3039591),(1324,284758551638698843234070356047),(1326,16175136943),(1327,14020628948305098670140),(1329,13651153631026661179442),(1330,284744949599716521441556217878),(1332,8412526042313250930856),(1334,2973999),(1335,8523413693231168536719),(1337,1135039609732268201),(1339,7158129430352400441490),(1341,113262180704314),(1343,16107815008),(1344,56826413423925238221193362),(1345,64986920929199874894807174),(1346,851283145722814630),(1347,10335928343),(1348,13893189807),(1349,136904768684201),(1350,13208332681418425950255),(1352,129207314800782),(1354,842269348727054478),(1355,29319845722928921511976982),(1356,873797845257437327),(1357,968374534997622918),(1358,132502963724459),(1360,1026919682966675598),(1362,13651108582383788974135),(1363,98967590600720),(1366,3481963),(1367,103915594293390),(1368,96218677321870),(1369,102816551944246),(1370,11585073225236054728730),(1372,3416427),(1373,981864992377716829),(1374,7158124910807975280774),(1375,1053962173397336139),(1376,132503769112745),(1377,98967590600800),(1380,131957099675745),(1381,981897974974726161),(1384,1090003058870198289),(1385,16175136817),(1386,62266837853094002950226054),(1387,100067235586064),(1388,7584096284),(1389,16106922012),(1393,11437733460926311882774),(1394,14020088508102268911676),(1396,102266795712559),(1397,100067235856447),(1400,118761685573767),(1405,153521189446297461233054695446),(1407,8412692695292619317442),(1408,100616455241779),(1411,930969599781064652067789275161),(1413,85221144526906),(1416,136905573728361),(1418,9335174029561080512725),(1420,136905372786863),(1421,1053955568609878044),(1422,131953878376506),(1423,119310837670039),(1425,101167352160403),(1428,108202698242195238399959087),(1429,4612122917624525439038),(1431,13356005721448725102666),(1432,136905372786864),(1437,1040449725517127830),(1438,38689205310399632647012378),(1441,1035925232752582790),(1447,113809789468811),(1450,132503702012077),(1453,932346290217803914),(1455,70729023428980979902242951),(1457,69521204589670402503540930),(1459,8486331036855090659496),(1461,13208413754460270772294),(1462,7584096280),(1463,1121523315976634537),(1467,1121530463808970968),(1469,103371201321300480420937750),(1470,118210855911559),(1471,7302553858654636807934968194465862),(1472,6936818044362321772691),(1475,1040450275608510671),(1476,136905372827879),(1478,136905573990583),(1480,75264635363083714307678375),(1481,13893132463),(1482,9187568539678377894089),(1483,11811659833),(1488,4746653355894328173782950527434919),(1493,1117020814585421966),(1498,940873120095320660024565923891),(1504,2974039),(1505,284758853980834210783664201807),(1510,1085496718383251629),(1511,136903694131257),(1512,1966286),(1514,10334953487),(1515,1666456664415027250),(1517,8929206035155875692742),(1519,1612398074985767010),(1521,100067437764751),(1522,819750800968704143),(1523,1080983771161567322),(1524,103372086783084842814472214),(1527,12617973809),(1528,12618090910408166268950),(1531,9298280542513911234761),(1532,132502963200105),(1533,132498466873393),(1534,1135039612953878729),(1535,12618090910408166268998),(1538,412452804664061044500609060021307602845721),(1539,136901815623856),(1540,1040455770549117063),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,9187577558973266985127),(1545,911199133549168778855748345964),(1546,132506923630797),(1547,1080962878159519856),(1548,9187505488733838868674),(1549,34760011924705551143452694),(1552,1139547610493149365),(1554,1612416766616059942),(1556,1135041812513849533),(1558,5111783787408652626005325860470984),(1559,13355924648408021327914),(1562,1044962120163614886),(1564,111829881506892948957519927),(1565,1914087023150121030),(1567,73450729886136926427553966),(1569,129206509478086),(1571,1044962122311327951),(1573,136345952133148),(1576,13893156879),(1577,1026942225639629000),(1578,1117012560865607769),(1580,1094493471136735379),(1581,2089335797133173826439968242941962),(1582,119311374639304),(1583,1139547609419415733),(1587,1117020814585495727),(1588,132506923409584),(1590,8412566580757278351528),(1591,70729023460506727251017897),(1596,8929061902373466046630),(1597,131953543487662),(1599,1121523315976298665),(1600,927841585306451985),(1601,12214738998),(1602,16107618358),(1603,1049448126799470726),(1604,128106460790951),(1605,1080963972637048849),(1606,139100503318704),(1607,1116992769656299574),(1608,114852675792881974466011165),(1611,13651153631026661310546),(1612,9298212975316300472413),(1613,69521167673659856820289670),(1615,8486322025257252274310),(1616,8633913992245169733770),(1618,132506923172011),(1619,5111783787408652625982233968566452),(1620,13893157039),(1621,6789226075725338370219),(1622,842273196279382070),(1623,851283146125410358),(1625,94905289007702009469853725),(1626,16175169711),(1627,96218677100583),(1628,136905372336297),(1629,132506721837225),(1631,1103514961828012178),(1636,15975159617400802197518),(1639,131957033476281),(1640,13355929156955920621615),(1644,1117024664419115104),(1645,873796744135131270),(1647,136901480038566),(1648,113809520967819),(1649,76472970630178407433207976),(1650,1103485825038319788),(1651,136904768684215),(1652,8633913992245169840270),(1653,7158165463545855164550),(1654,1040455773166624934),(1655,75264635363109004216041640),(1657,69823804979453883109982342),(1659,981846847213936687),(1661,13356375050707324993643),(1662,75264635363083714307678358),(1664,16711983318),(1665,9298212923638247186507),(1666,16644751449),(1668,963883576465236046),(1670,1085467577835462710),(1672,909827189817065526),(1674,133048558100567),(1676,13208386729564038815782),(1677,96768767614991),(1678,138552290541665),(1679,13825220636),(1682,130305752514731),(1683,108203104088588605979025455),(1684,599232499111769452597506064552),(1685,16175112368),(1686,15705333939),(1689,101167351849095),(1694,16242204843),(1698,1121528810917257389),(1700,13651113095330339184727),(1703,124806650757288),(1704,8412557571359201657000),(1705,1026919682631073959),(1706,8412526040113757872262),(1707,102816686661805),(1708,1135041812513841332),(1711,68915745429567472613580967),(1712,9150404784419448447030),(1713,136901815558313),(1716,11437733490063571353655),(1717,1085495065290563751),(1719,1040432681274720431),(1723,16175128745),(1724,1058472918575866025),(1725,9298280542513306992820),(1727,1121530463204958380),(1732,1053910490579599466),(1733,927840490828922958),(1734,8486430115490425069607),(1737,8892366571509669748870),(1738,8892366571509669814442),(1739,113811197747223),(1740,1085492316847087784),(1742,136905506881717),(1744,1139547057851531384),(1745,132503299317935),(1750,96768768688143),(1753,4888640139938535766528438799007911),(1754,960671695881713977011655163933),(1756,8855491099955487432747),(1757,138552290582625),(1760,139104395657389),(1761,981883686357368922),(1762,16980517037),(1765,1116994968679555130),(1767,1135043453861503065),(1769,1135043453593067613),(1774,1135024762163830873),(1775,1035883995898519639),(1778,8929075414271926919334),(1781,6789212565475876470904),(1783,1135026960448888925),(1787,9298280542513306984598),(1792,73148609120704910645952681),(1794,9298212957725321977899),(1795,1040450275608486038),(1798,8486349051803691532462),(1802,138546787524705),(1803,15368855649),(1804,1121528813870317751),(1805,9187582062569740214446),(1808,16175161517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4945a781c50071 0x1443fc85fb045a 0x198414340998ffa 0x16c12180990bf6) (w 0x39602887f90baa 0x2ec402873f0f39 0xc7c400877b01ca 0x200c02d82430132)) (q (w 0x17ec2ea85db1022 0xf404280510ff2 0xf600087f70ffe 0x14414382c7107d) (w 0x4442fd8039054a 0x5e42ea8d7a80b7 0xb8c17082df1586 0x2162fd8039054a))) (q (q (w 0x25fc04281b90595 0x20fc0e282851102 0xa9402880d10196 0x21602d85fb0072) (w 0x34cc41f822d130d 0x16c0428117050e 0x17ec0288039054a 0x321202dc5fb002a)) (q (w 0x322a042c2f91a1a 0x8ac0428caf0d26 0x208c02888170466 0x1a4c64240998eae) (w 0x73c17c40e5995e 0x2642ea80e50596 0x17640078051102e 0x2660288817138e)))) (q (q (q (w 0xbe404281cf1701 0x2160078051102e 0x11cc072c6751565 0x21416682e31066) (w 0x264418843d0bb2 0x1e7c411877d0bf6 0x40288817138e 0x392042c03d00b6)) (q (w 0x1a5c65c8831191e 0xb8c41984731906 0x17ec1668caf05ea 0x14440b879f1046) (w 0x30643f2895e8133 0x173c40b40e58b86 0x32fc072412580a2 0x6e41d282cb0586))) (q (q (w 0x33b42ea85d912e2 0x8342ea815d0942 0xbe40928c830d2e 0x206c41385d90132) (w 0x2d3c06c807d138e 0x21402888170f8a 0x401e805b103a 0x2084055882e810b)) (q (w 0x207c21885db0baa 0x20c08b80bb01a6 0x14440b85fb010a 0x1e7c411881d0efa) (w 0x21601e805b0002 0x286c4178737103d 0x1e7c02888170baa 0x40408988211046))))) (q (q (q (q (w 0x1df404280e9195a 0xf402d8817103a 0x2cf201ec00100a2 0x10c41e586ab1b2e) (w 0x6543e2405b8bf6 0x117465689a7019a 0x1754417805b000a 0x20842e7883308d6)) (q (w 0x205c40e803d0bb6 0x43be800100a2 0xe9a000c0011046 0x1c6c430405b8bf2) (w 0x16c384408589c2 0x2d6c003808710c2 0x279202dc039054a 0x21406a805b0372))) (q (q (w 0xa944fd8b5b04f6 0x42fd89f90072 0x2af2042c03d010e 0x20e442880f90e4e) (w 0x21401e800100a2 0x31b41654099822e 0x22140a681e503ce 0x14441c803d0002)) (q (w 0x3e4116828b010a 0x20e404c80810fa2 0x401e8051010a 0x21441c803d137a) (w 0x27ac41c409980a2 0x32c3e889b500a2 0x744000809901a2 0x223a055c085007a)))) (q (q (q (w 0x39621384350b86 0x13441fc82550a4d 0x3945f881a30d52 0x1e9c1e5825d08de) (w 0x2abc24a887f1b16 0xb2c44888890bb6 0xa0413f85cf0bb2 0x223444380ab029a)) (q (w 0x3f40ce85d513ca 0x32c3e88785136a 0x21f404c80bb01a2 0x4042883905da) (w 0x17ec028803d03a2 0x355c0a68d508003 0x5ba01ec289050e 0x94c6f580590ada))) (q (q (w 0xa1c67e871b029a 0xe415285a90512 0x26614081e8810b 0x26466f87111721) (w 0xb340df85d11112 0xdd417c8ca71122 0x409a820100b2 0x222c0428039054a)) (q (w 0x220449b87a68133 0x224406a887d0f0a 0x5345c88d8b0b3a 0x21401c82a50002) (w 0x4544f240ab8132 0xd4c27a84cf1a7a 0x1bb41298b1f0b82 0x16a41028a2f0d4e)))))) (q (q (q (q (q (w 0x29442882a513f6 0xba2072c03919be 0xbe41968de50b92 0xa9404c80ab01ca) (w 0x29a204cc0850072 0x6fc4d640ab98de 0x174c36885230156 0xbe41ba89fb0ba2)) (q (w 0x329a072c039054a 0x37945c885f104ba 0xa941ba82f901ca 0x35402d40e58072) (w 0xe41528157194e 0xcc0dc812280b7 0x1ce20b7c1f1074e 0x24444f6816f0056))) (q (q (w 0x31e405286ed04a6 0xe4152805b19be 0x5be043816e80b7 0x30841a984f513da) (w 0x337c63c80a50dda 0x2a820cac039054a 0x6545c881e50b3a 0xe415289fb00b6)) (q (w 0x165c550405b840a 0x1a9c66f8b9103ca 0x394102820100b6 0x27ec2d480850132) (w 0xea202dc039054a 0xe9a042c305060e 0xa942e08099898a 0xccc22440e58072)))) (q (q (q (w 0x6561fd83a713a2 0x3940ca80990e11 0xe415287cd0133 0x4c467241958502) (w 0xbe404c8b671822 0xa0401c82a5032a 0xe470d80e48133 0xc404c813302c2)) (q (w 0x297c6094099822a 0xb5c30e870f0e7a 0x62c3d688c7093a 0xa9441f88c1117e) (w 0x172460381f3002a 0x301c63d8c790ba2 0x7404c8039054a 0x37942e8892281cb))) (q (q (w 0x84415280e5059a 0x7404c803919be 0xb5c07981188133 0x172c2eb88c7114e) (w 0x150445340e58f5a 0xad415d82d701e6 0x62c0eb864f12f2 0x543d680e5117e)) (q (w 0x844144813b11fe 0xe41528099050e 0x7400a88c1107e 0x26400a88808133) (w 0x16e000805b003a 0x54c17c85f11821 0x31e204cc2a302ea 0xa8c09980990b92))))) (q (q (q (q (w 0x264288805a8133 0x16a04cc05b13b2 0x1b040b740e593b2 0x65c2ce8cfd1722) (w 0x35444f4153854a 0x123410883cb050e 0x25e44e580f30576 0x36e40eb864f0f6e)) (q (w 0x4ec603801d03e6 0x305c63c82e700b2 0x22c447988c102a6 0xa942e585cd0b92) (w 0x222c288886f1092 0x39404c805b0002 0xa1c4bc87de82c3 0x1eb408a864f01e6))) (q (q (w 0x229c0c583a703ae 0x74152883f117e 0x31e42e684c50276 0x172c2e482a5032e) (w 0x11220b7cc0703e6 0x17046738c470b36 0x219c6aa82e702de 0x31e469484a102b6)) (q (w 0x65c4fd85cb0b92 0x2640008881054a 0x16c0b0860b01ca 0x2c7c250895682c3) (w 0x33f45c885c906a6 0x362c2ce8c2118be 0x31e20b7c2a500b2 0xa940ab89ed02a6)))) (q (q (q (w 0x355463c41538b92 0x17240a982950016 0x5842e5805902de 0x39415289fb0132) (w 0xe9a005c05b0a22 0x8a447381150fca 0x13c45c6896f00b7 0xa2405289f70b82)) (q (w 0x26600582a519be 0x337c04c80b11bd5 0x275c00585a9054a 0x2c606a88948133) (w 0x16c01c82a50799 0x25bc5c685c109e2 0x337c14480a513ee 0x2c04c8039054a))) (q (q (w 0x94c4b785e480b7 0xa9414082270452 0xb544b884488133 0xa94675811501aa) (w 0x38644b7859f0196 0xa1c3e680311282 0x26615285430132 0x94412e896f16cd)) (q (w 0x2661528099180e 0x2d9c01881c31aa9 0x27fc6f540cb850e 0x27ec2d48c070196) (w 0x82c6a940e5854a 0x26415289fb01ca 0x3964eb80388133 0x304005805b0132))))))) (q (q (q (q (q (q (w 0x18243b9405b8016 0xbec11140998eca 0x8408a8baa8183 0x54e17d8287050a) (w 0xaec07985cd1169 0x193c4bc81530422 0x368417c81f303b6 0x306c451415385f6)) (q (w 0xd5c14480bb01aa 0xe9c1d283230daa 0x173401088b508da 0x4e4304815300da) (w 0x54e17d80390b92 0x2b040998e010041 0x54c0b7c5c902c3 0x182442687bb0182))) (q (q (w 0xbec1178039003a 0x54e0b7800a8183 0x5be08a895d130d 0xdcc2848bc117d1) (w 0x3541d28d0506ae 0x1b040978ce10176 0x5be42e8b4302de 0x20c06885cd141d)) (q (w 0x230c49a816e81a3 0x34143f0416f917e 0xc8c19c8357112a 0x229c4c383a7074a) (w 0x3440b785cd1646 0x1eb40a98ac3191a 0x8bc060883f1186 0x172c22780010b92)))) (q (q (q (w 0x2c02d82fb0072 0x16e005805b1b8a 0x16c440843f0029 0x16e0058001003a) (w 0x8440f68115050d 0x30615c82b70302 0x17c031843b0075 0x1cd40878653048a)) (q (w 0x19ac31b86bf0d9e 0x1e9c03b80c10ce6 0x11ac441875f0f0a 0x220427d85d710fe) (w 0xb3417d8891054a 0x82421f8039180e 0x1774291806a8077 0x1b4460382fb1a56))) (q (q (w 0xa941ba88390076 0x16c104843f0072 0x282c25e405f8016 0x146c24a813b0c32) (w 0x17c2e9888d1bca 0xdd44438c070002 0x82421f8039054a 0x16c41c803b1112)) (q (w 0x10fc01c8cb90016 0xee005805b0412 0xa8c01c879b14d1 0x824695829f054a) (w 0x18e02c8ce280bf 0xdd44e1886104a9 0x1ac072820900be 0x17c4e18d2b00c6))))) (q (q (q (q (w 0x1944eb405f8412 0x2ac2e885710072 0x34ac02f81330262 0x2c02d803b0412) (w 0xdf201dc5cf0017 0x301c7068c3f09b2 0x5e433e405b854a 0xafc16f8ac3050a)) (q (w 0x175407282a505c2 0x131423e812080bf 0x19f408a80a30596 0x56c1078135037a) (w 0x16c1528285050e 0x153202dcc0709b2 0x7146fb84d10e0a 0x17c60381f300b6))) (q (q (w 0x231c2ec803f0baa 0x54460885d1102 0x3942888001003a 0xb2a01fc00b0076) (w 0xb7c1ca81e10222 0xa140a681551aaa 0xfc6ab803d044a 0xec07282a513f6)) (q (w 0x714144403b8016 0xfe152803d99be 0xe2202dc5d50015 0x38644b785ef17fa) (w 0x17644e187cd0942 0x15c46aa82df072a 0x8940a8828700b6 0x27ec17d803f1a8a)))) (q (q (q (w 0xee01d800b054a 0xec00585cf01c9 0xf7c06784248017 0x13cc65d403b8672) (w 0x16e217847e807f 0x3c202fc083022d 0x181432940638962 0x4e009872480d7)) (q (w 0x242a03bc2ef1289 0xa9411740a38c0a 0x33e1d880008183 0x2c1a068c0510cd9) (w 0xa645b140f18c02 0x48670c8480821f 0x10820a6ce190811 0x180c32440ad815a))) (q (q (w 0x556302868082a7 0x30b20adc6010ce9 0x15c436e416f8b56 0x65e0cf81ec832b) (w 0xffa0cdc6070c85 0x294056419f85de 0x68e3008568815b 0x6520dec2a10529)) (q (w 0x265c4e84195854a 0x29b40ef41c599e6 0x10f40ad41e98a0e 0x3cc3d6415b88e6) (w 0x3cc60281da841f 0x1d943d6878b00e6 0x2c14f8c8d03e6 0x88e2d988a7107e)))))) (q (q (q (q (q (w 0x17246e081611585 0x30417b81a082c3 0x17ec227822302c2 0x27642e785c91186) (w 0x173401c86090b96 0x68405540c181ca 0x22ec0608209191a 0x173c4ec86090b96)) (q (w 0x2762055c03901ca 0x2ac46240c1996a 0x396304870c8157 0xe600580390156) (w 0x122c6f58d530509 0x2ae01c82a50b52 0xe4c53f89c10015 0x1f342ac41618016))) (q (q (w 0xa9418a8bfd1462 0x68601c816105f6 0x122c1048d5f1385 0xa9401e81610b52) (w 0xfec48742238072 0x48434885c10342 0x176411282870446 0x122c01e8d4502a2)) (q (w 0xe417d82a50b52 0x1cc3ba403d82c2 0x5845988b668243 0x6520a8c039054a) (w 0xba46c481c30ba2 0x544108825101a2 0x7442a185a914e6 0xf44278c07059a)))) (q (q (q (w 0x58417d82a50242 0x652090c00b0072 0x301c0b085d11662 0x32e406541518072) (w 0xa1c018869104aa 0x301c0b085a90916 0x52018c039054a 0x84449d40158c0a)) (q (w 0xb340e8800b0062 0x20fc0288039180e 0xf409d8121002a 0xa1a018c1d102a2) (w 0x163410883cb0162 0x229c3d68a0306ee 0xa942e885d71186 0xe40b082fb118e))) (q (q (w 0x1b8a065c03d107e 0xe1470c893d163e 0x2c1c982870f9a 0x8340558039054a) (w 0x12f2090c1610416 0x25bc26888bd126a 0x1a9c12984e11186 0x186406581210502)) (q (w 0x193c32889791396 0x1d94028807303ba 0xf415285a9107e 0x7cc09d800b03a2) (w 0x584105820d0156 0x3472018c0390062 0xe4c0188015802a 0x2c0b0803905f6))))) (q (q (q (q (w 0x82c10686a68063 0x58401c82a50b52 0xbec1c980148243 0x5601c800b02c2) (w 0x22f402e83270031 0x225459881bf0392 0x44406a811505d2 0x2d4338869d0dbe)) (q (w 0x8a40908c07059a 0xa941448cdf0422 0x1cc01e883f10ba 0xe40b082fb0eca) (w 0x6600580150062 0x22f422085e10921 0x230c17c870703e6 0xa9400c8de518f2))) (q (q (w 0x20fc0288cdf0422 0x231c3b28073007a 0xc401c816105f6 0x32a00cc00b002a) (w 0x6445f86710d7a 0x1fbc058405d802a 0x4a428a80f506ae 0x51c09f81810306)) (q (w 0x1744c281dd03b6 0x8fc45e849f0a9e 0x229c4b785c1084e 0x53463c88c303e6) (w 0x17440a885d713ee 0x1d940398019117e 0x216c3ed883f00a2 0xa2405280151172)))) (q (q (q (w 0x2c0e8803119be 0xf40b08039054a 0x564ff80aa8017 0xc6c6528a310aa9) (w 0x13c45c680d50892 0x368c12a825d050e 0x122c0f68aaf0cd2 0x82453989c30b52)) (q (w 0xbec01e800b0b66 0x660b08039054a 0x4541438da30029 0x8244e18a730032) (w 0xa9401e800b0b66 0x2e01c816105f6 0x22f44618935124d 0x662968476802b))) (q (q (w 0x149452281d913d1 0xe60ba84ea8063 0x57201ec7a50c79 0x340c45b40398072) (w 0x1743028abe80bb 0xc42055c511087e 0x229c44088bf093a 0x240c3be40b18a22)) (q (w 0x270c5e840cb8f1e 0x3d6103892081ab 0x12fa090c327081d 0x2c00241298646) (w 0x20a4061878e827f 0x1c820a3c1210822 0x8f20a6c5550a2e 0x16ec2bd40a5814a)))))))) (q (q (q (q (q (q (q (w 0x64462c823100aa 0x8c41ef803b0da2 0xdec187403b98b2 0x1db4188876280ab) (w 0x23ac0d988e282a3 0x57644f88f31162 0x133a014c0290975 0x18141da41619a7a)) (q (w 0x52426041758bbe 0x11b439941498656 0x2cc20c8c4771a3e 0x26bc3b980750d86) (w 0xeb421b843d0d7e 0x1d6c23b85810756 0x1d63a687510ece 0xf4a0cac39317a1))) (q (q (w 0x1ba40768b7f092a 0x1afc49786410ea6 0xe6421b8431087a 0x16042c183ab075a) (w 0x1d43b584771656 0x1d9c3ad81950a86 0xd743b284730c0a 0x156c5fb40758e9a)) (q (w 0x1d84483839c8343 0x160421384310d3e 0x114c1e1807508ee 0xd743b284730c0a) (w 0x1d9430283d50e9a 0x15742ea877080eb 0x268c22985030bce 0x1b1c36486b70dde)))) (q (q (q (w 0x39c4e141c986ba 0xfc2188c6d0ec2 0x145c0e4863d08fe 0x1d64104874d0aaa) (w 0x2c03a805115ae 0x18142ef83930ed2 0x1d60ca876508e6 0x47a0e4cd771b31)) (q (w 0x125442241d9817e 0x28dc4154223908e 0x89e0c58076844b 0x19fa115c32506b1) (w 0x2ab4527422d8652 0x8c62688bde845f 0x22a446a8d49112d 0x15d2119c4ab094a))) (q (q (w 0x6cc3b640318062 0xac519423b8ed6 0x90e35784108057 0x91630486051b11) (w 0x1fe003807f06d9 0x155c00389290559 0x32e401681bf0352 0x13e2132c9c30412)) (q (w 0x187a133c4cb02fe 0x2cc4016426b8796 0x353c4c9426d9972 0x2f9450d42719aa6) (w 0x274213dcced19e6 0x21c4e840b38166 0xcc2bc8c0e84ff 0x34f40b083410012))))) (q (q (q (q (w 0x292c273817482c3 0x2f420bac0010726 0x1e2c23c88c509ce 0xa06000839302ea) (w 0x51c142cddf1179 0xa0441142878002 0x2664363828702ea 0x280c22986bb0d6e)) (q (w 0x5d61e585df08a2 0x1d62140c3271835 0x2ba42d940cf819e 0x2bac1d88ad6850f) (w 0xa56005828b8002 0xa6621880c3152d 0x33a14fc2f518d9 0x283a067c5d900a2))) (q (q (w 0x39c22d42a181a6 0x14406783548547 0x6fc0e18700819f 0x41c985a2854b) (w 0x9f400042b78016 0x403a876c84fb 0x290c00083b1019e 0x29640ba40758002)) (q (w 0x11442ef800b1406 0x230c2ab800106ba 0x82406788bf0baa 0x9f415b80751182) (w 0x5e454240cf852a 0x270c0bac557053e 0x824067800501ce 0xa5403a88bb1182)))) (q (q (q (w 0x33e13e800b056e 0x134403a8a5d1181 0x1d614a827d019e 0xf603a85df0079) (w 0x16c42bf85d51185 0x2314528851b1232 0x275c633803d1046 0x155c268800b00ea)) (q (w 0x64c37f403d8bbe 0x139c14f802d1386 0x34ac005803d1972 0x1d40a6403d8aae) (w 0x270c50189d7059a 0x128a067c4510bbe 0xa9401681a9000e 0x155c0678cb909ce))) (q (q (w 0x33e01e800b1386 0x139c37f8a9d0e01 0x33e0678d2b0016 0x23ea0a6c1590355) (w 0x176c2e788b300ea 0x5e62ed88b282b3 0x56602881591095 0x22340d5c6151185)) (q (w 0xa5619e88f284fb 0x5e2152c1391185 0x13fc014417988da 0x15440f984d10c46) (w 0x239428b81450aaa 0x23b447d868f07de 0x17642e788a10942 0xef41db8d15086e)))))) (q (q (q (q (q (w 0x11dc30c89a311f2 0x21c428d857510be 0x2c417815911aa 0x5e446183930f2a) (w 0x204414a87711186 0xa6152827d0f72 0x23e402d846d0f71 0x5642c086cf05f6)) (q (w 0x230c15288b3052a 0x56468a873082f3 0x22cc0bc88fb1186 0xf4c001836482f3) (w 0xedc1de847707d2 0x1dc4236858b091a 0x160435f88d50f72 0x86c1e9400382b2))) (q (q (w 0xef4395847707d2 0x3cc236848d076e 0x20bc46a87b90ee2 0x5642c086bf0016) (w 0xa82001c8b30006 0x5e400140838106 0xa94014884b1022 0xe46186151186)) (q (w 0xedc34441798bae 0x7d430b87b902aa 0x235443887ed03f2 0x4e42ba8979013a) (w 0x173447d81591186 0x62c005882f0006 0xa4425817911da 0x250c45040039022)))) (q (q (q (w 0x23942678ced0646 0xc48e82270276 0x146c2c18999130a 0x20bc0ac88c30272) (w 0x23b4250884b0016 0xa40d5888d02f2 0xe3ca87711022 0xf2014c20903dd)) (q (w 0x35ac4c9403d8412 0xa5c13b409d89ce 0x7bc3ae83a68273 0x3a40c38c8682b3) (w 0xd431486870ab2 0x7bc0c081b91a4a 0xe9c152884b03da 0x8240018087074a))) (q (q (w 0x1ee416b800311e6 0x9f419e88fb1096 0x6ae568877082f3 0x4c40ff427d8412) (w 0x9f613e800283ff 0x1bfc4e1829f02f1 0x2cc42aa87010382 0xf044798557007e)) (q (w 0xc46b85df0ee2 0x6aa0bcc00b04fa 0x5e60bc88fb05f6 0xf044798c670aad) (w 0x9f40bc86270ee2 0xd02001c8c30006 0x8a407a4179810e 0x159a07acd6f06ea))))) (q (q (q (q (w 0x183433c82190792 0x14ac15886fb0dfa 0x8c0da81710a92 0x77c31183490092) (w 0x24bc2b986571a32 0xe042ba8a450b06 0xa011c4950faa 0x1d43c440498ba2)) (q (w 0x1dfc2e785db0f32 0x174c001417180a2 0x6d60ff85568357 0xa10cc5d50005) (w 0x9f62ea84231266 0xa5630182d70231 0x18841c3856f0569 0x26ba152c21d0cce))) (q (q (w 0xa158c46708d2 0xbec3c942c38b92 0x1e64304860b0f2e 0x8245e842ed8c0a) (w 0x20b43058822861b 0xbb6176878a861f 0x982195c53b0f15 0x182c453432d8552)) (q (w 0x10c45b643339162 0x30c4164337927e 0x10d445a43398f26 0x10541e5833d8f12) (w 0x10c23f43458826 0x30c5f4434d8782 0x253415343558f16 0xcaa153c8c10672)))) (q (q (q (w 0x1912195c8c515d6 0x113c17d8db90c16 0x182c12243398b66 0x18147024245917e) (w 0x62c0e88339107e 0x8545204339848a 0x9d409e8143043e 0x1fd21b6c5fb04ee)) (q (w 0x14421b9cac30c0a 0x23a21bac3390b9e 0x216a1bec8bd0c0a 0xe0617d88790c0a) (w 0xe1646e86051171 0x139437482410c75 0x349c24a827902e6 0xdb41a788e9028a))) (q (q (w 0x2c2fd80030942 0x9140c2811b03a2 0xbec1c285a90a86 0x1f8c61a417386ea) (w 0x4ec0a2837d09ce 0x12820c2c37513ae 0x275c005834f0baa 0x1dd430287648483)) (q (w 0xe2616f837286db 0x208c4ed860506b5 0x173c4eb435b8016 0x175419c438f8672) (w 0x10842de8556872b 0xbe4154892d1322 0x2c1ca82c7057e 0xdd41c783390302))))))) (q (q (q (q (q (q (w 0x183437384e48733 0x1b40ee814903f2 0x24408b8985125e 0x9cc11c89910cc6) (w 0xafc17c828d0552 0x8442d4800b0bf6 0xdf424a8145058e 0x46c00184a1069e)) (q (w 0x9141ad8543031a 0xe0419c81d10302 0xdd41c782fb06da 0x17540058399000a) (w 0x2fe469341498672 0x1a6c55c86190a06 0x8e600184950d32 0x11821c4c2e10711))) (q (q (w 0xe2416580f90222 0xc8c19380050d26 0xe721ccc2fb0016 0x2ac03983990472) (w 0xdb4122835b0936 0xe54250834f06fa 0x5242ed81d10016 0xce41ba838f05f6)) (q (w 0x24bc0b942398302 0x2fc435886ad0cce 0x176c45b85d50006 0xbb406183810672) (w 0xbec2008ddd06b6 0x5ce3028375071e 0x3a413b86b908a9 0xbe4165861b051a)))) (q (q (q (w 0x280c45383cb069e 0x176c00184a10712 0x17ec0a483951972 0xbb406183390016) (w 0xdd41ad838f05f6 0xe660b981d10302 0x1304229806d12a1 0x261449786bf03ba)) (q (w 0xea62fd86630cca 0xb2c520801b1615 0x9e41498211043e 0xf2c49a83a904ee) (w 0x229c11f85d50006 0x176c1b9837d1406 0x83410581850482 0x17ec1cc81f305ea))) (q (q (w 0x30c1c283810672 0xd6c1c782fb05da 0x604122818b06ea 0xa00dc17303a2) (w 0x229c05585d50502 0x9042ed837d1406 0x30c0b9801b0936 0xbb419c81d106b6)) (q (w 0x6e1ba838f05f6 0xf1c28f83490459 0x140c69384c101da 0x186449a875308a6) (w 0x194400189cb1572 0x229c05585d50c9e 0x176c0ee837d1406 0x1cc0f981850482))))) (q (q (q (q (w 0x46c2fd849b0472 0x744122835b031a 0xdb41c283810672 0xe3c17d88c70f5a) (w 0xdc58540ed86ea 0x9e201bc1130222 0x199c0ee811b97aa 0x134469386e50cae)) (q (w 0x82c1b982530b82 0xbec2fd81f305ee 0xb2c0a481738422 0xdf40af861b006e) (w 0x1a4c020834f0712 0x17545ca80030942 0x62c1ad80ed0bb6 0xce40e88181048a))) (q (q (w 0x6c002837505f6 0x5ca01bc38f0016 0x5242ea8003058e 0xbec1be81450672) (w 0x9141ba835b071e 0x25f412f8d1c8083 0x175407c811101fa 0x2c00d80050596)) (q (w 0x181419c81810bb6 0xdd41c782fb006e 0x52410680408037 0xe54349403786ea) (w 0xdd417d83390712 0x90401b4041871e 0xe3c17d80410036 0x6e0e883750672)))) (q (q (q (w 0xde03b890d1a4d 0x2c41186051065 0x3b658880368083 0x104088c0c305d9) (w 0x142bb84248293 0x134425f83230292 0x2ec07680031226 0x19444b9861904f2)) (q (w 0xdf40208077028a 0xdcc154825312de 0x84400585fb13ae 0x57e105820d03e6) (w 0x123c54380e90215 0xa4c030808f00da 0x2f405f80dd01b6 0x21d446c87f10f76))) (q (q (w 0x294430482ed10aa 0x18d44b9862b04e6 0x75c32786510caa 0xbec4ed81f30bf6) (w 0x2b52030c23f0016 0x173c11e800f0152 0x128467684cf067e 0x27cc4f6808f8b92)) (q (w 0x744030813b028a 0x57c17d89db0422 0x186005801b048a 0x14005811113b5) (w 0xbec226800b00c2 0x82c00d824502be 0x2944654061841a 0x2c03685c9047a)))))) (q (q (q (q (q (w 0x3bc0758a3e81b7 0x25e405a82bb05a6 0x50c06d81db0c9e 0x21d410885fb027a) (w 0xbec42687f111b2 0x3762fd8afa81b7 0x8fc12280db0f75 0x2c17d89db01ba)) (q (w 0xaea06dc01b0422 0x25e407180b5020a 0x9d4332865f0c62 0x29443d682ed1a0a) (w 0x173c06d8609107e 0x276c0f982110bf6 0x57c17d844d0016 0x834105801b048a))) (q (q (w 0x2c04740db80c2 0x5144f980db13da 0x276c03080dd0276 0x2c122815f05f6) (w 0x7cc108801b03a2 0x8da047c51100c3 0x2c2e485cf18f6 0x186047806103a2)) (q (w 0x93c00585cf046d 0x23e03082f90b92 0x24bc2688953097d 0x17ec0a282730cc6) (w 0x154a06dc28d0422 0x198c55680db143a 0x17ec1be814504e6 0x1cc24d85110082)))) (q (q (q (w 0xbe4146824506da 0x23c00d821100c2 0x34b41a740db80da 0x14440e8800b01b6) (w 0x28e206dc08f13ae 0x71c1be40dd8bf6 0xdcc06d80dd028a 0x14444eb80410556)) (q (w 0x6c17c828d049e 0x18604780610422 0x23e41f86091099 0x36e41f8605109d) (w 0x37617185c9046d 0x38e128800b0a22 0x372068c11b01a1 0x34206ec2510016))) (q (q (w 0x70c1b940d18bf6 0x342082c9d71aee 0x36c05482b5138a 0xb34108800b09fa) (w 0xdf40a282bf0082 0x38c06e8041020a 0x6c0308251048a 0x275c1068cb880c3)) (q (w 0x3766dd83da81a3 0x38e2b58c5d0b85 0x1cc24d80850125 0xdca085c9d700da) (w 0x38c2bd859713fe 0x13c425a86d100c2 0x24a071c9d70aae 0x16542db83731076))))) (q (q (q (q (w 0x57e20089d70b2e 0x236a0b9c09313ad 0x5cc1b980dd0106 0x10641fa830907be) (w 0x38c0af85c30af6 0x275c03085d30aae 0x3441c484b50da2 0x349a041c2f305ea)) (q (w 0xad4338892f1416 0xbd40418003043a 0x10416682450036 0x20e068838901b6) (w 0xdf427382550209 0x1282041c9d70106 0x2c273834f1226 0x176c1d080aa81bb))) (q (q (w 0x17042be871301b6 0x194430c84c10646 0x12542848357028a 0x2ae412289130006) (w 0x3741be80770c9e 0xaa417c81f303a2 0x6c020808313ae 0xfd405080b68157)) (q (w 0x165c6ce832d0af6 0x2ac26880370006 0x7cc06e86d106fa 0x6c0e882a905f2) (w 0x1044eb824500c2 0x32cc45340a18106 0x25e41b888c70f5a 0x9dc332865f0d5e)))) (q (q (q (w 0x5cc1eb80050186 0x174c18483c301b6 0x2c2fd857b0baa 0x82c020824500c2) (w 0x2f408e836280c3 0x9cc055c07100de 0x195c33381df04ee 0xdc69381f90dca)) (q (w 0x16e417680610006 0xbe41b68381051a 0xdcc0a281ad0416 0x139c27986d106fa) (w 0x91400d85fb09a2 0x20c020838513ae 0x285c28240b78142 0x7e405540dd848a))) (q (q (w 0x1dc0ef827704e6 0x37437c86570cce 0xdb41c0828d05da 0x82c0a2849505f2) (w 0xd3c1b9837d035a 0x17ec2ad84a10d26 0x91400d81d10016 0x20c4eb8041070a)) (q (w 0x1082055c0b70142 0x2ec06180050ad6 0x77a06ec0410016 0x9dc33189850216) (w 0x1842ca85bb01ba 0xbe41b6828d05da 0x34436883730416 0x6c2fd84b5028a))))))))) (q (q (q (q (q (q (q (q (w 0x284041804113ae 0x155a030c0ab0006 0x1841be834f0392 0x2844eb81d10016) (w 0x18143d64061816e 0x17cc17c40838f7a 0x1842ab855502fe 0x182443b40a1841a)) (q (w 0xd440ea40ab90ba 0x173401080b789ee 0x18417d80a1087e 0x3cc68289ce81a3) (w 0x22d446287bb08da 0xc8c005800505f6 0x1724001810706de 0x1284005827b0b9a))) (q (q (w 0x173c04780d10b92 0x10fc03082fb03a2 0xa5c13540d18142 0x276c1768d050186) (w 0x113206ec00b000a 0x372071c2e705ca 0xc25080b704f6 0x17342e48021114e)) (q (w 0x34430485cf011e 0x10fc0e8800b0142 0x11c2050c06105f6 0x1cc04c40b78b9a) (w 0x77c536850481a3 0xb0c2fd8145092a 0x276c122801b13e6 0x41603082fb0016)))) (q (q (q (w 0x1bdc09d869f1049 0x17ec1ae850703d2 0x6c2ad84a1016e 0x18417d82450142) (w 0x2de03082c3020a 0x23c5f182a101b9 0x23142e784cf06de 0xd741ce83b10646)) (q (w 0x91400585cd08e2 0x172425080030132 0x1344010409985f6 0x74404c89f3006e) (w 0x1a7c00589db048a 0x17ec0f981db0caa 0x3442e480030036 0x155403082fb0142))) (q (q (w 0xbec06880b70a2e 0x20fa030c0a100c2 0x1eb204cc8490c16 0x2b0a050c7b70c16) (w 0x3b205bcc170c16 0x171c389828d0afa 0x142428282ff0a8a 0xdc32784a71572)) (q (w 0xde2d48077092a 0x34645e860b11c5 0xcca076c6770995 0x284082c0f30b9a) (w 0x42e03085cf0132 0x1408ec27b17a1 0x170c2138bff02bf 0xc2e6833305ee))))) (q (q (q (q (w 0x172425080ed09de 0x5ce030800b03a2 0x1734199824d02bd 0x15f400584a10006) (w 0x4ec267832302e6 0x2614357871503ae 0xaec33886730cde 0x34407684ef0216)) (q (w 0x17ec04c821d006e 0xc0f9801b0016 0x173c03085c90942 0x47406840ed83a2) (w 0x19bc4b98387028a 0x87405081050576 0x2c2e480030942 0xaac146801b03a2))) (q (q (w 0x41415d410b80c2 0x87432c865f12f2 0x47605082c30186 0x173c04c810b000a) (w 0x3b417c828d05da 0x914030801b0016 0x3b6030800b061e 0x42e030800b061d)) (q (w 0x47a0afc5f10b81 0xa3c00f80bd00de 0x9e40ef856303ea 0x4ec2be81d7070e) (w 0x17ec27784cb0b82 0xaac0b3821d0036 0x7d414786a0803f 0xdc2e385090a0a)))) (q (q (q (w 0x1dbc00f80d1092a 0x6c3f488d110da 0x59c12285a900c2 0xdc00f80d082cf) (w 0x59c30588ff0eca 0x914030801b03a2 0x2ab44b9871505da 0xad4338866f130a)) (q (w 0x128404c80b7043a 0x18400d85c90006 0xb9417382cd0bbe 0x276408580ed05c6) (w 0x6e030851100c2 0xc8200fc24f05f1 0xbec6ce868d17ee 0xdc7108372806f))) (q (q (w 0x3b615480b680c3 0x1f8c38f8aff0999 0x10409d814506fa 0x176406d410b85f6) (w 0x25cc0b3c279043a 0xbec020801b0bf6 0x229a0b9c5970006 0x306c0bfc8b70c0a)) (q (w 0xd5c1918331000a 0xe941d383211406 0x1cc21f80851522 0x5cc32881dd00da) (w 0x12cc17d800b0bf6 0xc2cf801b0a5e 0x181443d40858b2e 0x1a0c030417390ba)))))) (q (q (q (q (q (w 0xbec0b9801b1832 0xee414e40618966 0x20dc4534185916e 0x175c04181850c0a) (w 0xc17c80db059a 0xdcc2ca820b16aa 0x16e427980370642 0x5cc020801b09e2)) (q (w 0x14259857d05f6 0x2f320c2c00b00c2 0xaa41b9418d8416 0x6342e281c38556) (w 0x61617d801b030a 0xdb41b9810b0109 0x7cc10680c310d6 0x11240c6855705da))) (q (q (w 0x6142dd83fb0b6e 0x6c0058061000a 0x18625982fb0082 0x18418d83150891) (w 0x126c4978b28810b 0x87413c84970cc6 0x12cc0b985fb01b6 0x6c030852f0636)) (q (w 0x1040a2800b000a 0x171426885d905f6 0x52438f837d0036 0xbec0e1800b000a) (w 0x2162cb8003010a 0x42e00d8c1500c1 0xc8c10e8695097d 0x175c2ec8bdb01b6)))) (q (q (q (w 0x16dc273837d028a 0x6c2fd810b09a2 0xc030831b0082 0xbec1b980850b2e) (w 0x12fc52a85648217 0x2f6c21083230786 0x87406d41498006 0x5142eb85d90292)) (q (w 0x13442db84e706fa 0x15f417d80410036 0x154400180610636 0x165c042810b0176) (w 0x18429782fb06e6 0xc6c36640858036 0x214279853e8217 0x6c030852f0216))) (q (q (w 0x1702030c2fb02e6 0x21617d80610386 0x2fc4358866702cd 0xdf40a2801b0bf6) (w 0x10403081c312de 0x6a085c42705f6 0x175c0bf41498ba2 0x6c0a480030216)) (q (w 0x3cc243410b85f6 0xca419280831406 0x199435f817f070a 0x5142fd821d04f2) (w 0x310c21f41498082 0x12fc48283230292 0x87413c8663125e 0x17ec2eb85d901b6))))) (q (q (q (q (w 0x1044b7837d028a 0xbec0e1808509a2 0x3064024801b00c2 0x6c005810b000a) (w 0x21425782fb02e6 0x526039836c8217 0x12fc48283c70455 0x272c30c858d08ae)) (q (w 0x7cc0ee864f0ca2 0xe142fd81490aaa 0x5260798041028a 0xda426380670721) (w 0x176406d8149087e 0x2f4041847b1406 0x175c0bf82ed017e 0x6c29785d10006))) (q (q (w 0x70c4b7837d0082 0x21417d84d100c2 0x12033c10b0176 0x42c0338c190222) (w 0xbec0b980410016 0x70c2e18085095e 0x6c710806105f6 0x19e15580ec80c3)) (q (w 0x6c03085cb0a21 0x275c2e5801a80c3 0x30400e401b80c2 0x372030c5fb0036) (w 0x39405788c507b2 0x7b408a81131532 0x2ab41ae85070302 0xe1c3f98663087e)))) (q (q (q (w 0x11c409d8c890642 0x23c159800309d2 0x173c2e480210b9a 0xa34055800b13b6) (w 0x8246958065048a 0x95c6d185330a2e 0x18429a844d1386 0x27642fd801b003a)) (q (w 0x2c5d082b28043 0x173c2fd801b003a 0x7410480650042 0x18429a85fb0036) (w 0x8244e18a1913b2 0x17ec00d801d13b2 0x1861548c5e8043 0x7410089ad17a1))) (q (q (w 0x8417d85fb0036 0x314c5448bd080cb 0x16ec2fb85cd0872 0x358c0318059026e) (w 0x4d42fd801b003a 0x1162041c02105f6 0xf0c23680871192 0x4ec21085af03de)) (q (w 0x25cc32c83870176 0xccc339866f0d7e 0x1408285cd0576 0x8040508245023a) (w 0x741768059051a 0xc3c10e85fb0036 0x20c005802105f6 0x1940c085c90006))))))) (q (q (q (q (q (q (w 0x19601082fb0132 0xff4224827f17a1 0x6c00e82fb065a 0x20e010859d0bf6) (w 0x8f405489a717a1 0xd4c27a8083014a 0x16742e480610b82 0x2c0328067016e)) (q (w 0x17ec00d801d1ac6 0x172c2e7802105f6 0x1962fd8a648043 0x38a041c2f50041) (w 0x7404189d9036a 0xb8c2e585fb0036 0x7fc2e040858042 0x1c542b1857d05c6))) (q (q (w 0x34424a821d0cde 0x2ad412284a118fe 0xb342e585c90006 0x19c2fd801b003a) (w 0xb9c04282fb016e 0x414041802105ca 0x19e04282fb0142 0x2c4ed82fb061d)) (q (w 0xbec04c406780ce 0x23c01082e300ce 0x8601082e300ce 0x275a033ca1914e5) (w 0x82428840838042 0x17ec00d801d010b 0x84288408f8042 0x365459880828133)))) (q (q (q (w 0x74005808f0132 0xdca050c5fb0036 0xbe42e1868304ba 0x82404180210386) (w 0x17ec00d801d0132 0x8465c8388814b 0x17ec00d801d0412 0x6fc05240ab8106)) (q (w 0x18c2aa40a58142 0x2944e18d630552 0x6c00e80990412 0x29605080830bf6) (w 0x6fc0e0839b1385 0x20c2fd801b003a 0x99205bc0a50142 0xbe459880ab0ba2))) (q (q (w 0x7400580b70386 0x20c01085fb0036 0x23e04780210a22 0x30645988c6904c9) (w 0x5cc69580a50016 0x2dc0e182f90156 0x842fd801b003a 0x255421f40bd8106)) (q (w 0x104c03283270276 0xbb459880c306fa 0x19cc35780bd000a 0x2ac06d821d056a) (w 0x70c02082f9059a 0x6c00e800b016e 0x60404180210bf6 0xc05284270142))))) (q (q (q (q (w 0x740428099011e 0x6e01085fb0036 0x140c3e585e30b59 0xd7403a8583155a) (w 0x1cd45da40218036 0x6c1c181190a42 0x120c0398d8c8083 0x20e61285c480cb)) (q (w 0xa042c2290005 0x15ec001408f8b2e 0x2862ad84a08133 0xa052c01b08fd) (w 0x6c2da40ab8b26 0x2f600d85b0816f 0xf8205fc3d70005 0x156c1f240c18ab6))) (q (q (w 0x36e1ef800281a3 0x17b206ec01b0bcd 0x6c2a640e38036 0x3b600d85e881cb) (w 0xa082c55b0bb9 0x156c3c1410b8b2a 0x46600d84768223 0xe0a08ec01b0a6d)) (q (w 0x6c2b941378036 0x59e00d851a8293 0x16020b9c01b0ae9 0x6c2c1417f8036) (w 0x63600d87ca830b 0x1d220dac01b0b0d 0x156c5ca41c38036 0x75e2ad8c0e8393)))) (q (q (q (w 0x30a20b7c55b02dd 0x6c2c741df8ab6 0x7d600d85ac83d3 0x14020fcc55b09c5) (w 0x6c2ff42018036 0x87e00d82dc841b 0xe5a114c01b0c45 0x6c309422b8036)) (q (w 0x8de00d8a00845b 0x1aaa11cc01b0c51 0x6c1da423d8036 0x90600d8488847f) (w 0x18fa122c01b0c59 0x6c317424d8036 0x94e2ad85a484a3 0x32420b6c01b02d9))) (q (q (w 0x156c02742558036 0x97e2ad825e809f 0x25a0d7c55b035d 0x6c0cf40978ab6) (w 0x99600d8428833f 0xa135c01b0a41 0x156c349427b85e2 0xa7600d87b08503)) (q (w 0x210a15dc01b0dd5 0x367400142bf8ab6 0xb4e2ad8d58858f 0xa16ec01b0951) (w 0x6c3ea42e39226 0xbb600d831085cb 0x132202dc01b00b5 0x156c1f342f18036)))))) (q (q (q (q (q (w 0xc262ad893085e7 0x52187c55b1211 0x6200ac01b0ab6 0x6c29240198036) (w 0x5762ad815c8623 0x6420a8c01b02a1 0x6c06541918036 0xc9600d872a8197)) (q (w 0xa196c01b09d9 0x2cc001403b8076 0xcc600d83ba8167 0xc62ad801b0061) (w 0x582119c55b0465 0x3d400141618ab6 0x8e00d80228007 0xd3207ac01b04f9))) (q (q (w 0x156c1aa427d8036 0xa9e00d82a68667 0xa8200dc01b0655 0x25cc0b3432b8102) (w 0x87414a85408673 0x1eb407488c10356 0x208c3948101107e 0x60416e43498016)) (q (w 0x82453b81ab069b 0x2174080883f0692 0x1ca4074800b1046 0x1e3401a84608693) (w 0x231a1a8c0d30012 0xd421aac8a700ea 0x34ac0ba43518102 0x64c38041758412)))) (q (q (q (w 0x34ac00584e70dfe 0x914463435b8412 0x99409b86c7007a 0xd6c2ed8a0318ce) (w 0x5d44e180e714ba 0x20ca0bac5cf0412 0x2a0a1b1c82100ea 0x2e4c04389a700fe)) (q (w 0x1d4478436986a2 0x5d45e8436d915e 0x21c4e8836882eb 0x5fa0bac00b02ea) (w 0xda603a846f0dc2 0x3a41b485cf12f9 0x176436289b90206 0xd4407e80e10fa2))) (q (q (w 0x2e20bac17501f2 0x108405783fd04b6 0xd4650580bc84b7 0x1f1212dc0db04b5) (w 0xce413c43719536 0xb5c10082b886e7 0xdda100c0f308de 0x19640d542b98de2)) (q (w 0x249455e80ff150e 0xdd619c838681ff 0x47219cc33904ed 0xbb440e437d843a) (w 0x1441768d108703 0x145c40b88211056 0x5860ab81608707 0xe160c2849513f9))))) (q (q (q (q (w 0xe2600088871112 0x2ab417686390a09 0x270c1f5438f830a 0x266446f813f01ce) (w 0x26ec61780bb0de6 0x211411180570be6 0x6a40d28105107a 0x1440e0850d0302)) (q (w 0x1d417789d28723 0xc7c219836305f2 0xc7e2e780e702ea 0x2294379899911bd) (w 0xd7403a850711d2 0x1344088833c86bb 0x186426e84bb084e 0x125428286f31332))) (q (q (w 0xd7444988ad064e 0x44618d8517071e 0x2bc4e182570171 0x263402980810246) (w 0x30408880bb022e 0xc6c1898543063e 0xb041628a310a7a 0xe3c1c885cf0592)) (q (w 0x70428681810a2e 0x8246c982ac8173 0x14f4060c0070016 0x4462e681a9034a) (w 0x70428680b90bb6 0x145c0c0850d0712 0x48e15f810e8173 0xafe45f8731084e)))) (q (q (q (w 0x23c41b687870345 0x68e2ed88af0b9e 0x22bc478836d057d 0xc6c18a80b90bb6) (w 0x14340e085cf1462 0x227422581c2857f 0x176c1b688af057e 0x145c0c083890b9e)) (q (w 0xafe28680b911c2 0x72e45781cb11bd 0x28c4231831b01a1 0x70428685cd06be) (w 0x72c068c057001e 0x6a402b81a5027e 0x1440bf86af0382 0x4420e5c50d108e))) (q (q (w 0x44628682bf0382 0x20ac16e80f30f69 0x72c08888af02f6 0x6a40d2884700ae) (w 0xe2405c88e1057e 0x70428681810a2e 0x1bb409340b98a1e 0x75c20d80630a9e)) (q (w 0x259c3a3809703de 0x14c00780a102ae 0x25e28681c1034a 0x14445f83b102a1) (w 0x60428b85cf108e 0x23ba088c50d1112 0x2c050834f0346 0x444082853d033a)))))))) (q (q (q (q (q (w 0x143405c81c10a2e 0x55c29881608223 0x30240ba8340824f 0x14f405084cb0a9e) (w 0x7040d381a90b9e 0x54628680b90222 0x246405e828d1385 0x15fc3c380dd0e76)) (q (w 0x2cc42ab88ef09a2 0x14f4478815103c2 0x6a40d385cf0582 0x70428b88af0222) (w 0xbaa06ec50d0172 0xe1c15a8111851a 0x586333862102a3 0x4ec4778a630e32))) (q (q (w 0x60410482ad1662 0xf0c415821d11e2 0x15c0688463012e 0x694423835f0a7a) (w 0x3742ed85cd0352 0x2e428781c10a1a 0x5ee6b584ca81bb 0x14410e81610291)) (q (w 0x5420b0c84f1066 0x4440764151843a 0x358441880ed817a 0x188448c873502a2) (w 0x5240b381370cce 0x246439a80ec8223 0x21340b381370afe 0xb340ad40ed8222)))) (q (q (q (w 0x270c3d0883f02e2 0x3b402880e7109a 0x153c156813b02c2 0x25c04e817b09a2) (w 0x145c082853d01a2 0x2e4050850f0302 0x25e28681c1034a 0xbb44e182a31375)) (q (w 0xe0a068c839107a 0x6044e1828d06ea 0x7040d280530a1e 0x25c2f985cd0a1a) (w 0x145c09d80d100a2 0x173402b80dd0302 0x69400580970be6 0x132a02bc50d0382))) (q (q (w 0x20f204bc2b30a9e 0x25a068c83905da 0x7040d280a100ae 0x15e5e880b90a1a) (w 0x2ab428382511191 0xc7c0bf81850d9e 0x145c1a780390682 0x37405c80a10302)) (q (w 0xb1416085db000e 0x173c29e8543033a 0x15e0e0850d00ae 0x1abc367825116f5) (w 0x1d440140ed9a0a 0x15a03ac815003a 0x15fc02e40578016 0x176c2e780bd0e86))))) (q (q (q (w 0x44617688b480bb 0x2ab4283805d111e 0xa340b381851232 0x3740c0851705f2) (w 0x153c268809d0bb6 0x2e405081a702f6 0x6a416085cf0a7a 0x1760e0850d00ae)) (q (w 0x22dc45a891901e1 0xa34061823d0d96 0x280c6828355047e 0xd8c00282f902e2) (w 0x49c2a7805d063e 0xc4c2a1809d02f6 0xb041628a310a7a 0x6a40d385cf0bb6))) (q (q (w 0x143405080b900ae 0x34442340578382 0x2e617687a680bb 0x114a06ec46f0f0e) (w 0x1ed2078c58d1636 0x1adc39a82550172 0x130c04c83c301e2 0x82452e80dd055a)) (q (w 0x60428b805d0182 0x169c0d582b70a7a 0xb0c1278a310636 0x6940bb80630352) (w 0x15c10c850d0382 0xbb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,639039),(1,72846304054465343981478002),(2,14362787926),(5,183),(8,1026919682631073931),(9,96768768565387),(10,70730646467700851309264934),(11,13087326224),(12,1135020362305306686),(13,74960116214628956668092466),(14,11677450286),(15,103366241181872),(16,37783175096033157212422223),(17,11327920130544305618217787722030965290764719144994),(20,132502896558222),(21,13892771975),(22,8486322025807343861928),(23,118761685377159),(24,579425459663488706752232800306),(27,75264524628593670117408949),(28,8892371075109162901638),(29,8634044614227690414194),(30,1085470326278561883),(31,136905372328105),(32,309519769833269760531089547290),(33,119853277749264),(35,1085468127255666827),(36,1925234),(37,32040223946947669726396443),(38,247610677356250354299502420008),(39,981902925864427635),(40,516155),(42,14795212040019890470978),(43,130305953718387),(44,139100570378413),(45,1585333595798208599),(46,74962145500641186699780187),(47,113809789468807),(48,139104932790453),(49,130304208887976),(50,8486430115488344629263),(51,1135039609732202665),(52,579425459663930110096941596806),(53,1585335794821431325),(58,138553096257582),(59,11142297321521979711530),(60,2434136767347830231678982132613144),(63,8486434621845811880075),(65,108208048306936699987476518),(66,100617462112370),(71,136905640812658),(73,9187564032778806100141),(75,596758736424482141547269578918),(76,1099002567986659442),(78,9187564043226314039467),(79,1080981565830078553),(80,15705333875),(81,1585335794821455960),(82,193520556802136),(85,139104933027954),(86,118761685672083),(88,623994323983066660770618523690),(89,1040456322922438770),(90,11585037196439035723823),(91,1693419987324829752),(94,1693419988130267192),(95,118211795902578),(96,132506587619467),(100,1414234198319259698),(101,69519949521937974400770072),(103,616566985978876820285555712091),(104,539804123670811196266258055210),(106,113262315634863),(107,118207567044691),(109,118211661160562),(112,932341339932147846),(113,1711436585126035516),(114,1657386792527921200),(115,14429921343),(118,1062228725184058960441728983062),(120,104580717400684026563018811),(122,534855083633846447416824807462),(127,51512027216741546042810206372160274487),(129,102814740168732),(130,1135035763589070963),(131,15503843463),(133,136905641074802),(134,16912965725),(135,8486475169637500305608),(136,614084150370422638919209697322),(140,53332488683582),(141,93697432896561880404115471),(142,279253966913945622),(143,29922832695026112912244742),(144,12618036865563303231567),(145,569518312498405754068088193139),(146,139100435243062),(148,1612398074985766950),(149,873791246241448070),(150,873793445264703622),(151,873797843311214726),(155,3383358),(156,93696215411453014768295958),(159,1753174),(160,13208413748962376736809),(163,103371643899028217363316815),(164,3539006),(165,10847144907794660253702),(166,127005338452103),(169,4612208498113751253054),(170,563003285641347101),(172,8892262988718240293006),(174,7505085835300621971024521898885170),(175,1139547610493198520),(177,1035927981128999046),(178,1035927981531652230),(179,3440702),(182,544992735422562360),(183,623997044287575771271648575603),(185,3407934),(186,14429937839),(187,1053944579802652841),(188,69823804974932690222571654),(189,8892375605650314879147),(191,3506238),(194,3473470),(195,932345739924947091),(198,3948017612972844769342),(200,981897974974709822),(202,1966159),(203,1058448728581857422),(205,4464621029226359275576),(207,463901001343385614),(208,9298280541962477576307),(210,1053944579064430763),(212,1053944578930204810),(213,1794162),(215,569518312461471699435135221875),(217,111829881547431942942285874),(218,940939013525403965817992208413),(219,8633913992795529773222),(220,13892935819),(221,124523344187269095199424524),(222,76473745650164369345388712),(225,34760417753075723381891134),(226,8523413693780991590574),(227,136905372786861),(228,9187460451637516640371),(230,15975362285431414972430),(231,1053939631262097546),(233,34088149114895),(234,74962293200719308108980422),(236,2008094739883495912427413026521098),(239,1135041810500395123),(241,16107651135),(244,4243233078742872473638),(250,522480785270915134),(251,109412029908202684592807978),(252,1135044010798555251),(253,139100435464246),(255,8634125667475641458857),(256,940939013525403961419945697309),(262,481918149437308975),(263,52782665523227),(268,1532018),(271,4243233078743140909098),(273,8634112156672665083962),(274,8634112154473641828406),(275,91277847448039477437923375),(276,279249568330498086),(277,206716307021912),(278,463901001410535438),(279,1052357241145241328294950420550),(280,1612416773058781282),(281,1666451723256750181),(282,837769598330101906),(283,63140865388219903370051416335550316610),(284,32989308600346),(285,916146359717649097129231532048),(286,34760196396652087829258262),(288,34760565381070958293868591),(289,1932092624492707862),(290,1585403422101479516),(292,16108011622),(294,517946946456313882),(296,12987642871351694966881),(297,12618536779965616816195),(298,14020088505352482938909),(301,64986736475271586485788786),(303,8043748803866770071667),(306,1117012560530063422),(307,9150666051479267647654),(309,414381199000584218),(310,9187564016284923715754),(312,75264524642111064458494120),(317,118761685409906),(318,1585386923185938520),(319,127008023109807),(320,136905372278899),(321,118203473354823),(322,126450683027543),(323,102266796621887),(325,12215238719),(330,4612194957624229470234),(332,29319845718422571830403097),(333,131953073061937),(334,4243165518152533000218),(335,1026924631440089256),(336,981902928750166151),(338,1072109273214080734491128037431),(339,72543592777012249463816279),(342,96768768655499),(344,117269494288334069109948482),(346,1414163272303001642),(347,1523775),(348,37782326473739374294351901),(349,747786514375157185341655736334),(350,14698537099),(353,2072690),(355,136903694655602),(360,6937153602761000305435512970862614),(361,1135041810433212531),(362,15772278923),(364,119854351466575),(366,517946396431958042),(369,136904768397426),(370,481939041164967978),(374,3984978655114472964138),(376,396364600662540310),(377,9187460449436949430387),(381,16980582641),(388,7505070978810781986970028349177906),(389,8560329705974331457736),(390,13825876143),(391,981904029939548275),(392,522480784197009458),(398,94908720547948935797760042),(402,481917599077490714),(405,981902928750436487),(406,4464634531777159290905),(407,846849518089030855946956030024),(408,70729760938410322925436954),(409,846816881224093535608322580535),(410,6863008549519725232191),(411,1080981564823380055),(412,279253966913847318),(416,8523413693231168536710),(417,1035941177416278150),(418,103372308143959300899389462),(420,8080642274421734695008),(422,770178762158825498),(423,9187564043226314096814),(424,13873037007704923471928),(426,138553095618623),(428,2028466290842674116885172300431366),(429,9187564044323208503471),(433,1135026965079121974),(434,262473514573395310948597170186),(435,623996742093032377854448730280),(436,4612167953620597448730),(439,8523413684433464967302),(440,968354193495605302),(441,279253416822489110),(443,11585118278274758623261),(444,1053962173263995018),(446,4243030392569445408790),(447,1080980472493310064),(448,510086306295347793999220359210),(450,4243237584543737692202),(451,11437499272096421175334),(453,1135043452049530969),(462,1504245711217672206),(463,856730678146176996341057290266),(465,8855486620552029077654),(476,1135026961186775067),(479,16913121404),(488,12470404365078758055954),(497,65894427117316265315844242),(505,12765583798203610259485),(517,9187577558973267247304),(520,1540279456911474710),(522,1540278906820018198),(523,981838051121242199),(533,122408203798455938494070850),(544,11142315338119512449038),(549,128657222615129),(556,1558295504352788506),(557,117659959222411),(559,1812127759),(570,1080990361251618863),(577,1035927973007777808),(582,12765583798204147130397),(588,194621209362531),(590,1135039063197065312),(621,963872581348958266),(623,8855473083357954695207),(629,132506654736553),(634,1080992019110232232),(635,1117020816129196200),(636,9150666051479267508390),(660,74962256293718159898493070),(670,1135039063399415980),(708,93698170950976262201860146),(712,13724936103172250435636),(716,117654254460956),(720,1035947767908229147),(727,104580053358461655569883162),(729,12483674158),(757,277331515939597768003812868140),(762,4612194984015730008106),(766,138552827412569),(774,14351864145614343323654),(775,563003285909995582),(776,14315123789751604543522),(780,3449191),(781,1035927976296177703),(784,3547451),(786,1135039612953886923),(797,14499591230488700059682),(805,3187015),(811,3547439),(812,11437499272096421175318),(813,837768498281513018),(814,13893157015),(819,3547447),(820,1026919682631098536),(829,8633913996085943459883),(833,136905372663977),(834,1035908187906162790),(837,1080944184179867760),(838,136903694917813),(846,3481935),(847,3514703),(850,80273610948636),(855,3514711),(858,113259496685702),(863,3514715),(866,1053922586415644778),(871,3514721),(872,15705358563),(876,1035930177266040893),(890,128649974784079),(895,9187505471139035340972),(896,8597218666330316988586),(897,9187564043226314096808),(901,3481969),(906,3449203),(910,13761568335255637671942),(911,1121528813870317752),(919,916146359274931756155043266610),(920,563003285842886718),(928,3383667),(930,571996610354788214841436921990),(933,8523238031402606968974),(937,12765628834750780792858),(956,80273610948632),(963,1135035756072116315),(992,596758131740044746872449204366),(994,819735405792378934),(996,837749804301860922),(999,1139539362478129323),(1000,927821796849270862),(1001,1053956125815570603),(1004,12617964804669589348377),(1006,16106913871),(1013,119859250438202),(1018,1135006073687965820),(1053,14497112150),(1066,136343267500048),(1073,117570471080877648846643206),(1081,1085496714625147046),(1100,199027308986435),(1124,981897975645864011),(1150,1932092074401251350),(1152,103367400792108542938767439),(1162,136354877718617),(1163,136355548889177),(1165,118761685901447),(1167,136901815607472),(1170,120410952851598),(1172,1049465169229701254),(1173,131956831207521),(1175,3481959),(1178,1053968764360220768),(1180,53332287348752),(1183,131955757547609),(1187,75264044828578176767950990),(1189,12550144090),(1190,1080983764853334109),(1206,819733752497750062),(1208,9298244509316563935374),(1209,3449143),(1212,3416379),(1214,1134987379708313724),(1215,80273610948704),(1216,981863339888590894),(1218,3481903),(1219,657604169670852686),(1221,78621524475950),(1224,56826413423925238221193367),(1228,3449175),(1233,3416445),(1235,113811198787734),(1236,6863017558368784269427),(1238,113811266068650),(1244,102814740168794),(1246,102816082477195),(1249,132503769120943),(1253,3416411),(1265,136905573990589),(1266,1040432130981970062),(1281,16913219677),(1285,16174678121),(1288,136351858475181),(1290,16174678125),(1292,132503567728809),(1296,1695939),(1297,8486484158686758821927),(1300,41376927422658410936198717563786805270),(1304,1135037413930401964),(1309,75264524642109965081100456),(1312,2170465435547780508135207559380998),(1314,3416435),(1317,16107815009),(1318,91277847263391892178780174),(1320,136345884762167),(1321,138553095626845),(1326,16175136943),(1332,8412526042313250930856),(1335,8523413693231168536719),(1341,113262180704314),(1343,16107815008),(1344,56826413423925238221193362),(1346,851283145722814630),(1347,10335928343),(1348,13893189807),(1349,136904768684201),(1350,13208332681418425950255),(1354,842269348727054478),(1356,873797845257437327),(1362,13651108582383788974135),(1363,98967590600720),(1366,3481963),(1367,103915594293390),(1368,96218677321870),(1372,3416427),(1373,981864992377716829),(1377,98967590600800),(1380,131957099675745),(1381,981897974974726161),(1385,16175136817),(1388,7584096284),(1389,16106922012),(1393,11437733460926311882774),(1394,14020088508102268911676),(1400,118761685573767),(1408,100616455241779),(1413,85221144526906),(1418,9335174029561080512725),(1420,136905372786863),(1422,131953878376506),(1429,4612122917624525439038),(1431,13356005721448725102666),(1432,136905372786864),(1437,1040449725517127830),(1447,113809789468811),(1455,70729023428980979902242951),(1461,13208413754460270772294),(1463,1121523315976634537),(1467,1121530463808970968),(1470,118210855911559),(1475,1040450275608510671),(1476,136905372827879),(1481,13893132463),(1483,11811659833),(1505,284758853980834210783664201807),(1511,136903694131257),(1512,1966286),(1515,1666456664415027250),(1523,1080983771161567322),(1527,12617973809),(1528,12618090910408166268950),(1533,132498466873393),(1535,12618090910408166268998),(1542,8560329705972183711912),(1547,1080962878159519856),(1548,9187505488733838868674),(1554,1612416766616059942),(1564,111829881506892948957519927),(1565,1914087023150121030),(1573,136345952133148),(1576,13893156879),(1577,1026942225639629000),(1578,1117012560865607769),(1581,2089335797133173826439968242941962),(1590,8412566580757278351528),(1597,131953543487662),(1599,1121523315976298665),(1600,927841585306451985),(1602,16107618358),(1604,128106460790951),(1607,1116992769656299574),(1611,13651153631026661310546),(1612,9298212975316300472413),(1613,69521167673659856820289670),(1615,8486322025257252274310),(1616,8633913992245169733770),(1620,13893157039),(1621,6789226075725338370219),(1625,94905289007702009469853725),(1627,96218677100583),(1628,136905372336297),(1636,15975159617400802197518),(1639,131957033476281),(1640,13355929156955920621615),(1644,1117024664419115104),(1645,873796744135131270),(1652,8633913992245169840270),(1654,1040455773166624934),(1655,75264635363109004216041640),(1657,69823804979453883109982342),(1659,981846847213936687),(1661,13356375050707324993643),(1664,16711983318),(1666,16644751449),(1668,963883576465236046),(1676,13208386729564038815782),(1677,96768767614991),(1678,138552290541665),(1679,13825220636),(1683,108203104088588605979025455),(1685,16175112368),(1705,1026919682631073959),(1707,102816686661805),(1713,136901815558313),(1716,11437733490063571353655),(1723,16175128745),(1724,1058472918575866025),(1727,1121530463204958380),(1732,1053910490579599466),(1733,927840490828922958),(1745,132503299317935),(1750,96768768688143),(1753,4888640139938535766528438799007911),(1754,960671695881713977011655163933),(1761,981883686357368922),(1762,16980517037),(1765,1116994968679555130),(1767,1135043453861503065),(1769,1135043453593067613),(1774,1135024762163830873),(1783,1135026960448888925),(1795,1040450275608486038),(1802,138546787524705),(1803,15368855649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17447882ed1121 0xb0c15b81810a2e 0x17602b82190a1a 0x4dc39a8a0301c5) (w 0x22dc41e87ab05ae 0xb0c15b851700ba 0x17602b82190356 0x18c1b380851955)) (q (w 0x6a425880470006 0xb0c29e8219034a 0x4fa001c1c10a1a 0x109c05d80478846) (w 0x1b5c05b82770856 0x1264268813b1912 0x30425a817b012e 0x199c55685050926))) (q (q (w 0x4dc0a481850e46 0x215c45488af1042 0x6940d481810a2e 0x704518837b0a7a) (w 0x6ac16182b70a1a 0x15c02e80030432 0x25e1c0882a810b 0x84405d83e30131)) (q (w 0x109c04b827304ee 0x2f405b86670afa 0x8640d582b70292 0x4ec64484c3001e) (w 0x145c268854f055a 0x6a429e81a50302 0xb0c518831b0432 0x174001850d0382)))) (q (q (q (w 0x2974391808500ae 0xb0c29e8219034a 0x4dc02b81c10a1a 0x30402b8219056e) (w 0x143429e81a50352 0x15c10c82c30382 0x344176831c80bb 0x211c3c380f0810b)) (q (w 0x97404c83c3010a 0x24a403184c31b46 0x145c156855703fe 0x1c29e81a50302) (w 0xb340e0850d0352 0x5fc35f81490c42 0x8640d582c3056e 0x6944e1820900ae))) (q (q (w 0xb0c28681c10a7a 0x17414680030432 0xa5c3c4408580ae 0xc0428821012f) (w 0x15c0d5805d051a 0x223c08888ee8007 0x14340c085170006 0x15c10c81ab056e)) (q (w 0x2742738d7e8007 0x69401f8063011e 0xb0c0e0853d0006 0x30428680570432) (w 0x14f410c81a50352 0x143402b81c10586 0x28c41c687d28007 0x1f3c00181c10a1a))))) (q (q (q (q (w 0xe00181c10a1a 0x85c05a824b0621 0x6da01fc1490c42 0xbe202bc5cb0b9e) (w 0xb3427c84cb02fa 0x22bc05080b51446 0x1442e581490c42 0x20f41618821043a)) (q (w 0x17609d85cd0b9e 0x208410e80970239 0x20f402882c3116a 0x2c042c5cd0b9e) (w 0x2c04042408f8176 0x4fc20184070ace 0x2dac21383230846 0x99c45684950336))) (q (q (w 0x24bc45888af0142 0x22d40b98a45030a 0x20f402885cb0586 0xa3404785cd0b9e) (w 0x2e62698d18813b 0xe1c05ec00b1041 0x199c146809d0276 0x20f402882c30292)) (q (w 0xe1a04ec5cd0b9e 0x2c4108097812e 0x22d40a486670276 0x173c41e80510586) (w 0x199c04b40c18b9a 0x208402888b50292 0x27404780c10512 0x17342e7883d0586)))) (q (q (q (w 0x10141918046812f 0x66c5b58567084e 0x16ca023c2c3092a 0x132c0be81ff00ba) (w 0x9a402388ad09f2 0x2084042821d012e 0x23c04e80c10512 0x6140b9892f148a)) (q (w 0x22bc16180a1116a 0x20f402885cb1162 0x1102023c5cd0b9e 0x195c192845f19ee) (w 0x1eaa02ec0510292 0x191c15a863b059e 0x7ac0a581ad0302 0x1f5c0f9816900ae))) (q (q (w 0x524310821d1152 0x7409d84b50586 0x17342e7883d00a2 0x45c16c898080af) (w 0x173445880bb01d2 0x25438e8590810b 0x158c2b383ed0496 0xb7412684ff031e)) (q (w 0x17402b80e5010a 0x4ec01284cb09a2 0x2842ef838704ea 0x22c445787d710ae) (w 0x199c10e80470b52 0x29140c2870b0292 0x1442e582c302e6 0x962e685cf107a)))))) (q (q (q (q (q (w 0x184213827d114d 0x31fc2e680591b86 0x15e2e582c30142 0x20f4028817f0d9e) (w 0x1762e6828d0b9e 0x16cc526845f0649 0x172c457826900ba 0xb0c0a48657043a)) (q (w 0x17342e7883d00a2 0x183407587aa80bb 0x114072851d0c22 0x22a43eb885703a6) (w 0x11602881850e16 0x91c0228bef0881 0x50c19280b5059a 0x5ac14686210cae))) (q (q (w 0x1440a4866704f2 0x11402b801c808b 0x9e409d84cb09a2 0x284012828d00ba) (w 0x87402388b1115e 0x5fc36781490cce 0x20f402885cb0586 0x7fa012c5cd0b9e)) (q (w 0x13d400e804582fa 0x170c26883531a4e 0x24bc02388af0b82 0x22b4397857d030a) (w 0x5cc522821d004a 0x173c41e80510b96 0x4fa02bc2c30b9a 0x13441d184bb081a)))) (q (q (q (w 0x109409f405d8176 0x2ec1e18323081a 0x306402a86a2810b 0x1e2202ac13f07a2) (w 0x12ec26a80550186 0x5dc02e85bf010a 0x9d45118095003a 0xfb402b828d070e)) (q (w 0x125439785670afa 0x24bc5228025115a 0x5240c281730cce 0x22ac1618263043a) (w 0x22bc42c88a910ae 0x20f402885cb1162 0x9602385cd0b9e 0x2f2023c1330379))) (q (q (w 0x5fa012c5cd004a 0xc8c5ff86af03c6 0x109c2e580a1099e 0xb0c01285cf027e) (w 0xd4c02284f480ab 0x2402022c5cb0b9e 0x158400087170d5e 0xf2c422822303ea)) (q (w 0xc410e822480af 0x15c4d4805103ea 0x172c2e7857d0b3a 0xc616183cb0b9a) (w 0x5fc35783cb028d 0x314415d4057884e 0x8ea02ec5cb0b9e 0x15c184805d03fa))))) (q (q (q (q (w 0x1734112821d02ba 0x52432b81670e2a 0x5fc3578bff0646 0x109c16180250b96) (w 0xd8462d4057827e 0x334410f851d00bb 0x19ec11082171a32 0x159c415882d1052)) (q (w 0x18641e580571872 0x1abc1298185155a 0x8cc213802502fe 0x4fc2e581670e2a) (w 0x15e2e682c30b9e 0x211c4228d27102d 0x59c30c8057010b 0x16cc09989a9050e))) (q (q (w 0x13441a9804509ea 0x172c02a80310b82 0x173c09f8427004a 0x30c06540318586) (w 0x1abc208828d043a 0x16cc21382c302fe 0x88402e40558b9e 0x33440d9821f0a3a)) (q (w 0x89433d803f1a32 0x154415882d1052 0x2ab430c83cb010a 0x5fc3578253030a) (w 0x1c541198427004a 0xb0c09f85cb02ce 0xfe2e785b30b9a 0x19ec66884b70045)))) (q (q (q (w 0x20ac3e18829044a 0x2ab42e585df00aa 0x173c2d982c3030a 0x2904011838480ab) (w 0x51426b80c5042a 0x212442288170366 0xfc02a88470f8e 0x8cc12985df0b66)) (q (w 0x9c2e681670e2a 0x5fc357841117fe 0xb0c01283cb0b96 0x8e2e7813f084e) (w 0x21140e18ca91071 0x1e3a013cbff0646 0x30e406183870972 0x59c38a8973051a))) (q (q (w 0x5fc357841117fe 0x4fc21382c30796 0x7444b683a6807f 0xc8c41481c3103a) (w 0xb0c0bf86af17fe 0x1abc0118027007e 0x4fc213802502fe 0x132c00582c30b9e)) (q (w 0xb0c0508031199e 0x151c61d40238b96 0x2f0c09083270d5a 0x211c42488450446) (w 0x132c01180510002 0x4fc1e58031199e 0x172c16180a10b9e 0x9f2011c427004a))))))) (q (q (q (q (q (q (w 0x5fc36784270b9a 0x119408c402781ce 0x305c17385390bee 0x9c1bf82ab0552) (w 0x16ec2228447084e 0x326a013c02301ce 0x17dc1e1832b18a6 0x14e42b385890176)) (q (w 0x2b0c10e865905ce 0x2c15582a91046 0x22ec41f89350642 0x1734161802710ba) (w 0x16ec1468445088e 0x172c0b3871512e6 0x9242e7802301ce 0x20fc3f58118804f))) (q (q (w 0x173c02389a88063 0x1674677403f8586 0x11b456d40478266 0x16ca02ac0250232) (w 0x17040798045064a 0x24d42b1857d0f5a 0x173c10e8055117e 0x1c542138c85004a)) (q (w 0xc416185cb02ce 0x9621385cd0b9e 0x1640af8d630669 0x11c0128287008a) (w 0x111c2e78027007e 0x15453f40258046 0x9467685cf03c6 0xb0c05084270046)))) (q (q (q (w 0x87419240238b96 0x9e079829c804b 0x205c09285db06c5 0x11b40fd403f80a2) (w 0x109c0aa81191066 0xfe3cf8823007e 0x1165988209069d 0x2fc4023c99902cd)) (q (w 0x15e497818480ab 0x8da02ec20f114d 0x1cd405283af086e 0xfc40fa408f8d8e) (w 0xf2c1974095878a 0x2762eb882a812f 0xc2a058c3550161 0x208a05ac319095e))) (q (q (w 0x59c0c889990666 0xec43a640bd800a 0x1dfc23680268183 0x9e3bb878b0f12) (w 0x2d2065c71502cd 0x342444040b5895a 0x37649c876481a3 0x1c7c5bb825904e1)) (q (w 0x14a2071c2070406 0x11c1a240e582f2 0x5fa023cca90646 0x176c02340e791fa) (w 0x26f2023c3930002 0x340437f40f188b6 0x11e00282f9008e 0x112c49f81530bf9))))) (q (q (q (q (w 0x19a4130857d05e2 0x78417b84f91a02 0xc8c02382050412 0xe4c00082c1074e) (w 0x26c66d80bb000a 0x2e4c08b85d90142 0x3842ed8a0301f2 0x21c00580f1020e)) (q (w 0x7b417a82ca808f 0x3e408b8cdb008e 0x2c078810701c2 0x305a023cb93010e) (w 0x26e6c58aa70766 0x3c62e780470619 0x11c2ed8a4b0161 0x2c60f68181032e))) (q (q (w 0xd5405b823d1169 0x280c05e828d0e5a 0x13442ed89c301da 0x34146958557053e) (w 0x1d2c05d80b11662 0x11c07881ef029e 0x2c600580050b9e 0x29a46d187450595)) (q (w 0x44c2ec80a109d6 0x8246958081008e 0x2dc6bb8c6c816f 0x39205bc2091a56) (w 0x7e46bc814f0142 0x2dc023809b0102 0x26e2e780b105be 0xb2a05bc5d90141)))) (q (q (q (w 0x7946a98113003e 0x2d41a0814f03ce 0x2c404d8081016e 0x1d200fc5cf008e) (w 0x173c00f80478bb6 0x2b944d1817280eb 0xb6c02683848103 0x2ae40408519165e)) (q (w 0x234a026c49502e6 0x12c425785511c2e 0x107432e409b9176 0x29c01580d88163) (w 0x137a053c0b10016 0x2c6241861b0782 0x1a14362814503d1 0x1b4404c40b58f8a))) (q (q (w 0x19466440998092 0x42032c2290292 0x26c53440118136 0x2f604d8c6c816f) (w 0x1f0206cc09b0cd1 0x26c37f40e58136 0x3c604d894681db 0xa7a088c09b04e1)) (q (w 0x26c01b41218136 0x26e04d80e2806f 0x6aa071c2a50355 0xb5c453820d043a) (w 0x49600588230402 0x874676801b0009 0x231c17d82c30142 0x1cc44087ad024a)))))) (q (q (q (q (q (w 0x188409d861b03b6 0x8a435f87350cae 0x62c0bf81370292 0x7cc104801d0eca) (w 0x2c4118051117e 0xb3c6da401b907e 0x3bc075820d0c1a 0x4f40a18025043a)) (q (w 0x49446382c301d7 0x208c45c885b0fb6 0x3be028801d0016 0x229c65982c3118d) (w 0x49e0618138824b 0x49645f81ab0249 0x8741c38b970419 0x7445f80ef024a))) (q (q (w 0x59c4b9817f0d7e 0x52431081370e6a 0x1eb4005882300a2 0x38c10088a681df) (w 0x52435f87350c42 0x208c028817f026e 0x231c071c2d70016 0xa3407788bf1b8a)) (q (w 0x14c5438ae2824b 0x4e60d48013055a 0x49c05780db0009 0x2a6408a8113070e) (w 0x4e40f581ed0276 0x95c462816712e6 0x49405b80ed1b46 0x217414681770f16)))) (q (q (q (w 0x1eb4005882300a2 0x2be00d883f01de 0x30c108825b0009 0x144152827704e6) (w 0x9b452840b7859a 0x59c0a48973016e 0x1ec08a811312fe 0x7ac0f6813b16be)) (q (w 0xbe4005882300a2 0x6c07780af0f16 0x2cc40b140b7907e 0xce2076c00b1972) (w 0x2a1c09d80ed14a2 0x1c00982ad00a6 0x208c02880b70352 0x6c41f80ef0016))) (q (q (w 0x2c6452880e28027 0xb9c0df802d118e 0x2bc17c80130262 0x22fc00d80ef0f5a) (w 0x4e0058823107e 0x229c492834901fd 0x21740ba883f0402 0x6e043800b1046)) (q (w 0x9dc09d8cfb03e1 0x2ae400d80050186 0x1afc4b986210e6a 0x59c0a4813702e6) (w 0x208c463849d02fe 0x21c3c587ad0016 0x6e45f83930002 0x30c41f837d0585))))) (q (q (q (q (w 0x2c41180050b9e 0x14e1c980010f16 0x2a1c4b98d6919d1 0x20fc10e811d02ce) (w 0x208c02982c302ea 0xe4c00080870016 0x6c104815880a7 0x6e005808700a6)) (q (w 0xf44a5405397a2 0x14e46380530026 0x173c057c01317a1 0x1f7200dc01b00a6) (w 0x2ac2029c5cf0026 0x170205bcd630192 0x167401183a71912 0x262c05b8ac300c2))) (q (q (w 0xb0c10e80531102 0x1440a4862114a2 0x173c02c883f0026 0xa34005882303a2) (w 0x32dc13c40238036 0x3a415a8a870302 0x52412689730c42 0x20fc16b821d02ce)) (q (w 0x8c463800b1046 0x7444c580010f5a 0x2304086804c80a7 0x3c400f8209117a) (w 0x14c15781751aae 0x231c14688bf1172 0xa4c52887ad0046 0x2c411878b051e)))) (q (q (q (w 0x7444c580010036 0xb5c04088c0809b 0x864501883f0026 0x22fc000804d0356) (w 0x1363d68023118e 0x355c56182df01a9 0x1341c9801b051a 0x1360268393015e)) (q (w 0x2a12029c5db06a9 0xc9c02981e90276 0xe12029c8bf1102 0x465c8181093a) (w 0x22f40298393135a 0x1410288bf03f2 0x29446b182e902ea 0x4cc01181310036))) (q (q (w 0x8640058823009a 0x4cc0988d6305d2 0x2c4118a51009a 0xd9a00dc0230036) (w 0xc0c64b40239432 0x20d410c804d8602 0x59c17287150316 0x14e177830305fe)) (q (w 0x270c391828d06a1 0x1fec3a08209017a 0x35dc029857f009a 0x13610c85cf10f2) (w 0x98c10c80a10e05 0x13443a84fb1aee 0x16cc0c582e4809b 0x20d4028830305fe)))))))) (q (q (q (q (q (q (q (w 0x2ae450a889880a7 0x82402884fb02e6 0x136026883500a6 0x166104808702b1) (w 0x1865c380a71c0d 0x1a7c0c08dad0739 0xbfc17e817f05ca 0xec43ad40af8606)) (q (w 0xc041818aa4816f 0x1340248868817b 0x2f606580bc8193 0x20d2064c0510192) (w 0x21a406480cb8bb2 0x2f4024404d809a 0x15c26040c98196 0x346c1ce4057828a))) (q (q (w 0x61430c869d0982 0xc0c17f82fd02ce 0x405b885a8197 0x11cc14c40b78192) (w 0x214c43c87810f46 0xc040ba85cf10b6 0x13443280cb0193 0x14405740cb8412)) (q (w 0x21a410480cb106a 0x186411740af816e 0x417e8167030a 0x219405b88690606) (w 0x2be05782ff009a 0x2bc3fd82ef00ad 0xc0c17e804d10ca 0x2cbc1618878809b)))) (q (q (q (w 0x21e202bc185155a 0x6145568b2f0b9e 0xbbc18182ff015f 0x21a2065c04d10da) (w 0x32e3fd80cb0bb2 0x20d43fd82ef0179 0x2cac42b40d58196 0xbfc16185d710f2)) (q (w 0x3543fd82ef0602 0x216c065805310d2 0x2f602880bc80a7 0x14441a80c900a5) (w 0x1764057886880a3 0x134436830305fe 0x2f441a405380a2 0x15c434405380a6))) (q (q (w 0xc0c17f8053016e 0x136028804d10da 0x136026800b1031 0x25f201dc0490075) (w 0x17a028c0d3019a 0x37bc47b405381a6 0x15e19b87310232 0x2be08c846d17cd)) (q (w 0x1d452e82c10e01 0x5d410481d10016 0xadc4e182190262 0x86205bc2091432) (w 0x5d45088023003e 0xd6c2ab401f8bb2 0x2dc09089c3003e 0x2c10482b70b9e))))) (q (q (q (q (w 0x200fc00b0516 0x11a000c01f032a 0x1aca00fc1750b9e 0x110c1ce845910c6) (w 0x226a011c04d06b2 0xec406e4047850a 0x5fa05bc0010032 0x40a440bd8002)) (q (w 0x32e0008b2a8193 0x47206ac001026d 0x9bc20a40e38002 0x2932076c00103d2) (w 0x8743db80eb0236 0x26144b9800b105a 0x1fa400e818502ce 0x175c47581ab11a2))) (q (q (w 0x134000884901f6 0x328409d837281df 0x3c4d380870176 0x87407780fb0bae) (w 0x3c600081ab1092 0x20b207fc00102e5 0x3ec07780f1030e 0xae2077cbd10bb6)) (q (w 0x408c40f18796 0x436000829c81f7 0xa9a089c94d0149 0x3bc44f893f0016) (w 0x33cc1e18bd68233 0x44c460411b9676 0x137c1c3827901be 0x1e4c004801d0236)))) (q (q (q (w 0x199c09b86c7043a 0x20b40b98a450292 0x327a08dc00101de 0x21c13f80e9069a) (w 0x24416811b134e 0x6240ec411b8016 0x67c13c84c10306 0x1b426f8293051e)) (q (w 0x269c08b801d0b12 0x1e4c04882110152 0x20b4212832311c6 0x61449781490cce) (w 0x46c06d8b3b0076 0x1cc447b40918002 0xcb447a80ab1182 0x1e4c04880990afa))) (q (q (w 0xec416827b084e 0x22c408d80db1676 0x23aa01dc00101de 0xb0c02488f70402) (w 0x52431087350232 0x4dc3db817f0d7e 0x407788b10076 0x230449f81128077)) (q (w 0x33409b86c70123 0xee00080ef0076 0x24408980d70919 0x2463db88b11182) (w 0x4460893f015d 0x1b1c35f80908153 0x334000813702fe 0x3bc01d87b70152)))))) (q (q (q (q (q (w 0x3c00480888077 0x5d406680f9022e 0x23aa048c03b1092 0x176447184df01ea) (w 0x24408984271c0e 0x230413181370d8e 0x5d400e80cd01de 0x246000803b1092)) (q (w 0x246048800b1059 0x22c439885cf11ed 0x230401d884901de 0xee0008091127e) (w 0x9da048c00103b9 0x413940a98002 0x2be00082788157 0x1cc206bc04d1481))) (q (q (w 0x40b340db8002 0x3d6000818481df 0x70a08cc0010319 0x400e411b8002) (w 0x4760008a28803b 0x17aa090c00103d1 0x43074125809a 0x4c60008228824f)) (q (w 0x5b2099c04d046d 0x40aa41378002 0x4ee00082648273 0x1e20a1c00104d5) (w 0x400a4079809a 0x660008018802b 0xcb20a3c0010321 0x419841498002)))) (q (q (q (w 0x10600080408297 0x2d20a7c04d0561 0x403240b58002 0x23e026808e80cb) (w 0x152073c00101cd 0x401840558002 0x20600080808063 0xe12013c001004d)) (q (w 0x404a41518002 0x13602680ea812b 0x592000c00100ad 0xccc44a40398072) (w 0x120c090876a80af 0xb5c11c40eb8eda 0x19ec3cf88171066 0x2f42af824282a7))) (q (q (w 0xa5c061814901c6 0x26e04d8b3081c7 0x2ba0a4c57f0291 0x52442741558cce) (w 0x5540644149909a 0x73406441558c36 0x4da0acc8bf107e 0xc3c21241379416)) (q (w 0x42c04c415b8846 0x285412a4099817e 0x36cc0db40bf88e6 0xf4457410b8412) (w 0xf62e785db11e2 0x5761ee80cd0841 0x1c578802f1941 0x26c0b18028800f))))) (q (q (q (q (w 0xebc475820900ce 0x1b1415e807b1112 0x17342ed800702ba 0x109c225843d11de) (w 0x1ed2003c7910016 0x173447880298272 0x11b43da4007800e 0xbe00388af01f6)) (q (w 0xb1c2a980630059 0x362408280cf1662 0x82417d8cb9007a 0x23bc457800b0a86) (w 0x24a45458162807b 0x2b22031c00b15e2 0xbc213843d007a 0x2ca003c0070f22))) (q (q (w 0x1c00581c50142 0x2bc06f827c805f 0x211c1618387043a 0x1e442ef85cf1b12) (w 0x20ac47081450b52 0x32433380d50d8e 0x2c0178007003a 0xa341918082807b)) (q (w 0x2ec05380a9083e 0x50c02580ca80f7 0x10ec03d84210786 0x326406d8427086e) (w 0x199c30c803d11e2 0x233445780c901de 0x23840a283930f22 0x20ac003801d005e)))) (q (q (q (w 0xcec362403d8016 0xaf4210842307ba 0x199c30c807a8097 0x12e02580c901de) (w 0x51402584270051 0x1c00e802f11c2 0x1e01e800b1056 0x1c017c5cd11e1)) (q (w 0xa46c44007807a 0x112c2d4876d0782 0x1bd44444007800e 0x11b407d4007800e) (w 0x1c477843d115e 0xba014c7910f6a 0x23bc21e80290272 0x1e3c887b5000e))) (q (q (w 0x20a2014c1930039 0xbe40e88210236 0xd1c04b864b029d 0x2f407d86af17fe) (w 0x266402a82d0807b 0xbe01780ef0186 0x2362025c1f3026d 0x52c45340558456)) (q (w 0x25e22381a08107 0x26e44482010f4d 0x26a053c01b0039 0x26e4d189cb12f2) (w 0x11600580a10089 0x102a057c007117d 0x1a342108b1505a6 0x21ca059c07b062e))))))) (q (q (q (q (q (q (w 0x28c2138dcb00c6 0xa5c05440638412 0x33e36c88e88147 0x26e43f809b1121) (w 0x62c113808d033d 0x37e2858b88811b 0x134419186250741 0x88c0428845151a)) (q (w 0x13e02782a0810b 0x23c2138bcf0151 0xeb423580db028a 0x20e442788450efe) (w 0x32433380d51082 0xc66e58030811f 0x52204dc09b1071 0x44a06dc77f1b96))) (q (q (w 0x10c4013410584fa 0xddc09d4027827e 0xddc3b141139b9e 0xddc45841378eea) (w 0x87409b83c111ee 0x3243108adb163a 0x109c03089148277 0x377407887888293)) (q (w 0x3c652985990862 0x52e2eb85cb0275 0x1742e58295118d 0x23043d6821d0bae) (w 0x9520a5c14b107e 0x2a2400e414f88e6 0x3cc1f9802506ae 0x1afc0188c551896)))) (q (q (q (w 0x1254495415f817a 0x184205857d0ac6 0x9c07787150392 0x109c0af8b1d043a) (w 0x2f436785cd020a 0x53a013c14b015e 0x58670a80618a32 0x246c4be80610d49)) (q (w 0x1dd2030c2bd02ba 0x3ec1e08adb08e6 0x35439a8061084e 0x4e4213891a80c3) (w 0xec3db88f70d16 0x4e2030c2bd00c2 0x2b6c0b088f7013e 0x1cd409d8b1d00c2))) (q (q (w 0x52c05780d5004e 0x62c0268130804f 0x1eb400d801d0536 0x9c45c883f0fb6) (w 0x9e5e8814b015e 0x9c161404d8092 0x35439a816080c3 0x6ac458409f95b2)) (q (w 0x27c3db88f70402 0x1afc3108735163a 0x18405e80c901aa 0x9e02680af004e) (w 0x84c10d81bb023d 0x22c038806f027a 0x56409885f5041a 0xb5c41f818b01aa))))) (q (q (q (q (w 0x1eb403088c7093a 0x6c00e829b0eca 0x2bc013883f1182 0x175c089401b809a) (w 0x8746e78c4b08e6 0x280a013c0c90c42 0x2f436780a50bae 0x912013c027009b)) (q (w 0x36a030c0190716 0x9e2e58049004e 0x134421181450251 0x18c2df80cd003a) (w 0x20f416a857d0f92 0x11cc2eb81331236 0x136c422843b086e 0x2104427877f0f42))) (q (q (w 0x2f436784fb0a86 0x3bc30c80d50e6a 0x1442d74063884e 0x1e22028c8b70772) (w 0x32a037c777036a 0x16bc1e180f706ca 0x1a941db80cd0842 0x1c63d7874f0f56)) (q (w 0xedc15a81b10249 0x1c409b82d7029e 0xb54028806f086e 0x175c48d8a530696) (w 0x1afc1c984fb0a86 0x1cd40648621017a 0x3c2028c42701aa 0x874028813f0bae)))) (q (q (q (w 0x172c00d804d00c6 0x23c511404d804e 0xa3400e80a90cb2 0x2ec08a85c301ca) (w 0x48c21183f70d1a 0x199c213883b021e 0x13ec00580c90032 0x13c1a182810802)) (q (w 0x6c01380970bae 0x342027c04d0b96 0x4fc028c019016e 0x1242e5804d009e) (w 0x7e406f8c0c809b 0x172c01384e71632 0x6c005804d0092 0xbec2e68030804f))) (q (q (w 0x2c02c40318036 0x9404685a0809b 0x294021804d003a 0x195c01885cd02be) (w 0x2bc05e80c90d9e 0x10e013801b05f6 0x1dc42a804b0ee5 0x32432b818b011a)) (q (w 0x10e02182c28097 0x214027c04d0039 0x16607786190016 0x2974033897109ed) (w 0x542031c209010e 0x62c1138d2717f6 0x7410680cf00df 0x2bc02c821d009a)))))) (q (q (q (q (q (w 0x186406486570036 0x166013804301de 0x213c3d08dcb0271 0x373c05f8c4a80e3) (w 0x195c113804b03e6 0x1c406a87350192 0x245409c88e88097 0x18c00e804b0f66)) (q (w 0x9c021801b015e 0x24c11a80988097 0x136c32d827b0416 0x109c34182c70016) (w 0x1d3c100876280c7 0x80445640778eea 0x1dc04687b311d2 0x7407d8a2100c6))) (q (q (w 0x12c0d5804d14a6 0x195c310873500b2 0x2f406480d50d7e 0x9c021801b015e) (w 0x3714005810a8087 0x1eca025c0270036 0x94106806f0212 0x195c057804b003a)) (q (w 0x91407786190192 0x29ec10e80bd0d9e 0x10c013801b05f6 0xf0c087404b8586) (w 0x166424a80970ace 0x347202cc4270f66 0x32431082b505ae 0x19c0164063843a)))) (q (q (q (w 0x62c00e82090016 0x18c02c402d8302 0x3bc38a8019043a 0x1dc1d8809a8033) (w 0x1cd4064862101fe 0x6ac02cca7b01aa 0x29ec030802d0032 0x12c05e86bf0d9e)) (q (w 0x9c057801b0086 0xb60a48d048033 0x42401e85cd0f55 0x33cc012820d027e) (w 0x3ec083804d003a 0x2c1c9802d00aa 0x9c05084b5015e 0xc410e80d50e46))) (q (q (w 0x6c00c82c305f6 0xf62e68c548063 0x51a021c0c10f09 0x914236803d0b9a) (w 0x2f436780311a3e 0x1dda018c01b05f6 0x83409f810901c6 0x87400e8cf3004a)) (q (w 0x6ac083804d0142 0x1c407d8a031ba6 0x12d4057800b005a 0x6c01380190062) (w 0xb8c0e38110804b 0x35dc012804509ce 0x9601380190036 0xb605e86cf00c1))))) (q (q (q (q (w 0x1afc02c80450355 0x2bc012802d017a 0x9c00c801b0062 0x962e580128033) (w 0x12412685d700b9 0x20fc01288c705ae 0x6c00c87ad0026 0x660e880888027)) (q (w 0x7200dc1570039 0x2abc00e4025810e 0xb6654801c804f 0x33ca018c1d106dd) (w 0x2a5400e403d83a2 0x12e4d3801c808b 0x28ea026c9e50039 0x74463d405583a2))) (q (q (w 0x1760e8834e80b3 0x712030c1d1039d 0x74401c406383a2 0x19e03f801c8073) (w 0x72037c14d0039 0x2c04e401d81c2 0x10402440718026 0x20cc16b846d01e6)) (q (w 0x20ac03888210b96 0x2c3cf88171046 0xbec41840418026 0x3ec1e0843d105a) (w 0x1734410846d0016 0x1df43ab879f1046 0xdc2024c00b0026 0x10c4002815d1236)))) (q (q (q (w 0x20cc15e8139084e 0x208c3be879f0092 0x20b2038c00b0026 0x13ec0408153009e) (w 0x20cc23982d70082 0x208407988230092 0x4c40b879f00e2 0x208c3ab8c810016)) (q (w 0x1892009c00b0026 0xe9c1d28323184a 0x12631283a48083 0x4a027c3cb0231) (w 0x173c0094071855e 0x22f424e815080ef 0x2062ed801280ff 0x4a03fc07f117d))) (q (q (w 0x1764009408585be 0x2260808012810f 0x4a045c0fd0025 0xb2c009408d81f2) (w 0x24e10c8012811f 0x4a014c0290025 0x664009409985c2 0x2764dc80128137)) (q (w 0x4a038c0711615 0x26440094045808a 0x2a65408012813f 0x4a05bc1030025) (w 0x7c009406780ce 0x4e03a8012803f 0xdec1e583c700f1 0x1d61ab83790196))))))))) (q (q (q (q (q (q (w 0x12540248231074d 0xcc022804a8093 0x19c0168069006a 0x7c0408087004a) (w 0x1b1c03b825080f3 0xf2c07640bf81aa 0x22fc44083270366 0x2fc41188bd114e)) (q (w 0x1e407789990e2a 0x7c0408087000a 0x11b43a940bf8126 0x2741b487d08183) (w 0x23404580e9016e 0x21f406087a8816f 0x2fa060c89d1126 0xcc03440bf8016))) (q (q (w 0x19c0258087005a 0xba019c01f004a 0x10e021802f8862 0x7c00280810066) (w 0x9402240338126 0x23400e802d006a 0x1e2200ec0330116 0xbc03b8a03021a)) (q (w 0xcc0748081000a 0x76049801f003a 0x3141a580950045 0x1a7c35f80c70186) (w 0x2f449a80e70232 0x21c1e5811b117e 0x229c3ed88b91046 0x24c45e8881064e)))) (q (q (q (w 0x16a4040801d00f2 0x2c00f8005017e 0x8e04c80a8803b 0x940258027013d) (w 0xa4037812c804f 0xb6046808b003a 0x1dc0438051014d 0xa40168027000a)) (q (w 0x7400f8013026a 0x28453740278126 0xa40268087004a 0x9c00d801f0026) (w 0x2aa009c093003a 0x247a00dc2150522 0x247a00ec08500b2 0x2b4c116401f810a))) (q (q (w 0x3d44978d2709a2 0x9e19f815a804b 0x17a014c241117d 0x34c12f402b8056) (w 0xbe02e8012805b 0x220441180291179 0xce01c83408053 0x240698b7d02b5)) (q (w 0xc8c0ad40098102 0x1842aa4035816a 0x22401340038006 0x105a013c0d3011a) (w 0x20c05280c1021a 0xe605e86cf0d7e 0x8e00581350045 0x1d9446480730739))))) (q (q (q (q (w 0x1a7c36782511102 0x1dc1918081017a 0x2c5e88031005e 0x21c05780130142) (w 0x1940f9801e805f 0x2c0c0809b01b2 0xfc0938154803f 0xefc0878211084e)) (q (w 0xaa404282f3011e 0x280c00f80230022 0x2040d780bb0d6a 0x2f4403b80970502) (w 0x7e009802f0016 0x8419483cf01ad 0x48400d81f70282 0x22f449a88c5118e))) (q (q (w 0x220441188a70c36 0x7c04082511172 0x199c30c8ab900ee 0x32407780ff0d9e) (w 0x4c005802f017a 0x45a00dc087015e 0x6c00780cd0032 0xcc00940198026)) (q (w 0xa200dc0a10016 0x2045e8801b0086 0x4c0058019000a 0x229a004c009010e) (w 0x2044408a03009e 0x1404380af00a2 0x26005800900ee 0x1fd405b8087000d)))) (q (q (q (w 0x4ac097812d00ee 0x24046808b00e2 0x3ac0a18aca800f 0x56c21083230786) (w 0xe7c0418127084e 0x1afc04380771406 0x4c01380d3017a 0x22404680e90016)) (q (w 0xe2003c0070012 0x1c03b8a03010e 0x1e00480e90112 0x109c49580b302dd) (w 0x199c05e86cf020a 0x72407786190192 0x7416680a88013 0x1fc4608ae50302))) (q (q (w 0x35439a8009118e 0x2bc64280b11406 0x2e43b940098016 0x4140a489170782) (w 0x6466c80148033 0x2f436780b10012 0x2c05780ef0c32 0x28401e80770102)) (q (w 0x14c043800b0026 0xdac01b4009800e 0x4603e8011074a 0xd4342814500f5) (w 0x3bc30c80c90cce 0x6602980a1007a 0x460dc80230021 0x109c00880190f89)))))) (q (q (q (q (q (w 0x2c029801301f6 0x10445e40118502 0xe4c00889870c36 0x20450180ef0c32) (w 0x4c050803d00ee 0x1c02980870016 0x1f405a40118012 0x5240ea80490646)) (q (w 0xf4077861901f6 0x2a1c05140198142 0x261c30d88c50f16 0x2400880191046) (w 0x32433383931406 0xf403b8081015e 0x14c00580130142 0x349a004c007010e))) (q (q (w 0x2c404884750a96 0x32432b803b190a 0x278a008c0ef0c32 0xc1ec808f03be) (w 0xe0078421015a 0x12541918a8d191d 0x109c001814903aa 0x2bc077861901f6)) (q (w 0x9445e40038016 0x1b400880031046 0x240668a03022e 0x2bc01e80770102) (w 0x4c02980870142 0x3ea001c0070016 0x2aec05a81430506 0x22c074809d00e2)))) (q (q (q (w 0x2840318089011a 0xc0448087005a 0xe003800b0026 0x26005845b169d) (w 0x25fc07d84310ef1 0x1403b80811406 0x1c00180090016 0xf04012803a801f)) (q (w 0x10c406e80470efa 0x2c00280af01f6 0x2dbc02a80008023 0x10c42138d050f12) (w 0x1f62000c00501f6 0x208c453878b0796 0x6452980008033 0x28403b80310646))) (q (q (w 0x21c00980bd0d5e 0x2040058003000a 0xe9403a87888003 0x1b46ee8431085a) (w 0x1dc00880fb00b6 0x1c5411980d50d8e 0x46005800501de 0x109c68280c30239)) (q (w 0x15c3c584d10796 0x186c49a8015114e 0x1405e86af1046 0x545298010802b) (w 0x2c00780810002 0x24009808700ee 0x1c01580070006 0x1e24218806a8003))))) (q (q (w 0x1b1c45388b70f56 0x22450180d5021a 0x1dc002800101d2 0x6049800b0006) (w 0xc140004003801a 0x1e1838000800b 0x217442883b1002d 0x1c1d080010006)) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4023,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u96 Z1210 96),Z2170,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z343 79),(R Z4105 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1381,(R u63 Z2388 63),Z3633⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1668 1) 34),Z2710,Z3817⟩,⟨Z1023,(R u34 Z1911 34),Z2968,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1254,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1424,Z2539,Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),Z2762,Z3854⟩,⟨Z1065,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3013,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4057,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,(R u18 Z1290 18),Z2247,Z3493⟩,⟨⟨Z521,(R Z4137 u112 112),Z521,Z521⟩,(R u125 Z1482 125),(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨Z926,Z1794,Z2805,Z3881⟩,⟨(R u82 Z1109 82),(R u40 Z2031 40),(R (R Z3119 u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z261,Z4089,Z261,Z261⟩,Z1337,(R u125 Z2322 125),Z3575⟩,⟨⟨(R Z587 u16 16),Z4153,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u96 Z1528 96),Z2670,Z3789⟩,⟨Z966,Z1872,(R (R Z2933 u59 59) u61 61),(R Z3907 u72 72)⟩,⟨Z1156,Z2111,Z3192,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1217 96),Z2181,(R u63 Z3270 63)⟩,⟨⟨(R Z349 u72 72),Z4109,(R Z349 u72 72),(R Z349 u72 72)⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2399 63),Z3641⟩,⟨Z681,(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61),Z3828⟩,⟨Z1037,(R u34 Z1922 34),Z2977,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1265,Z2224,Z3392⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1433 96),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z2778,Z3861⟩,⟨Z1074,(R (R Z2010 u111 111) u119 119),Z3071,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1303 18),(R (R Z2271 u76 76) u112 112),Z3517⟩,⟨⟨(R Z534 u15 15),Z4141,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u125 Z1493 125),(R (R Z2641 u119 119) u123 123),Z3759⟩,⟨Z937,(R u34 Z1802 34),Z2872,Z3885⟩,⟨(R u82 Z1119 82),Z2074,(R u127 (R u125 Z3151 125) 127),Z3986⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4093,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1349,Z2331,Z3585⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,(R Z1551 u78 78),Z2679,Z3794⟩,⟨(R u18 Z971 18),Z1881,(R u125 Z2943 125),(R Z3911 u72 72)⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),(R Z3199 u61 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,(R Z2193 u59 59),Z3323⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,Z1398,(R Z2458 u16 16),Z3661⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1730 98),(R u125 Z2744 125),Z3833⟩,⟨Z1044,(R Z1955 u104 104),Z2991,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1277,Z2230,Z3437⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1453,(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨(R u82 Z906 82),Z1777,Z2783,Z3866⟩,⟨(R u18 Z1083 18),(R u40 Z2020 40),(R Z3093 u59 59),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4080,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),Z2276,Z3539⟩,⟨⟨(R u79 Z555 79),Z4145,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1507,Z2647,Z3763⟩,⟨Z951,(R u98 Z1828 98),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3898 u72 72)⟩,⟨Z1129,Z2086,(R u127 (R u125 Z3161 125) 127),Z3994⟩⟩,⟨⟨⟨Z306,Z4097,Z306,Z306⟩,Z1358,Z2343,Z3594⟩,⟨⟨Z627,Z4161,Z627,Z627⟩,(R (R Z1574 u15 15) u32 32),Z2690,Z3803⟩,⟨(R u18 Z983 18),Z1892,Z2948,(R Z3915 u72 72)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),(R u125 Z3210 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4036,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1245,Z2200,Z3331⟩,⟨⟨(R u1 Z426 1),Z4117,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1410,Z2512,Z3682⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2755,Z3841⟩,⟨Z1057,(R u40 Z1965 40),Z3001,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z146,Z4053,Z146,Z146⟩,Z1285,Z2239,Z3458⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z4133 u112 112),(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,(R Z1471 u61 61),Z2610,Z3735⟩,⟨(R u82 (R Z916 u66 66) 82),Z1789,Z2799,Z3875⟩,⟨(R u18 Z1095 18),(R u40 Z2027 40),Z3112,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4084,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3553⟩,⟨⟨(R Z562 u76 76),Z4149,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1519,Z2655,Z3774⟩,⟨Z962,Z1854,(R (R Z2911 u104 104) u128 128),(R Z3902 u72 72)⟩,⟨(R Z1152 u55 55),Z2094,(R u127 (R u125 Z3165 125) 127),Z3998⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4101,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1367 u59 59),(R (R Z2377 u78 78) u112 112),Z3606⟩,⟨⟨(R u79 Z656 79),Z4165,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2699,Z3809⟩,⟨(R u82 Z1000 82),Z1903,Z2958,(R Z3921 u76 76)⟩,⟨Z1188,(R u98 Z2154 98),(R u63 Z3235 63),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4024,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1212,Z2172,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z344 79),Z4106,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1388 u95 95),(R u63 Z2390 63),Z3635⟩,⟨(R Z669 u78 78),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨Z1025,(R u40 (R u34 Z1916 34) 40),Z2969,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4041 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1256,(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1425 96),Z2541,Z3703⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2767,Z3858⟩,⟨Z1070,(R (R Z2006 u104 104) u111 111),Z3015,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,(R u18 Z1293 18),Z2249,Z3495⟩,⟨⟨Z522,(R Z4138 u112 112),Z522,Z522⟩,Z1490,Z2624,Z3756⟩,⟨Z934,Z1795,Z2859,Z3882⟩,⟨(R u82 Z1113 82),Z2064,(R (R Z3120 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨Z262,Z4090,Z262,Z262⟩,Z1341,(R Z2324 u111 111),Z3577⟩,⟨⟨(R Z588 u16 16),Z4154,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1530 96),Z2671,Z3791⟩,⟨Z967,Z1874,(R (R Z2934 u59 59) u61 61),(R Z3908 u72 72)⟩,⟨Z1158,Z2112,Z3194,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1223 96),Z2183,(R u63 Z3272 63)⟩,⟨⟨(R u40 Z357 40),Z4110,(R u40 Z357 40),(R u40 Z357 40)⟩,(R (R Z1393 u95 95) u123 123),(R Z2404 u15 15),Z3642⟩,⟨(R Z693 u16 16),(R u98 (R u65 Z1695 65) 98),(R u125 Z2731 125),Z3829⟩,⟨Z1038,(R u98 Z1936 98),Z2978,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1267,Z2226,Z3397⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1438 96),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨(R u82 Z901 82),Z1766,Z2779,Z3862⟩,⟨Z1075,(R u40 Z2013 40),Z3086,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1306 18),(R (R Z2272 u76 76) u112 112),Z3527⟩,⟨⟨(R u79 Z550 79),Z4142,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z3760⟩,⟨Z940,(R u40 (R u34 Z1810 34) 40),(R u40 Z2878 40),Z3886⟩,⟨(R u82 Z1120 82),Z2076,(R u127 (R u125 Z3152 125) 127),Z3991⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4094,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,Z1352,Z2332,Z3589⟩,⟨⟨Z624,Z4158,Z624,Z624⟩,(R u63 Z1566 63),Z2680,Z3799⟩,⟨(R u18 Z972 18),Z1882,(R u125 Z2944 125),(R Z3912 u72 72)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),(R Z3200 u61 61),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1236,(R Z2195 u59 59),Z3325⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1402,Z2488,Z3665⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1731 98),(R u125 Z2746 125),Z3835⟩,⟨Z1051,Z1958,Z2992,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1280,Z2231,Z3439⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,Z1458,(R u98 (R u82 Z2587 82) 98),Z3725⟩,⟨(R u82 Z907 82),Z1778,Z2793,Z3868⟩,⟨(R u18 Z1087 18),(R u40 Z2021 40),(R Z3094 u59 59),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4081,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1323 82),(R Z2297 u61 61),Z3540⟩,⟨⟨(R u79 Z556 79),Z4146,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1508,Z2652,Z3764⟩,⟨Z952,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),(R Z3899 u72 72)⟩,⟨Z1135,Z2088,(R u127 (R u125 Z3162 125) 127),Z3995⟩⟩,⟨⟨⟨Z310,Z4098,Z310,Z310⟩,(R Z1363 u59 59),Z2345,Z3595⟩,⟨⟨Z628,Z4162,Z628,Z628⟩,(R u96 (R u80 Z1644 80) 96),Z2691,Z3805⟩,⟨(R u18 Z985 18),Z1893,(R u125 Z2955 125),(R Z3916 u72 72)⟩,⟨Z1182,(R u34 Z2137 34),(R u125 Z3212 125),Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z1247,Z2205,Z3333⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1414,Z2513,Z3683⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2756,Z3847⟩,⟨Z1058,Z1969,Z3003,(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,Z1286,Z2241,Z3488⟩,⟨⟨Z512,(R Z4134 u112 112),Z512,Z512⟩,(R Z1473 u61 61),(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z917,Z1790,Z2800,Z3876⟩,⟨Z1100,(R u40 Z2028 40),Z3113,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4085 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1331 82),(R u125 Z2310 125),Z3560⟩,⟨⟨Z568,Z4150,Z568,Z568⟩,Z1520,Z2656,Z3784⟩,⟨Z963,Z1860,Z2912,(R Z3904 u72 72)⟩,⟨(R Z1153 u55 55),Z2102,(R u127 (R u125 Z3166 125) 127),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4102,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1369,(R (R Z2378 u78 78) u112 112),Z3613⟩,⟨⟨(R u79 Z657 79),Z4166,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1659,Z2700,Z3810⟩,⟨(R u82 Z1007 82),Z1905,(R Z2962 u123 123),(R Z3922 u76 76)⟩,⟨Z1189,(R u98 Z2157 98),(R u63 Z3236 63),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4025 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z1213 96),Z2174,(R u63 Z3267 63)⟩,⟨⟨Z345,Z4107,Z345,Z345⟩,(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3637⟩,⟨Z677,(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨Z1027,(R u40 (R u34 Z1917 34) 40),Z2971,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3380⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1427 96),(R u34 (R u18 Z2551 18) 34),Z3704⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,Z2768,Z3859⟩,⟨Z1071,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3016,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1297 18),Z2252,Z3496⟩,⟨⟨Z528,(R Z4139 u112 112),Z528,Z528⟩,(R u125 Z1491 125),Z2630,Z3757⟩,⟨Z935,Z1796,Z2870,Z3883⟩,⟨(R u82 Z1114 82),Z2067,(R (R Z3122 u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4091,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1342,Z2329,Z3578⟩,⟨⟨(R Z590 u16 16),Z4155,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u96 Z1539 96),Z2673,Z3792⟩,⟨Z969,Z1875,(R (R Z2935 u59 59) u61 61),(R (R Z3909 u72 72) u112 112)⟩,⟨Z1161,Z2114,Z3195,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1226 96),Z2185,Z3317⟩,⟨⟨(R u40 Z363 40),Z4111,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1394,(R u40 Z2446 40),Z3644⟩,⟨(R Z694 u16 16),(R u34 Z1719 34),(R u125 Z2735 125),Z3830⟩,⟨Z1039,(R u98 Z1937 98),Z2989,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1273,Z2228,Z3427⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1444 u76 76),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨(R u82 Z902 82),Z1768,Z2781,Z3863⟩,⟨Z1076,(R u40 Z2016 40),Z3089,(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1308 18),(R (R Z2274 u76 76) u112 112),Z3536⟩,⟨⟨(R u79 Z551 79),Z4143,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1500,(R (R Z2645 u119 119) u123 123),Z3761⟩,⟨Z948,(R u40 (R u34 Z1811 34) 40),(R Z2881 u55 55),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1121 82),Z2077,(R u127 (R u125 Z3153 125) 127),Z3992⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,Z1353,Z2333,Z3591⟩,⟨⟨Z625,Z4159,Z625,Z625⟩,(R u63 Z1568 63),Z2681,Z3800⟩,⟨(R u18 Z974 18),Z1886,(R u125 Z2945 125),(R Z3913 u72 72)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),(R Z3201 u61 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1239,(R Z2196 u59 59),Z3327⟩,⟨⟨(R u1 Z421 1),(R Z4115 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1403,Z2499,Z3670⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1735 98),(R Z2749 u119 119),Z3837⟩,⟨Z1052,(R u40 Z1959 40),Z2994,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1282,Z2233,Z3452⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R Z1469 u61 61),Z2594,Z3726⟩,⟨(R u82 Z910 82),Z1779,Z2794,Z3873⟩,⟨(R u18 Z1089 18),(R u40 Z2025 40),(R Z3096 u59 59),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4082,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1325 82),(R Z2299 u61 61),Z3542⟩,⟨⟨(R u79 Z557 79),Z4147,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1509,Z2653,Z3765⟩,⟨Z960,(R Z1850 u104 104),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3900 u72 72)⟩,⟨Z1140,Z2091,(R u127 (R u125 Z3163 125) 127),Z3996⟩⟩,⟨⟨⟨Z316,Z4099,Z316,Z316⟩,(R Z1364 u59 59),Z2348,Z3596⟩,⟨⟨Z637,Z4163,Z637,Z637⟩,(R u96 (R u80 Z1646 80) 96),Z2696,Z3806⟩,⟨(R u82 Z997 82),Z1894,(R u125 Z2956 125),(R Z3917 u72 72)⟩,⟨Z1185,(R u98 Z2145 98),Z3221,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1248,Z2211,Z3335⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1420 u32 32),Z2537,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2757,Z3848⟩,⟨Z1063,(R Z1984 u55 55),Z3004,(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,Z1287,Z2242,Z3489⟩,⟨⟨Z515,(R Z4135 u112 112),Z515,Z515⟩,Z1478,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨Z922,Z1791,Z2801,Z3879⟩,⟨(R u82 Z1103 82),(R u40 Z2029 40),Z3117,(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z244,(R Z4086 u112 112),Z244,Z244⟩,(R u82 Z1332 82),Z2320,Z3572⟩,⟨⟨Z573,Z4151,Z573,Z573⟩,(R Z1526 u32 32),Z2664,Z3786⟩,⟨Z964,Z1866,Z2920,(R Z3905 u72 72)⟩,⟨(R Z1154 u55 55),Z2103,(R u125 Z3175 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4103,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1370,(R (R Z2379 u78 78) u112 112),Z3620⟩,⟨⟨(R u79 Z658 79),Z4167,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2706,Z3813⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1906 34) 40),Z2965,(R Z3923 u76 76)⟩,⟨Z1192,(R u98 Z2158 98),(R u63 Z3246 63),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4026,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1215,Z2179,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),Z4108,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3639⟩,⟨Z678,(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61),Z3827⟩,⟨Z1032,(R u40 (R u34 Z1918 34) 40),Z2972,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1264,Z2223,Z3390⟩,⟨⟨(R u65 Z447 65),(R Z4124 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1429,(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2776,Z3860⟩,⟨Z1072,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3017,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1299 18),Z2257,Z3500⟩,⟨⟨Z532,(R Z4140 u112 112),Z532,Z532⟩,(R u125 Z1492 125),Z2636,Z3758⟩,⟨Z936,(R u40 (R u34 Z1800 34) 40),(R u40 Z2871 40),Z3884⟩,⟨(R u82 Z1115 82),Z2070,(R Z3123 u128 128),Z3985⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4092,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1346,Z2330,Z3579⟩,⟨⟨(R Z591 u16 16),Z4156,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u96 Z1541 96),Z2678,Z3793⟩,⟨Z970,Z1880,(R (R Z2938 u59 59) u61 61),(R Z3910 u72 72)⟩,⟨Z1167,Z2115,(R Z3198 u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1231 u72 72),(R Z2191 u59 59),Z3318⟩,⟨⟨(R Z374 u16 16),Z4112,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1397,(R u40 Z2449 40),Z3651⟩,⟨(R Z695 u16 16),(R u34 (R Z1729 u2 2) 34),Z2736,Z3832⟩,⟨Z1043,(R u98 Z1948 98),Z2990,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1274,Z2229,Z3428⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1447,(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨(R u82 Z903 82),Z1769,Z2782,Z3864⟩,⟨(R u18 Z1081 18),(R u40 Z2019 40),(R Z3092 u59 59),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1316 82),(R (R Z2275 u76 76) u112 112),Z3538⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,Z1506,(R (R Z2646 u119 119) u123 123),Z3762⟩,⟨Z950,(R u98 Z1827 98),Z2898,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1126,Z2083,(R u127 (R u125 Z3154 125) 127),Z3993⟩⟩,⟨⟨⟨Z303,Z4096,Z303,Z303⟩,Z1355,Z2339,Z3593⟩,⟨⟨Z626,Z4160,Z626,Z626⟩,(R u63 Z1571 63),Z2682,Z3801⟩,⟨(R u18 Z981 18),Z1887,Z2946,(R Z3914 u72 72)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),(R u125 Z3208 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1242,Z2198,Z3328⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1404,Z2511,Z3680⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1736 98),Z2753,Z3840⟩,⟨Z1053,(R u40 Z1962 40),Z2995,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,Z1283,Z2236,Z3456⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4132,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R Z1470 u61 61),Z2604,Z3733⟩,⟨(R u82 Z912 82),Z1780,Z2795,Z3874⟩,⟨(R u18 Z1094 18),(R u40 Z2026 40),Z3111,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4083,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1328 82),(R Z2300 u61 61),Z3543⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,Z1510,Z2654,Z3773⟩,⟨Z961,Z1852,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3901 u72 72)⟩,⟨(R Z1151 u55 55),Z2093,(R u127 (R u125 Z3164 125) 127),Z3997⟩⟩,⟨⟨⟨Z319,Z4100,Z319,Z319⟩,(R Z1366 u59 59),Z2349,Z3602⟩,⟨⟨Z638,Z4164,Z638,Z638⟩,(R u96 (R u80 Z1649 80) 96),Z2697,Z3808⟩,⟨(R u82 Z998 82),Z1901,(R u125 Z2957 125),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1186,(R u98 Z2151 98),(R Z3229 u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1251,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1421 96),Z2538,Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2761,Z3849⟩,⟨Z1064,Z1997,Z3007,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z4056 u112 112),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1288,Z2243,Z3491⟩,⟨⟨Z520,(R Z4136 u112 112),Z520,Z520⟩,(R u125 Z1480 125),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨Z924,Z1792,Z2804,Z3880⟩,⟨(R u82 Z1107 82),(R u40 Z2030 40),(R (R Z3118 u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨Z249,Z4088,Z249,Z249⟩,(R u82 Z1334 82),(R u125 Z2321 125),Z3574⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,(R u96 Z1527 96),Z2665,Z3787⟩,⟨Z965,Z1867,Z2922,(R Z3906 u72 72)⟩,⟨(R Z1155 u55 55),Z2106,Z3177,Z4003⟩⟩,⟨⟨⟨Z342,Z4104,Z342,Z342⟩,Z1375,(R u63 Z2385 63),Z3632⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1666 1) 34),Z2707,Z3816⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2966,(R Z3924 u76 76)⟩,⟨Z1198,Z2166,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
