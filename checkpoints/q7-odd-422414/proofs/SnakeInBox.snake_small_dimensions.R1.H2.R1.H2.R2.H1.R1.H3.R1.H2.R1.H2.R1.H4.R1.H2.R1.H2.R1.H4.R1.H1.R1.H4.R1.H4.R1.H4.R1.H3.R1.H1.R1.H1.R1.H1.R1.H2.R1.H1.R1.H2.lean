import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 85772107743256) (lf 141838208024582) (lf 141838208024582)) (lf 102815948431499) (lf 8707854109071898132620) (lf 1135037413930401964)) (node (node (lf 14027202705) (lf 1917034) (lf 14027202705) (lf 14027202705)) (lf 63225878437907) (lf 7852499029) (lf 136904835801273)) (node (lf 17044376608779) (lf 136901614297257) (lf 53332555816989) (lf 3457325)) (node (lf 86871888822416) (lf 13490512007) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 62127843434573) (lf 16174948529)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 1089973376486105234) (lf 14161600663) (lf 1139544861982818492)) (node (lf 102814874558611) (lf 11584834534455803985946) (lf 121510733455517) (lf 3391803)) (node (lf 56628540137479) (lf 15638012103) (lf 66528037642313) (lf 3375473))) (node (node (node (lf 10403029131) (lf 128653464518686) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 132505178595529) (lf 133605831098546)) (node (node (lf 100615582834835) (lf 138554169589866) (lf 100615582834835) (lf 100615582834835)) (lf 16443220149) (lf 15101272277) (lf 3326211)) (node (lf 51131384569883) (lf 33539064438813) (lf 6510338127) (lf 3359055)) (node (lf 1384489) (lf 120410416455883) (lf 58830516477995) (lf 3375481))) (node (node (node (lf 25840603766799) (lf 131953610063926) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526737) (lf 1522279351851835410) (lf 134706483601589)) (node (lf 1253401) (lf 101167352135846) (lf 12765570287955624935450) (lf 3490077)) (node (lf 10551960982613777399830) (lf 4228309023) (lf 1843417) (lf 3244381)) (node (lf 15637749897) (lf 6241755211) (lf 68726792478797) (lf 3473791)))) (node (node (node (node (lf 9799024774) (lf 1245208) (lf 9799024774) (lf 9799024774)) (lf 129205167055019) (lf 12322848423588720623686) (lf 62129722695729)) (node (node (lf 1812111379) (lf 2064508) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 14832804051) (lf 68727329366077)) (node (lf 50031738724379) (lf 833265998702641304) (lf 68725987057749) (lf 3506479)) (node (lf 123155772539024) (lf 15503777927) (lf 128108608413863) (lf 3309929))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 11611234445) (lf 53331750412305) (lf 63228563054643)) (node (node (lf 10182981059645284720658) (lf 131956428636256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852171315) (lf 118761350283414) (lf 2072817)) (node (lf 120409073885339) (lf 103916399648923) (lf 123709890928797) (lf 3350935)) (node (lf 96218610196615) (lf 15638143177) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 13624369291) (lf 138549069316126) (lf 13624369291) (lf 13624369291)) (lf 11142112669538808283150) (lf 132505178595473) (lf 66528306159669)) (node (node (lf 10671562903) (lf 136355683172466) (lf 10671562903) (lf 10671562903)) (lf 31339772698647) (lf 16711950553) (lf 3514795)) (node (lf 12684861595) (lf 68723570745373) (lf 6375989279) (lf 3490127)) (node (lf 3825606697) (lf 120410282221707) (lf 1630361895557480490) (lf 3506553))) (node (node (node (lf 43432789794827) (lf 113262180548666) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849681) (lf 133605361361107) (lf 2039929)) (node (lf 10268893333) (lf 100617260679318) (lf 121510733373595) (lf 3490079)) (node (lf 10671579287) (lf 1679561) (lf 194620672491619) (lf 3440993)) (node (lf 58827026571307) (lf 5436448781) (lf 13429734148749316948012) (lf 86871082516496)))) (node (node (node (node (lf 4764852231) (lf 126454038577176) (lf 4764852231) (lf 4764852231)) (lf 1053937981860438154) (lf 114912858300615) (lf 1657386792527724592)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 16443449557) (lf 1711436585126035516)) (node (lf 50029859659787) (lf 1116994424494424216) (lf 68725987057693) (lf 3359031)) (node (lf 1482925) (lf 5973286983) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 62127843418129) (lf 1666395090623021106)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 66526963769429) (lf 1974497)) (node (lf 120407194820747) (lf 103366643826858) (lf 139103053652125) (lf 3227973)) (node (lf 100617059360903) (lf 50033081294923) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 112710479093899) (lf 138550143057966) (lf 112710479093899) (lf 112710479093899)) (lf 11812593834) (lf 8855446076609906966672) (lf 13724918087124272185396)) (node (lf 100615985488019) (lf 11437260579666835947542) (lf 16711884953) (lf 3244303)) (node (lf 12684861589) (lf 139100906021037) (lf 1585320401457348696) (lf 3342675)) (node (lf 12416524455) (lf 129206509461643) (lf 129758144512170) (lf 3375485))) (node (node (node (lf 43433863536647) (lf 128655343566906) (lf 43433863536647) (lf 43433863536647)) (lf 1466419) (lf 16309182611) (lf 1693419988130136120)) (node (lf 119309428007061) (lf 66524279136297) (lf 120960977617050) (lf 3260709)) (node (lf 15100797085) (lf 1630279) (lf 15705358563) (lf 3539297)) (node (lf 58827026554891) (lf 15906480331) (lf 132507057873101) (lf 113259361976336)))) (node (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 13960339654) (lf 132507057660081)) (node (node (lf 14161191059) (lf 123159932829786) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 16443416725) (lf 16980484317)) (node (lf 87421711769747) (lf 34638576115755) (lf 123709890977997) (lf 3506487)) (node (lf 56628540153895) (lf 5436416009) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 5033287691) (lf 113260301500446) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 123709085573325) (lf 133605898215603)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 53332287234073) (lf 3195139)) (node (lf 6862900449933387776138) (lf 102816283967642) (lf 9298167940976811278492) (lf 3211591)) (node (lf 819750800968704134) (lf 58829174300683) (lf 1117024664621220008) (lf 3178869))) (node (node (node (lf 17043571204107) (lf 119858981978166) (lf 17043571204107) (lf 17043571204107)) (lf 62125695688749) (lf 63228026200147) (lf 136905641320661)) (node (lf 10671546503) (lf 101717107957911) (lf 51133398212635) (lf 3522841)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 15101305049) (lf 3440987)) (node (lf 11879653513) (lf 1053955576194228362) (lf 1941613) (lf 3359103))) (node (node (node (lf 44531361898509) (lf 1687630) (lf 44531361898509) (lf 44531361898509)) (lf 63225475784723) (lf 6241820755) (lf 136905641107641)) (node (lf 119309428007049) (lf 11511025036863824265240) (lf 1810525) (lf 3326247)) (node (lf 10537345169) (lf 1468229558448218118) (lf 57731273482279) (lf 3342691)) (node (lf 10994736881380184383498) (lf 14027432077) (lf 130307900154029) (lf 128652524994576))))) (node (node (node (node (node (lf 1138823) (lf 86871619387416) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 936845489248239752) (lf 1966192) (lf 936845489248239752) (lf 936845489248239752)) (lf 11289668611578937106450) (lf 6241820693) (lf 1121530463204868280)) (node (lf 32437673631771) (lf 136901614297241) (lf 68725718605909) (lf 3359023)) (node (lf 123155906789528) (lf 15503843527) (lf 1612345298024710182) (lf 3506535))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307651596) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 138553095848026) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 14497235142) (lf 778303)) (node (lf 120407060603027) (lf 11584825526706189451290) (lf 139103053766861) (lf 3440955)) (node (lf 10847144907794660253702) (lf 13490512009) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (lf 11142112670088899674150) (lf 114912858284177) (lf 2007157)) (node (node (lf 10268893331) (lf 133057014022256) (lf 10268893331) (lf 10268893331)) (lf 16443154581) (lf 16711885013) (lf 3350935)) (node (lf 10478020865789331144716) (lf 68723570860077) (lf 6510338079) (lf 3408207)) (node (lf 3288670247) (lf 129206509478091) (lf 1630362445917470794) (lf 3408249))) (node (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849709) (lf 14698586323) (lf 1117027414004367540)) (node (lf 48932092846103) (lf 101167352135830) (lf 12765570287405265141786) (lf 3359007)) (node (lf 10551960982613777399822) (lf 4228243487) (lf 1843409) (lf 3318163)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 68726792478765) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 113259898847256) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 12322848423588720623630) (lf 62129454063665)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 100617462112403) (lf 16443416787) (lf 1711436585663037532)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 53332555767837) (lf 3522863)) (node (lf 160532187676712) (lf 1035941177416278150) (lf 127008828350631) (lf 3342697))) (node (node (node (lf 900812294115631238) (lf 131951865233436) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 62127843434513) (lf 1666395641519816786)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094107701) (lf 14497136790) (lf 2072801)) (node (lf 102815008776339) (lf 103916399583387) (lf 123709890863261) (lf 3547567)) (node (lf 127005338443943) (lf 14564270217) (lf 132506789404873) (lf 3506545))) (node (node (node (lf 13624500363) (lf 100067235512366) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 132505178579089) (lf 68727329415253)) (node (node (lf 100615582834823) (lf 138555109113976) (lf 100615582834823) (lf 100615582834823)) (lf 34638307680295) (lf 15101272217) (lf 3547567)) (node (lf 14832345243) (lf 103916399665309) (lf 1843297) (lf 3539279)) (node (lf 7046832169) (lf 129206375243915) (lf 130307900137643) (lf 3539321))) (node (node (node (lf 43433863536651) (lf 119859250413626) (lf 43433863536651) (lf 43433863536651)) (lf 1080961229026328720) (lf 133604958691475) (lf 66528306077785)) (node (lf 12416393367) (lf 1515577) (lf 120410684874907) (lf 3522847)) (node (lf 10671571094) (lf 1745097) (lf 194621209362531) (lf 3473761)) (node (lf 58827831877675) (lf 7315628109) (lf 13429788191944845393964) (lf 100065222246416)))) (node (node (node (node (lf 2617434119) (lf 128653061865496) (lf 2617434119) (lf 2617434119)) (lf 1053944578930204810) (lf 114363102478534) (lf 1657386792259289136)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 14564368533) (lf 16980549869)) (node (lf 50031738740763) (lf 1531963) (lf 68725718556701) (lf 3408183)) (node (lf 12081004712) (lf 7047028807) (lf 127008761233574) (lf 3506539))) (node (node (node (lf 1006739467) (lf 100066161770526) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 17044108140563) (lf 131956831289446) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 53332287332377) (lf 138555110064352)) (node (lf 120409073901723) (lf 103366643826842) (lf 9298167940976811344076) (lf 3293509)) (node (lf 127005875364007) (lf 58829979623499) (lf 132506789159081) (lf 3424627))) (node (node (node (lf 918820095555379338) (lf 102266795671606) (lf 918820095555379338) (lf 918820095555379338)) (lf 11812593830) (lf 8855446076609906933904) (lf 13724936101522781667380)) (node (lf 10671546515) (lf 11437260579666835849238) (lf 9150593986187708924056) (lf 3178773)) (node (lf 14832345229) (lf 139100906021021) (lf 1585320401457348688) (lf 3211609)) (node (lf 11342766217) (lf 129207314768011) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 43433863667727) (lf 131953878499386) (lf 43433863667727) (lf 43433863667727)) (lf 32439284441139) (lf 133605361344659) (lf 1693419987324829752)) (node (lf 12416393353) (lf 66524279136281) (lf 120960977551514) (lf 3309861)) (node (lf 10671562897) (lf 56630151028807) (lf 16242229475) (lf 3162467)) (node (lf 58827831861259) (lf 13758980237) (lf 132507057873069) (lf 119856431841296)))) (node (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 3020251149) (lf 13893189830) (lf 16175145169)) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 14564352199) (lf 16980484285)) (node (lf 87421711769739) (lf 32439015923739) (lf 139103322218715) (lf 3522871)) (node (lf 30239724199943) (lf 7047159881) (lf 62129454243881) (lf 3309933))) (node (node (node (lf 2885902347) (lf 119857371365406) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 132505178595533) (lf 134156727894226)) (node (node (lf 30238650327047) (lf 131957099724906) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 66526963769369) (lf 3227907)) (node (lf 8043492070650799079562) (lf 1548349) (lf 9298154428528259072156) (lf 3342663)) (node (lf 1035923583082487942) (lf 58829979607051) (lf 1925227) (lf 3277173))) (node (node (node (lf 17043571204103) (lf 123157516910646) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688745) (lf 63227623530515) (lf 136905641320629)) (node (lf 12282224791) (lf 101717107859607) (lf 50033349713947) (lf 3244315)) (node (lf 1302559) (lf 4228341807) (lf 15101305049) (lf 3473755)) (node (lf 15637815465) (lf 1053962173263995018) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 44533509398543) (lf 1785946) (lf 44533509398543) (lf 44533509398543)) (lf 32439284424723) (lf 7852433491) (lf 16712016089)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 53332555817045) (lf 3162411)) (node (lf 15100780697) (lf 13893181639) (lf 57731273252903) (lf 3359079)) (node (lf 102816082665643) (lf 15906611405) (lf 139104396091565) (lf 131951059927056))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 44535523139599) (lf 1974385)) (node (node (lf 1204243) (lf 1982578) (lf 1204243) (lf 1204243)) (lf 11289920813158069854226) (lf 7852433429) (lf 2072701)) (node (lf 50029859676187) (lf 136901614280857) (lf 51133398229021) (lf 3440943)) (node (lf 123155906789520) (lf 13893165191) (lf 128108608643271) (lf 3539303))) (node (node (node (lf 891803995751907463) (lf 123155772080156) (lf 891803995751907463) (lf 891803995751907463)) (lf 11879686315) (lf 62127843434569) (lf 1990771)) (node (node (lf 14161436819) (lf 126458870415456) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 118761350283414) (lf 25636356158)) (node (lf 102814874558603) (lf 11584834533905444192282) (lf 121510733389981) (lf 3506491)) (node (lf 10847144912192706764806) (lf 14564335817) (lf 13282160193960348811304) (lf 3441009))) (node (node (node (lf 13624254603) (lf 133051511095326) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899674126) (lf 132506252353743) (lf 68727597867123)) (node (node (lf 87421443301511) (lf 136355548954736) (lf 87421443301511) (lf 87421443301511)) (lf 9002857885867424759956) (lf 14564368537) (lf 3449251)) (node (lf 10478164998020038606868) (lf 68723570860061) (lf 6376087631) (lf 3440975)) (node (lf 3825541159) (lf 113813212455051) (lf 1630362445917470762) (lf 3424633))) (node (node (node (lf 43433863553039) (lf 138550679928886) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 16309199059) (lf 1135041812513849524)) (node (lf 10330573028832560988180) (lf 828762948696850582) (lf 121510733439179) (lf 3408159)) (node (lf 10551960982613777367054) (lf 630857) (lf 1859683) (lf 3375457)) (node (lf 1400875) (lf 6241787981) (lf 68727060930637) (lf 3539327)))) (node (node (node (node (lf 1543626759) (lf 119856968712216) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 12322848423588720590862) (lf 1657386792527921232)) (node (node (lf 3422740499) (lf 123159127523406) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 14295916693) (lf 1711436585663037500)) (node (lf 50029859659795) (lf 1116994424628740248) (lf 68725987057741) (lf 3277107)) (node (lf 1417385) (lf 1646665) (lf 127558852821190) (lf 3359083))) (node (node (node (lf 900812294652502150) (lf 133051376877596) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 62128917192781) (lf 1666395641519816754)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 14094483606) (lf 2040049)) (node (lf 120407194820755) (lf 102816351084699) (lf 139103322218653) (lf 3178821)) (node (lf 100616656707719) (lf 15638012041) (lf 132506789404841) (lf 3539313))) (node (node (node (lf 909820593553113227) (lf 1425454) (lf 909820593553113227) (lf 909820593553113227)) (lf 96768768688294) (lf 132505178546321) (lf 68727597867093)) (node (lf 10268893319) (lf 30239992635415) (lf 16711885001) (lf 3383707)) (node (lf 121506572230805) (lf 139100906021045) (lf 53332555800657) (lf 3162451)) (node (lf 7046897705) (lf 129207314800843) (lf 129207851638955) (lf 3187075))) (node (node (node (lf 25840603750407) (lf 123157785346106) (lf 25840603750407) (lf 25840603750407)) (lf 1080961229026295952) (lf 16309248211) (lf 1693419988130267224)) (node (lf 14563877015) (lf 31339772813337) (lf 120960977617098) (lf 3178789)) (node (lf 10671595673) (lf 1745101) (lf 194621209395299) (lf 3490145)) (node (lf 32438747488267) (lf 14027432139) (lf 13429788193594314162220) (lf 102264245534736)))) (node (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 114363102478534) (lf 16175177937)) (node (node (lf 5570453523) (lf 136353267253326) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 16443482325) (lf 16980549853)) (node (lf 85231410240267290920763402) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 1368103) (lf 5973352521) (lf 1908841) (lf 3539307))) (node (node (node (lf 1812062219) (lf 102265185058846) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 53331750363153) (lf 134706483716275)) (node (node (lf 17044108140551) (lf 133056342933606) (lf 17044108140551) (lf 17044108140551)) (lf 12148170901) (lf 66526426865689) (lf 3162371)) (node (lf 120409073868947) (lf 103366643761306) (lf 8265136760400524181660) (lf 3342661)) (node (lf 127005338427527) (lf 58829979639883) (lf 1080992019110232232) (lf 3473779))) (node (node (node (lf 918828892453707914) (lf 1490998) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745444006) (lf 8855446076609772716176) (lf 13724936103172250435636)) (node (lf 12282159251) (lf 11437260579116744491030) (lf 1794139) (lf 3277079)) (node (lf 14832607389) (lf 1135011022429913244) (lf 1585320401457315920) (lf 3359067)) (node (lf 15637749927) (lf 1053962173398221003) (lf 129758144315562) (lf 3416479))) (node (node (node (lf 81605370723237347941498886) (lf 136351925076026) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225610018867) (lf 1089990970819895442) (lf 16712114393)) (node (lf 14563877001) (lf 66524279119897) (lf 990912328639266970) (lf 3326245)) (node (lf 15100797081) (lf 56630151012359) (lf 16242262243) (lf 3260771)) (node (lf 10994520702001000833034) (lf 14832771277) (lf 139104127639757) (lf 123154966773776)))) (node (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 1712209) (lf 16175145137)) (node (node (lf 12013723795) (lf 128657491050586) (lf 12013723795) (lf 12013723795)) (lf 837769598330101906) (lf 14564352151) (lf 16980353213)) (node (lf 102815008792731) (lf 11584834534455804051498) (lf 123709890977949) (lf 3211577)) (node (lf 56628540203047) (lf 14027399367) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 5033385995) (lf 123155906297886) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 114912858316945) (lf 134156727894194)) (node (node (lf 10256632912558071889926) (lf 133056611369066) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16443187381) (lf 66526426767385) (lf 3260675)) (node (lf 8043618171440365453450) (lf 33539064504349) (lf 9298167940976408625308) (lf 3162443)) (node (lf 1035927981128999046) (lf 12175328513094859710474) (lf 59930565173323) (lf 3309941))) (node (node (node (lf 25839664226311) (lf 126456051843126) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688721) (lf 63228026183699) (lf 139104664576213)) (node (lf 12282159239) (lf 100617327796375) (lf 12765570287955625001034) (lf 3326235)) (node (lf 17044242358287) (lf 4228341791) (lf 1843421) (lf 3490139)) (node (lf 12416524425) (lf 1679437) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 11879456905) (lf 1835104) (lf 11879456905) (lf 11879456905)) (lf 63225878470707) (lf 6241853525) (lf 16712016057)) (node (lf 1269787) (lf 136901614297269) (lf 53332555817037) (lf 3309867)) (node (lf 15100780689) (lf 113812943986823) (lf 1612345848116297798) (lf 3408231)) (node (lf 96218878664843) (lf 14832738445) (lf 132507057627309) (lf 136349106503696))))) (node (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 43435743043599) (lf 62129722695761)) (node (node (lf 1543675923) (lf 2031736) (lf 1543675923) (lf 1543675923)) (lf 11289920815357093109778) (lf 14564368595) (lf 68727329366109)) (node (lf 32437539397643) (lf 136901614182553) (lf 68725718605853) (lf 3457327)) (node (lf 123155906756752) (lf 127007486173319) (lf 128108608643239) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 62128917192783) (lf 64329148424243)) (node (node (lf 7748434236364146507923) (lf 128657893703776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 14497235094) (lf 2072825)) (node (lf 120407060603019) (lf 103916399648939) (lf 139103053766813) (lf 3522875)) (node (lf 100617059377319) (lf 15638077641) (lf 13282196226605859799080) (lf 3457393))) (node (node (node (lf 11476885643) (lf 136350046027806) (lf 11476885643) (lf 11476885643)) (lf 11142112670088899641358) (lf 123709085573265) (lf 66528306159701)) (node (node (lf 100615985504407) (lf 138554572243056) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 15101272265) (lf 3482023)) (node (lf 10478164998020038606860) (lf 68723570810909) (lf 6376087583) (lf 3457359)) (node (lf 7046766631) (lf 129207314784459) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 25840603750411) (lf 1523770) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 14295916691) (lf 1135043461982617780)) (node (lf 10330573028832560988168) (lf 101167352037526) (lf 121510733439131) (lf 3473695)) (node (lf 86441664369572064459407374) (lf 178126521466952) (lf 63229100089443) (lf 3408225)) (node (lf 32438747504683) (lf 7315529805) (lf 68727060930605) (lf 83572547584016)))) (node (node (node (node (lf 2617368583) (lf 123155503644696) (lf 2617368583) (lf 2617368583)) (lf 837765199746654346) (lf 12322848423038629232654) (lf 1657386792527921200)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 14832836821) (lf 1711436585662906428)) (node (lf 32437673615371) (lf 1116994424628641944) (lf 53332555702301) (lf 3309875)) (node (lf 1482921) (lf 5436416071) (lf 127558852821158) (lf 3391851))) (node (node (node (lf 900812294652559497) (lf 136349911810076) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686285) (lf 53331750395921) (lf 1666395641519685682)) (node (node (lf 954862087519273109) (lf 138553498501216) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852236853) (lf 1777753) (lf 2040033)) (node (lf 102815008776331) (lf 846779546229620890) (lf 139103053717661) (lf 3195205)) (node (lf 127005875314855) (lf 1663051) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 123156980039726) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 8265082710607389065360) (lf 68727597867061)) (node (lf 12282175639) (lf 11437260579666835947558) (lf 14564270233) (lf 3162383)) (node (lf 121508719730843) (lf 103916399599773) (lf 12986944728738600517712) (lf 3277139)) (node (lf 11879653543) (lf 120410416439435) (lf 129758144512202) (lf 3219847))) (node (node (node (lf 43432789794823) (lf 126456320278586) (lf 43432789794823) (lf 43432789794823)) (lf 1080961228892078224) (lf 14698569875) (lf 1693419988130267192)) (node (lf 14563877013) (lf 66524279136309) (lf 990912328639266970) (lf 3195173)) (node (lf 10671595665) (lf 14228750536) (lf 133606435250403) (lf 3514795)) (node (lf 58827831894059) (lf 14832738507) (lf 139104396091627) (lf 1179664)))) (node (node (node (node (lf 4765048839) (lf 133051108442136) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 13960339658) (lf 16175177905)) (node (node (lf 12013707411) (lf 138552290541646) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 14832803989) (lf 16980549821)) (node (lf 85232590957988797898440714) (lf 33539064422427) (lf 123709890978005) (lf 3473719)) (node (lf 30239724216359) (lf 7047094345) (lf 66528037642343) (lf 3178861))) (node (node (node (lf 2885804043) (lf 1294366) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 62128917192721) (lf 134706483585203)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 66526963769417) (lf 3187075)) (node (lf 120409073868939) (lf 846779546229620890) (lf 9298167940976811344028) (lf 3162439)) (node (lf 127005875298439) (lf 50033081278475) (lf 1117020816129196200) (lf 3506547))) (node (node (node (lf 918828892453732493) (lf 113261912113206) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 1728595) (lf 139104933028083)) (node (lf 100615985488007) (lf 101717107957927) (lf 51133398278171) (lf 3326231)) (node (lf 121508719730837) (lf 1135011022027194524) (lf 1585320401323098192) (lf 3391835)) (node (lf 12416589993) (lf 981897982156300426) (lf 129207784521898) (lf 3441021))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 5973385299) (lf 16712114361)) (node (lf 14564139161) (lf 66524279021593) (lf 120410617757850) (lf 3211559)) (node (lf 15100797073) (lf 1468216364308684806) (lf 1892455) (lf 3309923)) (node (lf 10994736874783114616842) (lf 15906513101) (lf 139104127639725) (lf 126453501706256)))) (node (node (node (node (lf 11208417415) (lf 1277980) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 53331750412365) (lf 132506789224625)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (lf 1089971177462849682) (lf 14564253847) (lf 139104664395965)) (node (lf 120407194837147) (lf 11584834534455804051482) (lf 139103053766869) (lf 3359035)) (node (lf 56628003266567) (lf 14564270279) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 5033517067) (lf 126454441230366) (lf 5033517067) (lf 5033517067)) (lf 26941189316623) (lf 123709085573321) (lf 134156727763122)) (node (node (lf 87421443301523) (lf 136355146301546) (lf 87421443301523) (lf 87421443301523)) (lf 12685058197) (lf 12691900403601361141784) (lf 3293443)) (node (lf 1286173) (lf 68723570860085) (lf 6510338139) (lf 3342667)) (node (lf 1035927981531652230) (lf 12175328519691929477130) (lf 59930564976683) (lf 3252619))) (node (node (node (lf 43431850270727) (lf 128655075131446) (lf 43431850270727) (lf 43431850270727)) (lf 62125695639569) (lf 1522266157712302098) (lf 139104664576181)) (node (lf 6715326495144419672198) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3375389)) (node (lf 10551960965571011592206) (lf 4228309039) (lf 15101272273) (lf 3539291)) (node (lf 15637881001) (lf 5436448843) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 114910844559497) (lf 1884262) (lf 114910844559497) (lf 114910844559497)) (lf 63225610002451) (lf 7852466261) (lf 16711884985)) (node (lf 17044376608787) (lf 101717107875993) (lf 68725987057755) (lf 3326251)) (node (lf 15100747921) (lf 15503794375) (lf 1612345848116297766) (lf 3424615)) (node (lf 129204361732267) (lf 15906480269) (lf 1080994218401956012) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213a466c46d0945 0x2132427c7f504ba 0x1022467c7ef04ba 0xdba468c4270a82) (w 0x10641e188d3874a 0xe7420b48d58836 0xdc42be48d78836 0x236e066800891b3)) (q (w 0xdec25184ab08e2 0x23761e883c306de 0x18cc2be83710945 0x202446e85cf0aca) (w 0x237e32e86931102 0x912470c8cf0c25 0x1f6c3bd48e380c2 0x1b8e3ed86e291cb))) (q (q (w 0x22b2382c7c70e09 0x2042473c8a50b2e 0x12ec40a48e98976 0xcca40ac8c51152) (w 0x10f420b48eb8136 0x22dc47488a491db 0x23be3e387c491d3 0x23c63e287c70f49)) (q (w 0x1062479c56f0b19 0x235425148f5874e 0x23de267836e91ab 0x18cc2e783c311ba) (w 0x235632e869311aa 0x1da2381c7db0e05 0x155446ec7c50f8e 0x23ee2a1855491f3)))) (q (q (q (w 0x1d9247ec5970cd9 0x23ec0b288ff8dc6 0x1f8e3f186a491f7 0x240e37489018d92) (w 0x1f64352490582ca 0x24263e089078d9a 0x1d92485c7db0f81 0x1f6c3ec490d8fb6)) (q (w 0x1554487c6a50eca 0x244e47287c09223 0x24562cb88fd0afa 0x1d9448bc7db0e3d) (w 0x1ccc3b186f29233 0x19c248dc3670316 0x1b1c3c0491d9212 0xb8a48fc5830f03))) (q (q (w 0x242447e492183a2 0x1b343e0866e9247 0x242e4858710924b 0xb8a493c3cd09d9) (w 0x7542dc492985d6 0x24b623684ec9257 0x1064497c3ed11a5 0xdbc1e280089263)) (q (w 0x1e82499c37b070a 0x24de3ec89358fb6 0x24e62cb86a50c26 0x10f449dc44306dd) (w 0x24fe1e2836e927b 0x58c375c6cb0dd5 0x250635287e50226 0x106c20c83c31275))))) (q (q (q (q (w 0x1cc43df87989277 0x9522f5c3670bd6 0x67412149438412 0x251e14b82e2928b) (w 0xf3427686330b9d 0x1e824a4c6950d26 0xa5c19847038e06 0x1c1c3d486e69297)) (q (w 0x253e0958332929b 0x25462c1819505d1 0x1fbc4a9c4370aa9 0x24ee36287691276) (w 0x21fc25d88fd0f8a 0x23d446a858d1012 0x173c1e1836f06f6 0x220c32e86930c86))) (q (q (w 0x14fc35388870d52 0x21f4440894910f6 0xd6c42648d58d56 0x255649e841291eb) (w 0x24543e283711275 0x159429f864311fa 0x1f7c1b086a4922b 0x3243628855106e)) (q (w 0x2024253877f019e 0x245425784bb11be 0x15bc319887f0b2e 0x252443d853f11aa) (w 0x21f44408883110e 0x197435586a90d4e 0x21541b0883691ab 0x129c06780c911bf)))) (q (q (q (w 0x245625784bb1012 0x202449dc0cd0955 0x58a4a4c4af0976 0x24c420d49578226) (w 0x23862cb88e09263 0x16424acc1ef0489 0xa6c004495b836a 0x257e1c1889a92bb)) (q (w 0x5aa4b0c4470831 0xaf4333496381b6 0x193c19f868c92cb 0x96c2d1860e92cf) (w 0x6e00d802c92d3 0x25ae1ce83a50955 0x9423bdc9350ef5 0x25be0ff896d84c6))) (q (q (w 0x5924b8c94d02c5 0x21f24b9c361016e 0x146c444497582f6 0x91a4bbc87b10fa) (w 0x59437386c70e0e 0x25ee4ba881e92f3 0x24ba4bac9751011 0x6cc2c7492f890e)) (q (w 0x215443f85a912fb 0x16a64438883109a 0x25fe444835310cd 0x154c3e987d50ecd) (w 0x260e1a983329303 0x1d1a4c2c76f0ed9 0x1dbc3a447478f52 0x1c52384c7090e93)))))) (q (q (q (q (q (w 0x23fc2a949878d8a 0x48c09380089313 0x1d563ed87549317 0x1b24392498d8eca) (w 0x26463ea8720931f 0x263c3ae49938dca 0x26560928008931f 0x1d543e849978242)) (q (w 0x266e21f836e9333 0x266a4cec3830825 0x1f7c352499b8a32 0x267e1e788788fbf) (w 0x268629183c109e5 0x1c1a47bc4c511ed 0xbac16949a38d8e 0x269e02484ec934b))) (q (q (w 0x21e44d4c43906dd 0x26b609880089357 0x1f6c38849af825a 0x26ce36487189363) (w 0x1eb24dac6e905a6 0xb524dbc6130d96 0x20da4d9c6e91366 0x1ea43f049b986ba)) (q (w 0x91c383c6a50e0e 0x26f6365870a9377 0xba24dfc1fd04a1 0x148c1b749c18366) (w 0x27163ea87d29387 0x21ea364c6c90dd1 0x28c26f80090262 0xc0c17146e988ae)))) (q (q (q (w 0x27263968366938f 0x1b0e0c586c30de9 0x106a37ac3cf09e5 0x11c19849cb8942) (w 0x243c2a949cd8666 0x2746099816a939f 0x129a4e9c2070011 0x4ac00449d588de)) (q (w 0x82412749d7825e 0x276e097816a93b3 0x17524eec35f1099 0x275c0b549df8412) (w 0x278e050800893c3 0x17424f2c6570c79 0x1f6c3a049e78ade 0x1d5a4f5c76513d3))) (q (q (w 0x15bc32049ed8faa 0x27c6314858293df 0x16424f9c7470dcd 0x1c524fac1ab0b5a) (w 0x55c05647058e0a 0x1d120abc2bf092e 0x10e420b44978f8e 0x1c56004836f078a)) (q (w 0x16424fbc3cf09d9 0x6cc12a49f98366 0x221c2cb888293f7 0x21324fec6af0d62) (w 0x1c524ffc83706c6 0x160238ac46308de 0x159c4204a018b2e 0x229a502c8451407))))) (q (q (q (q (w 0xad40564a078ace 0x209408288989413 0x283610382509417 0x188a4bcc36312f1) (w 0x129a2fec43b0bfa 0xb8a507c4c508ce 0x284e0608a11852a 0x15d2363c6c70f4d)) (q (w 0x226250ac0490baa 0x285e41288af0a0e 0x286611382350ba9 0x115250dc3f70c05) (w 0x1e3250ec36b06da 0x23c4339478d8fb6 0x287e1c3841891e3 0xc36187818f0619))) (q (q (w 0x1c8c187c7c70f65 0x1ebe3ed87ae8e47 0xc2a3d9c16d06ad 0x92510c18d0322) (w 0x67444d4a23870a 0x1f543894a2590b2 0x1b143eb4a278f62 0x223ebc7c50d1e)) (q (w 0x28ae06c8a2981a6 0xcca516c41d0831 0x1f0a517c2b10572 0x1c1416747c3938a) (w 0x1a8c13e81ef0492 0xce411382108e0b 0x1f3435a4a318666 0x62c00086ed1467)))) (q (q (q (w 0x28de0f481f1146b 0x211a51cc4bb0ce1 0x1f543d84a3b8c8a 0x18b451382d08f63) (w 0x7bc1244a278d46 0x28fe0ca8582947b 0x251dca3b1091 0x2235ac6b70d6a)) (q (w 0x290606b86b781a2 0x1062521c9c50f45 0x19143174a458042 0x29261128212948f) (w 0xdba525c13309e1 0x26c0044a4d8882 0x1b2e3658726949f 0x28e2393c6450d1d))) (q (q (w 0x6742c14a3985e6 0x294e48b87d094a3 0x175a52ac5110d15 0x106a52bc0470092) (w 0x5541994a59879a 0x155c46e867294b7 0x10dc12e86128aaf 0x297e2f785d094bb)) (q (w 0x9523a0c9350e81 0x8c129493583ca 0x298e104825094c3 0x7660e781d91445) (w 0x270a478c8f10c25 0x299627689c38a3e 0x13da533c9af09ed 0x1c12534c13508de))))))) (q (q (q (q (q (q (w 0x4d42784705833a 0x1e463d4879094d7 0x89c536c22d04a1 0x29c60e7825094df) (w 0x1f543c74a73837a 0x29d622084188f1f 0xc7253bc5670b91 0x1c0c1224a798d96)) (q (w 0x1d363e6874c8e07 0x165c2ab4a7b8e5a 0x190c3384557886e 0x1cf63e6873c94fb) (w 0x13da4cdc5171335 0x6541694a7f879a 0x2a0e2ed86909503 0x13b427980a31359))) (q (q (w 0x2a1e2ae84f2950b 0x158c20c4a89935e 0x2a3617988869517 0xdba547c01f02d5) (w 0x12b4253837b0982 0xf04004846f1523 0x20dc2a3887b079e 0x151c1e7887a9527)) (q (w 0x36c06a88370012 0x129c1cf838a952b 0x26bc0b54a97895a 0x21ec54dc0db1533) (w 0x21e42a48545106e 0x20dc54a8a98953b 0x15042a1887b10f2 0x28c0044a9f8a7e)))) (q (q (q (w 0x12aa551c0491543 0x2a9e2638aa586f6 0x15842538aa312c5 0x21f454e8a951526) (w 0xaf41884a93953e 0x4f414b82e30c7a 0x151c41b8a8f02e2 0xf0c43d84750ae2)) (q (w 0x6dc00280030782 0xdbc26484cb035a 0x12ac2568487098e 0x2a56549801f0046) (w 0x21ec54ec4eb02d5 0x2a7e2a48545106e 0x21ec41b84eb151d 0x2a5443e853f0a86))) (q (q (w 0x8c2568a9f10f2 0x106c549ca93003e 0x158443e4a958046 0x2a5443c8541153f) (w 0x2a5600f80230956 0x1842554c46d09ed 0x2a2443e4aab8bb6 0x2a542a488370a82)) (q (w 0x2ab6549854510f6 0x2a623e3c7c70efd 0x129a557c0db152a 0x24840dd4ab18ac2) (w 0x2ace2b184169243 0x21f455688791526 0x2abe557887b0a7e 0x26aa55ac3830835))))) (q (q (q (q (w 0x13ca55bc879087e 0x2adc20b4ab98a32 0x2af643c84631577 0x105455fc37b06dd) (w 0xdba560c9f70a32 0x145c2764ac38a32 0x2b1e28c84ec958b 0x2b0400480d51522)) (q (w 0x262c0c04ac1958a 0x2a4428b80cf09de 0x2b0421c8447156e 0x151c43e887b157a) (w 0x21e455788370a86 0x6065498a95155a 0x12b24c5c345103d 0xdba549c01f0046))) (q (q (w 0x25ac2538a95891e 0x2a4c5334aad87ea 0x14fc2a1887b106e 0x2abe20b856310fa) (w 0x8c252855b09d9 0x21f443d8a67003e 0x15242a08545106e 0x104a533caaf10f2)) (q (w 0x8c2554aaf86f6 0x15145598878957b 0x2b06533846310f6 0x2aee5608abb10f1) (w 0x21ec2a48a89106d 0x2222544cabb0a8a 0x19c43228ac58d56 0xb3c38886cd0f82)))) (q (q (q (w 0x13cc099886704fa 0x221c1b782f30a32 0x132c26484c71012 0x21540ca86a3095e) (w 0x152441b8ac10302 0x151443d846d110a 0x8c2558a671576 0x106a544ca89003e)) (q (w 0x150443c8abb8046 0x2afa560ca8910fa 0x2a1420b841b07ea 0x21e441b84631582) (w 0x14fc2a0854310f6 0x299e5338a8910fa 0x14fc544ca9110f9 0x4b4109887b0786))) (q (q (w 0x28ac0b58aa313ae 0x299c128804b0012 0x13c404d84a69547 0x241b784c10a2e) (w 0x21ec38a83cf0782 0x20dc2a1854710fa 0x6f40c681cf1546 0x6041c1837b037e)) (q (w 0x2a6238ac02314ce 0x29cc0df4aa38046 0xdbc28b84f094e7 0x12c1e48a7306fe) (w 0x26bc55184a11456 0x151441b887d10f6 0x1c5443c85490a82 0x1c560118a670302)))))) (q (q (q (q (q (w 0x13c2551c39f094d 0x4b40b54abf87de 0x119c26084a49583 0x21e443e8419156e) (w 0x2b0443d85450a7e 0x2b2600487151456 0x145c252809b09e1 0x11bc20c8ab70982)) (q (w 0x152443e887b10f2 0x2b2441b85430a8e 0x1062564c0090e2a 0x21f4565c879156e) (w 0x2b3638a85430a92 0x222438886451249 0x221c17986ab05a6 0x29cc2c685950b5e))) (q (q (w 0x2c442a81950d46 0x1240b580c91012 0x128c2368575110a 0x12c1b58acd106e) (w 0x21f426387150302 0x151443d83d30a82 0x21f2492cac914ce 0xf3c21f887b0a7e)) (q (w 0x299c49288790832 0x21ea492cac90e2a 0x267e29f8541133e 0x16e2566c19104dd) (w 0x15d42c681d50d5e 0x130453984a308ca 0x10641e88ab7088a 0x12c38a81810806)))) (q (q (q (w 0x2b244cf887d124a 0x1304251418194ce 0x21ec1e4836f08c6 0x21f449287150a8a) (w 0x24965338ac9133e 0x606492818110f1 0x2a4c492c92f0955 0x60400f871514ce)) (q (w 0x2a4a38ac7150832 0x60400f8a67153a 0x151443d8549106e 0xdba0c0c71510f2) (w 0x215238ac4c1098e 0x24be17582f305ce 0x24533c3850959 0x124275813514e7))) (q (q (w 0x275c1c28a8a9593 0x14fc2a3887d106e 0x4f2564cac910f6 0x15840b884a70146) (w 0x14fc2a3887d106e 0x299c4d74acf90f6 0x20dc2a18a8895a3 0x2b3c27583c115a2)) (q (w 0x129a544c0491592 0x21f443d856109d6 0x2a2443c85410a8a 0x2b260b588369513) (w 0x288a567ca890a92 0xdbc00484ab0756 0xf3c231846f1266 0x123c27849338782))))) (q (q (q (q (w 0x129c1cf8ad186de 0x2a240c08933095a 0x24ce56788790782 0x24cc43d85471591) (w 0x9c417449339512 0x2b3e2b084aa9513 0x12aa569c18d0621 0x7bc4334ad58e2a)) (q (w 0x10f407a818895af 0x2a141b7811f1446 0x20dc20a896b09e6 0x15042a1846310f2) (w 0x2b3c43e84ad0956 0x2b52542c9330302 0x104a56cc4150872 0x2b6443e4adb956e))) (q (q (w 0x151443c89330a7e 0xdba542ca8510f6 0x12b44b58ad98912 0x21e42098a8507ea) (w 0x146456a4add9266 0x15042a2887d10f6 0x105a542ca8515ba 0x24cc2764ad59266)) (q (w 0xc8449a88e095bb 0x1b34362871f0f4a 0xd1433787c10f8a 0x2024322892f0856) (w 0x221c44188890fde 0x1aac0bb89fd02ea 0x11b444286af0d62 0x3f40c086a315ba)))) (q (q (q (w 0x47c40f813310ce 0x20dc4d7838910fe 0x21e4542887b0a92 0x145c56146c595aa) (w 0x26bc1c086c50d9b 0x2b5443c8549106e 0x221a362c87b150a 0x2a1a38fc6450d5e)) (q (w 0x1b16499887b0d8a 0x1b142a2841710f1 0xccc43346c59266 0x9b40c6826a8f4b) (w 0x9b62b186c484d7 0x150c41b83851531 0x150443c853f10f6 0x9b61368a8510fa))) (q (q (w 0x20dc515899f1395 0x21f42a088790a86 0x267c09884f704da 0x21f42a188371456) (w 0x9c419c46c584da 0x159c44047c590ce 0x1574362493390fe 0x1c541e08878933f)) (q (w 0x8441b84a30a92 0x12404d80091456 0x9b423684ed09e2 0x1052542c99f0d8a) (w 0x130438a89ab0782 0x2401084a3098e 0x152427888790136 0x1b141368a2b106e)))))))) (q (q (q (q (q (q (q (w 0x267c27849ab933e 0x269e4cf89ab134e 0x20dc2a48adb10f1 0x1f124d5c0490262) (w 0x1942b38a270e0a 0x213443f82f30c8a 0x9542c988871112 0x5dc3f786af0d56)) (q (w 0x36c06488551012 0x22042ba8549106e 0xf3c02583d310f2 0x2c40c089ab09e6) (w 0x2a14442899f0d8a 0x269c231826d0942 0x20dc2a48aca8e0b 0x128423187051456))) (q (q (w 0x1b1613686c5134e 0x183c16989b10f41 0x233c2ed89fd033a 0x954440887f109a) (w 0x12c1e8838305e6 0x106444388831112 0x1abc35886ab082e 0x2c40c086a302ee)) (q (w 0x28ac29f887d10f2 0x202406d88550a8a 0x9b42a388370192 0x21f42b186c510f6) (w 0x606362887b0a7e 0x952136c6af10f9 0x1e442e346c58416 0x10fe21f89a88e0b)))) (q (q (q (w 0x1c2a381c7030c21 0x7440dd470b936e 0x267e49082e88f8b 0xd9c0008a330e59) (w 0x269e16086668e5b 0xa5c174469f8d3e 0x26ae14b83389353 0x14de29b836d0a71)) (q (w 0x64a29cc76f0f55 0x11b425349b183a2 0x148c1e384f2936f 0x28ce47b893a944f) (w 0x13c4542c4950c75 0xf342094a8788d2 0x2a8e55184ac9533 0x212e42580610fd5))) (q (q (w 0x2b2e1fa83fd0105 0x35456ac0dd0011 0x58447f855095b7 0x2afe55f84f695bb) (w 0x15ca56fc2970c81 0xa2c1714ae18b16 0x2b963ea86e495c7 0x1542573c6451239)) (q (w 0x27b43ee4ae9921e 0x2bb635284dd15d7 0x1cb2577c53f09fe 0x16421d8c3b1076e) (w 0x18ea578c3a7073a 0x13242534af38ade 0x13b402483d895eb 0x18dc3314af789e2))))) (q (q (q (q (w 0xfec3004af9856e 0x172418d863095f7 0x2bfe2ed85c295fb 0x77400e83a30059) (w 0x44c1ae8160805b 0x1d5e57287569603 0x2b9608984e11602 0x2c0e1da810509c1)) (q (w 0x6ac00481fd0325 0xb0419841fd836a 0x40c0b04b05856e 0x23e43394b0786ba) (w 0xf5a47cc5970976 0x12b2584c36f08c6 0x13fc2704b0b8706 0x2c3e46a863e961b))) (q (q (w 0xd5a538ca7104a9 0x12420b4b118d56 0x2c564c685509627 0x1ca439f4b1789be) (w 0x2c6600083bd0d82 0xf0c58dc5f50b9d 0x14e629c876c963b 0x18323b6c2970c79)) (q (w 0x58258fc5990866 0x18c48249039206 0x2c8e213860c9643 0x1552592c20d1355) (w 0x12ec2a84b278846 0x2cae27c8ae89653 0x240a596c1cf0375 0x1d9c2a84b2f8226)))) (q (q (q (w 0x1a92598c7d30faa 0x14445744b338fba 0x2cde04d899e966b 0x1f7259cc4ff15d1) (w 0x1f4e35287d30faa 0x1cd41b347dd8d16 0x2406480875c8e6b 0x1a92388c90d0e21)) (q (w 0x1d942a947e18fc2 0x153a3edc7d90fb6 0x25723ecc7d9121a 0x1c107490d841a) (w 0x1b2c3f24b3b853a 0x2259ec6a5064a 0x1f443454b3f87a2 0x1c6e395871a9683))) (q (q (w 0x2d0e35282d10fca 0x2d162518021094d 0x2d1e1b8841d0825 0xc7a5a4c3850835) (w 0x111420b4b4b868a 0x2d141c584a2969b 0x2d462138552969f 0x2d4e1b884af0945)) (q (w 0xb8c5aac01f0375 0x63c5aa4b5785c2 0x154a5aac2e105c6 0x26043484b59931a) (w 0x1ea43b585529303 0xab4329476b8f4e 0x1e9e49b86a48ca7 0x159449bc5970af9)))))) (q (q (q (q (q (w 0x2d760eb82e696b7 0x163a5afc09f05c5 0x2d8e2d88b61835e 0x2d9632d828d0c79) (w 0x1372398c73106cd 0xe1c2c94b15962a 0x1634495859296cf 0x1c843ea8b329257)) (q (w 0xcca3eac3210e43 0x14fc59c4b698582 0x2dae08983249673 0x2ba25b6c3710951) (w 0xf0c20b4b6f895e 0x2b1e1e38ac696e3 0x13825b9c1d50b69 0x3242694b758226))) (q (q (w 0x1cce399836696ef 0x1a925bcc3c709d9 0x159431d4b7b8a8e 0x190415b866696fb) (w 0x87c2f54b7f8c76 0x237646e866c8bd7 0x15f42c181c70b4d 0x2e062648b4e8b4f)) (q (w 0x154a3ecc7d90d49 0x10a4031840b13d6 0x29ee53d83669707 0x13da3aec76f0eb9) (w 0x1c8418f4b85826e 0x173c02583d68e43 0x125c3bf4b878ba2 0x13fc3ed8b7a892f)))) (q (q (q (w 0x1f6e05884a88eff 0x2bae3528aeb09bd 0x225bdc517124d 0xe0c2514b89813a) (w 0x2e365c484a69717 0x58a5c7c1950afd 0x8c1744b9180c6 0x6e0e9801a9727)) (q (w 0x1a7a504c0971411 0x150c4b9469f892a 0x283e0618a0e92e7 0x2c32580c5471601) (w 0x14fc58b4b0d8a7e 0x1ba60c086e8962f 0x23bfc5430efd 0x1b0400046bf8d7e))) (q (q (w 0x1ae635c80008d83 0x235dc6bb0001 0x1bb40c540018d7a 0x1bb6377818a8d7b) (w 0x62a377c6f10315 0x1c04111418b8de6 0xd9e39783668447 0x88a352c7e50d49)) (q (w 0x1dbc37042238f52 0x1b6639586d88dc3 0x1cda378c7cd0ee5 0x1f3436746f38f9a) (w 0x1bee3e686fa8d9f 0x1bb235cc7cf0d71 0x1f3c1b346ed8f9e 0x1aee3df86ba86cf))))) (q (q (q (q (w 0x1dd2380c7bf0e61 0x1e7c000472b8f3e 0x1bbe3cf86ee8003 0x1cca35fc7630d7d) (w 0x1ca436b472f8ec6 0x1b7639486dc8daf 0x1bfa37cc7290df1 0x1ca436046ff8e52)) (q (w 0x1ca62458af88d83 0x2852398c54715c9 0x3f43744733808e 0x1cde0848b4a8dd3) (w 0x2bb23b1c6eb1601 0x167c48d476f876a 0x11c10847738b3a 0x1404f899e8eeb))) (q (q (w 0x1c0518a308f3f 0x1efe3d386108f53 0x2a123e6c6bf0e1d 0x122c32047cf8912) (w 0x266427047e58c7a 0x141c08486911333 0x1e9c3064a15868a 0x2b962838b02950b)) (q (w 0x2c0a576c45716f9 0x1b043a84af99202 0x2df622b863e9697 0xb8a5cac0050279) (w 0x1efa5cbc29901a2 0xe2400447bf8bb6 0x13c25ccc12d095a 0x2e7607e8b9b88ae)))) (q (q (q (w 0xec25cfc3890959 0x1d7426f43b188ba 0x1d743c14ba18f6e 0x2e963a3840e9747) (w 0x1a3c39b862709bd 0x18343a084088c4f 0x2e9e11586028e83 0x2eae2e78ba98bae)) (q (w 0x19c25d6c0b10955 0x1cbc3cd47d78fae 0x13ca110c2210bd2 0x13ac20b45e98266) (w 0x179c2f2891a8f37 0x2ec62ed860c975f 0x129a5d9c3cd1755 0x4243134bb588ae))) (q (q (w 0x141c26f46278a0e 0x2943cf4bb7820a 0x2ee618787588f3f 0x11825ddc3710959) (w 0x441bc4a7b94f6 0x1f6621387d8977b 0x129a5dfc1cd0b49 0x14c41b74bc18192)) (q (w 0x15943184bc38a5e 0x2f1e22b84dc978b 0x19ba3cec6c30f39 0x2f262d186130392) (w 0x128a5e5c5db0d15 0x234426e837108ae 0x128c04f847491a3 0x16ac2c64bcd8956))))))) (q (q (q (q (q (q (w 0xdfc2c64bcf86fe 0x2f4e21389ce97a3 0x12aa5e7c56f179d 0x2ef42044bd58192) (w 0xe2449d4bbd8816 0x2f5e2b78b7e9277 0x19ca5ecc56f0b9d 0x119431d46538ca6)) (q (w 0x194c3364bdb8cba 0x2f7606784aa8ca7 0x18f25efc37f0b21 0xf842044be18cbe) (w 0x2efc3384be387ca 0x1d8428a4bbf8cda 0x109c48845158e02 0x17c41e385ce8ec3))) (q (q (w 0x102401c83be97cb 0x109c2aa4be7881a 0x2e7e06e8b9e97d3 0x17aa5f5c46f0011) (w 0x165c306861307d6 0x2fb61b884aa8bd7 0x2fbe1f583e10b85 0x1a3a5f8c37f0945)) (q (w 0x1f3c5bf4b319662 0x2f2e3228bca97e7 0x4dc5fac3d309e5 0x2fe650480fa97ef) (w 0x2fee2c983a10b1d 0x2d56333896516a9 0x2e1a5fec5110aa1 0x2ffe2b78bd907de)))) (q (q (q (w 0xa7a600c3890955 0xce4601c3350566 0x26264c48160980b 0x18f2603c27105a1) (w 0xcd2604c65f0522 0x30361068c0b824a 0x303e06680c30011 0x2f1a608c0a105c5)) (q (w 0x2943d44bc7875e 0x304e2f2860c8f53 0x30561b5837f1799 0x18ba60bc0b11769) (w 0xb8260cc27108ae 0xd440c94c1b852e 0x27ce4f9840a983b 0x307e292852106dd))) (q (q (w 0x173c2eb83fb174d 0x308606c8c00974f 0x12aa611c0d90955 0xd144c04c258702) (w 0x8c0dc49818a22 0xa82613c58f0b1a 0x30a617482e70562 0xdba615c5f10b9d)) (q (w 0x2f42616c4cd0986 0x3746004bd18b5e 0x123c1fa88d2985f 0x30c609184f091a7) (w 0xa7a58dc3c71635 0x30ce19883350142 0x30d635e86fb03e9 0x30de3ef830f0c55))))) (q (q (q (q (w 0xba261cc5950b19 0x11641d84c3b852a 0x15444c684e08763 0xa5c1018330987b) (w 0x31062398640987f 0x23464f4875511a1 0x13b2621c0b702c1 0xdba622c3fb07e2)) (q (w 0xa5c1994c4787ea 0x2ec62138bb09893 0x312e32d82910c7d 0x2f42626c29716ad) (w 0xd143134c4f8ade 0x31461c1858c8c4f 0xdba629c487124d 0x8ac1074c558786))) (q (q (w 0xdc42b3857c98af 0x316e507800898b3 0xef262ec3850831 0x19521dec9c90e7a) (w 0x195631586310552 0x1cf624a848b124d 0x13ca62fc3830831 0xdec5e64c61983e)) (q (w 0xf4420b4c6386d6 0x314e2478c5298cb 0x13ca615c3c31855 0x1e6e1e689270f36) (w 0x14d2633c3670e71 0x6642bf4c6986d6 0x127434141998b3e 0x31b61d7841698d7)))) (q (q (q (w 0x31be39787bd0ca1 0x1382638c3ef1529 0x2bba639c7e30eba 0x11fc6374c7588ae) (w 0x3542534c77855e 0x196431d4c7988e2 0x31dc3454c7b88ca 0x4d427b4c778d22)) (q (w 0xf0c4764c7d88e6 0x31fe1e1841291db 0x2aba526c43b1499 0x11c42534aaf8882) (w 0x320e1bd84189903 0x106a642c2b30539 0xa6c19c4c87875e 0x2b661f78ad89913))) (q (q (w 0x1ef2141c70d0505 0xdc4516470d8e5e 0x322e1c3841a8f7b 0x30c2646c1f30b91) (w 0x121c23a4c3188e6 0x12ac04f8b8a991f 0x26c5854c918706 0x12dc2f54c938146)) (q (w 0x16341d4892a992b 0x237646e8554992f 0x184a64cc3f706dd 0x326e21b89530a72) (w 0x184a5eac8f717a9 0x25741994c9d8b2e 0x263e4c78320993f 0x2602484c9090ce5)))))) (q (q (q (q (q (w 0x14445984ca1886e 0x1f5e32287d69663 0x328e1d481db0b71 0x24aa652c10909bd) (w 0x6443014ca78ade 0x22349c6930cce 0x32ae00f8ca9813e 0x82412981b50ae1)) (q (w 0x32be06c816a995b 0x12aa658c5110e4d 0x185c1284cb3870a 0x81c19a4cb58baa) (w 0x32e626584aa996f 0xce2402c0c91009 0x12ec59c4cbb8412 0x218c25d8804997b))) (q (q (w 0x32fe2b785d6900b 0x24c2660c3450d21 0x299c1c284ab090e 0x16842d18bae9987) (w 0x331606c8cc28b43 0xce2663c32d0c7d 0x12ec5744cc9841a 0x42c08786c09997)) (q (w 0x43408886be999b 0x14ac294836e999f 0x334e159833899a3 0x140458b4cd5866a) (w 0x1244243863a99af 0x336e104833499b3 0x336266ec61904a1 0x2fc0b54cdf8ade)))) (q (q (q (w 0x6f412a40bf825a 0x8c12a4ce194e2 0x33963128ae099c7 0x952561c48f1585) (w 0x13b2524c2531492 0x163a673c4f30146 0xfb41ed4ce98356 0x17441f883d699d7)) (q (w 0x27ac2054ced8bae 0x194e386865299df 0x1602386c29b0665 0x165c489c6731226) (w 0x33ce0ea81bc99e3 0x2ea65ec856f1751 0x33d6148865b0c79 0x93a576caed15fd))) (q (q (w 0x2841984cf78356 0x151c0b14cf9866a 0x7740174cfb820a 0x270c27840f981f2) (w 0x33f6321868283bb 0x129a67fc3cf0011 0x32ac2554d01949e 0x26f41224d038946)) (q (w 0x1c2e38582469a0b 0xe7c568cabf15a1 0x2b02683c4ad094e 0xacc1ab4ac181a6) (w 0x12aa685c22d1a13 0x12246234d0d991e 0xe74623c4f709e6 0x18ec15b829c9a1f))))) (q (q (q (q (w 0x33ac20c4d118c82 0xc0c0c44ceb8836 0x9540238a489a27 0x249649284189a2b) (w 0x2a5a68bc5e30d19 0x11b43204d1988de 0x18ec15b86409a37 0xa743204d1d88da)) (q (w 0x301268fc46d1a3a 0x290c5414d21840e 0x348e0d982e69487 0x3382692c0f70311) (w 0x106420b83830096 0x164c0ea81b89a4f 0x121c2554d298b1a 0x14f2695c38514ce))) (q (q (w 0xfec3014d2d87f6 0x175c62b85ce9a5f 0x34c61c1859298af 0x343e20d8d0f082d) (w 0x34a2699c37f06dd 0x115c3184d358706 0x74415082e29a6f 0x34e661481bb031e)) (q (w 0x1fb2391c7230c5d 0x17642ea4d3b84ba 0xdda69fc3af1a7b 0xfd422a4c6798ce) (w 0x350e3d8862e9a83 0xb3a6a2c9bd0485 0x24945854d4784fa 0x24c2492c383156a)))) (q (q (q (w 0x13224dc4870936 0xe842554d4982a6 0x8dc0264d4b8752 0x8d43014d4d8456) (w 0x35462578bec9a9f 0x2b426a9c271148d 0x2b4625684a706fe 0x129a6aac37f0955)) (q (w 0x25ac6414d5789a6 0x4b404f816a9ab3 0x357601085929ab7 0x343a69ec1e51a79) (w 0x290c5554d5f879e 0x358620e8c6c9487 0xb9c17080d71711 0x1f0e3e1868c9ac7))) (q (q (w 0x18fa6b2c19d1149 0xdf453a4d67813e 0x9cc19f831c86fb 0x6545444a7586b2) (w 0x35a62b18b129513 0x69635c86f70349 0x1bde12a832d05d1 0x1db26b5c5670c59)) (q (w 0xfc42eb46578cae 0x1cc3f44d6d8ba2 0x1843f84d6f80ca 0x184a6b7cd6f1072) (w 0x1c1c1244d718856 0x27764ee88548e0f 0x26ea6b9c0731209 0x2ce443d49bb833a))))))))) (q (q (q (q (q (q (q (q (w 0x35966b2885a9aeb 0x33be2138cef0aa9 0x209255cc3c71571 0x17cc2e84d778206) (w 0x35ee02483d69af3 0x21e26bec4270815 0x36063068d7f884e 0x35b42eb84eb1af5)) (q (w 0x353c19a4d7b865a 0x1a0a6a7cd6d0ba2 0x1a926c1c3a5074e 0x1cc41b4a7994f2) (w 0x2d642704d8590f2 0x1bf25acc6a30a02 0x36260fa8d878d7e 0x2d623dbc9850f6d))) (q (q (w 0x4bc19a4d8b876a 0x139c24484749b1b 0xed44cc8a8289cf 0x1f0c33749998d46) (w 0x363e0fd81928f87 0x363c19882d704a9 0x219c4ff82fb05fe 0x27fa6c8c8df1372)) (q (w 0x32c1744d9384aa 0x165c3e14d958362 0x1f944b247c38bb6 0x29b46c84d978c7a) (w 0xbfc4338d8f0326 0x26e44ff88df05f6 0xd560b6835494db 0x21f26c8c0c71352)))) (q (q (q (w 0x1ebc0ba87d11962 0xcec17482710c5a 0xd3c40f8645018e 0x93c426835b10ce) (w 0x1a146c888850ace 0x8b4113888710fe 0x8c4a44cb18326 0x4bc28880090fae)) (q (w 0xd3c19c881f0256 0x21f41aa82270676 0x19143e188830d62 0x221c19d887f0d0a) (w 0xb5c6cb88850326 0x29b417582ff1962 0xae42dd85710d0a 0xd5451087b286ab))) (q (q (w 0xd5615c868514da 0xc1c4ee8a6f0325 0xd5615c83550606 0x27743d9cd8f04a9) (w 0x1f5e42a835910ce 0x28860eb825313b9 0x9ba658c12b02d5 0x10a45ac4d9182e6)) (q (w 0x288c43c4d99876a 0x5d4079887d1b32 0x4cc08e887b103e 0x9a43f780c501fa) (w 0x1f5c12981911b22 0xd644338a6d1442 0x2419989dd10aa 0x1f5c1588255040e))))) (q (q (q (q (w 0xd6443383551442 0xac44a789dd10aa 0xd644338a210fae 0xd561aa8a6d10aa) (w 0x2f023ebc6b110f9 0x1ebc3e08671095e 0x221432285670c5a 0xbac1388299014a)) (q (w 0xc0c443887f14da 0x29b406382e906aa 0x31c174494f86aa 0x364613182529443) (w 0x2e826cdc0c702d5 0x21ec40f862f0a0e 0x26a4099811d110a 0x2d025d0c0fd0d46))) (q (q (w 0x137c44187550bb6 0x213443d8d9109fe 0x219c614835b08da 0x12bc5e084571742) (w 0x2d0607e80c70d46 0x220c3e1816d1315 0x1f0e1ad884d1b22 0x219c4d48d6b1109)) (q (w 0x19c43e087af0f86 0x1ebe6cd80c71682 0x5cc40f8ca10fdd 0x364444185db02da) (w 0x26a4433835b109a 0x1a8c3d78645110a 0x3dc5e047af818e 0x31c5d084570f87)))) (q (q (q (w 0x5d443e4b4194da 0x288413887af1743 0xbfc0c98887129e 0xbac1aa82fb0606) (w 0x365a1aac87f14da 0x2214334868505ae 0xac46cb47af8c8a 0x191444287af0616)) (q (w 0x7442dd85710d0a 0x21e23d7c66906aa 0x21f443d8ceb1b32 0x3f4099881f0fde) (w 0x5ac0b6817302ea 0x253e06280030b76 0x6f41ac802310ce 0x7445368a2190aa))) (q (q (w 0x1f0c5364ca186aa 0x10bc1a3891a9ad7 0x19bc2a9868f0b3e 0x12c447787650fa2) (w 0x2c5c3ac8755096e 0x141c0b580fd09be 0x207c3f7887d08ae 0x5b40b981751ad6)) (q (w 0x29b406382eb0d46 0x74417d8193042a 0x21fc3d783551942 0x35ae0d8884c8f5f) (w 0x4c4433800906b6 0x31c05f816b0266 0x29b465087af10f6 0xc0c51047af86aa)))))) (q (q (q (q (q (w 0xd540e887af110e 0xae43d2435594da 0xc2c1ac87a58562 0xb5c18547af90aa) (w 0x219a510c1d10562 0x6dc42689d706b6 0x275c4334ca18366 0x277442a81b506b2)) (q (w 0x29427b4ca19942 0x3284075816a9b23 0xc8a6cdca6d06aa 0x21542df82e904e2) (w 0x219c1ac83451302 0x106c20e838713ae 0x1d5458683af082e 0x1a8c3b887650d96))) (q (q (w 0xc8e43c816b01fa 0x29244c0c8f510cd 0x287c58989d71b3b 0x241c380249b3f) (w 0xc8c43d812d0262 0x5ac6cf841d0aa6 0x14442dd86a310f2 0x4cc0988d9c8647)) (q (w 0x16ec07e8d9910f6 0x5cc3f7832302d6 0x5d443e816d103e 0xd5453680eb01e6) (w 0x9c45a040eb9b36 0x2214322816b05d2 0x21341ad88671352 0x29b44ee8303110e)))) (q (q (q (w 0x1ac42a7887c81e7 0x1934441877307ce 0x1a442cb866b0c9e 0x1d943e8857f0d1e) (w 0x13843ad87550f02 0x28642e883af0aca 0xcec10a88870d46 0x207c283887f046a)) (q (w 0x3284099811d10f6 0xb5c19c833101fa 0xc0c53680f3032a 0xbfc17d81930406) (w 0x2774426835b10ce 0x2e82079c0eb1102 0x15bc2c943238a22 0x29bc19a886686ab))) (q (q (w 0x21540c9835903fe 0x193e1818305060e 0x29b25a0c56f0b1d 0xbec42a4ba182d6) (w 0x366e433819306b2 0x94c10481ff03ae 0xc8c2704d9d84aa 0x4b43ae881f10f6)) (q (w 0x15fc00487830232 0x165c2b283af0092 0x8c444185d10baa 0xbec0d8819304c6) (w 0x3f407588810d46 0x328443f81d1032a 0x3cc1258a6d1742 0xae419888668647))))) (q (q (q (q (w 0xc8c42a830b06b2 0x221c0e880f30496 0x7fc6cd43239442 0x18e45494d9b8412) (w 0x17441988d9f8ae6 0xd64537823110ce 0xc1442a81bd0326 0x2e8465083230606)) (q (w 0x7446cd825114da 0x3cc07588811b3a 0xc8e32787ae81e7 0x367443381d113ae) (w 0x3144ee885506b2 0x3ac44080f3018e 0x328419140eb94da 0x29b406380c5037a))) (q (q (w 0xcc2079cd9d03a2 0x288418583238572 0x21541ac88670d4e 0x7446cd80eb1112) (w 0x28c31f464f9b3a 0x12432180091443 0x23943e0816b0cde 0x165c2b285730afe)) (q (w 0x8c444185d10baa 0x64c443887f04c6 0xc0c0d882d70366 0x944079864f05f6) (w 0x36740ca81d11b36 0x220a079ca6d05d6 0x744127464f8d52 0x366e0c98ba183ae)))) (q (q (q (w 0xc3c3188457173d 0xebc28084e10eb2 0x175443e85650ae6 0x207c44286ab0ba2) (w 0x474138829710f6 0xcc407e89d70266 0x80c2fb8351066a 0xbec17f88670326)) (q (w 0x3cc42689dd06b6 0x3ac4448a6d0d46 0xfbc33186a081e7 0x105a331c3db06da) (w 0x3664029887907f2 0x5cc3f7826b0472 0x47443d881f0cc6 0xcd407e812f0266))) (q (q (w 0x21f435483511102 0xcb40b540538d56 0xc0c53680c700a6 0x222417d82ff0326) (w 0x1ecc079829701d6 0x14e17f82fb05ae 0x25243f785010aad 0x8c0b9887b103e)) (q (w 0x275c099811d10fe 0x14c17483331942 0x1aac354887d1106 0x221c53680c705d6) (w 0x3ac44483510606 0x14e17d82ff0326 0x10dc30885010ed5 0x1aac3f788cf10fa))))))) (q (q (q (q (q (q (w 0x94443d881f02e6 0x220c19a8133023a 0x17642fd822b0462 0x2224351835100a6) (w 0xbfc0c98a6d01d6 0x23942bf405385f6 0x1cbc12f818a8473 0x172421b83e30c26)) (q (w 0x5cc18c87ef0b8a 0x12c432484570c62 0x19cc3378915096e 0x1e3c3d887a10f82) (w 0x159c2bf877d11ca 0x2fb42c0425f8b2e 0x19bc07b87c111ca 0x97c442863d0c86))) (q (q (w 0x6cc43f85710b2e 0x220417582e9032a 0x221c53680c701e6 0xbfc0c982150606) (w 0x21f41ad884d05f6 0x222435488830d56 0x34540b5425f81d6 0x31c079825f05ae)) (q (w 0x219c1ad884d14da 0x247c3ad405380a6 0x253c1c2887884bf 0xccc07e89d71b32) (w 0x3cc44082b10572 0x14c42a835910ce 0x5d443e81730fde 0x3ce536816d103e)))) (q (q (q (w 0x95412981d71b1d 0xfe61a88c328633 0xc640e881931b1e 0xd6443389dd01e6) (w 0x3ac444805310aa 0x744353830a81e7 0x32b431e45578632 0x1aa413745fb8496)) (q (w 0x275c2fd825302e6 0xc1415c83310f5e 0x63c0c882b1057a 0x29b443d80f30aae) (w 0x21541ac886713ba 0x3ce075888900a6 0x155a182c2b10aad 0x277418283330572))) (q (q (w 0x3cc09980eb1112 0x21541ac886714da 0x7fc524405380a6 0x17dc2e840eb84aa) (w 0x7ec537833481e7 0xc8e1588322860b 0x155e21484371125 0x17ee27f85011061)) (q (w 0x5b43e1846d0279 0xbec0028d950542 0x1dae650899e8cc7 0x36c00480a105d2) (w 0x62426483108f5f 0x36c17481d10f67 0x10f461648318322 0x8a441880830622))))) (q (q (q (q (w 0x92c01681d10322 0x36c17481b30716 0x23e44414229873e 0x20c443841d0892) (w 0x21fc02a8c2d10fa 0x10f647681771012 0x624548855f16e1 0x84c21e80db094e)) (q (w 0x6cc125838b0452 0x46417586a30f5e 0x12b401684a7073e 0x2405082e90146) (w 0x3492114c0db00a6 0x10f625382690ac2 0x221c21e8cf11105 0xbac43f819305fa))) (q (q (w 0x12bc0e881950232 0x28c2568371094e 0x36c05082e90366 0x64413087b2887b) (w 0x4640298251087a 0x129c05082e903a2 0x36c11480090146 0x2405082e90ed6)) (q (w 0x36c3b5422981b6 0x12bc66b8a9e887b 0x1dae43d881f08ae 0x2b123d7c9fd0b01) (w 0x1e0c3ae86e90a0e 0x64a374c87b0f5e 0x12ec130888705fa 0x21f40c48cd70106)))) (q (q (q (w 0xb41c5839d0dd2 0x21fc3b584ab06e2 0x14c404881f10f6 0x4c4020811b01fa) (w 0x115c0e881950452 0xb5c21e81b3152e 0x158c0c4402d81b6 0xb458982510102)) (q (w 0x46c0238053087a 0x2002016c2d70452 0x2032020c82f0976 0x260221ec8a10976) (w 0x8a4023802d04aa 0x8a63538888805b 0x23e2016c02d12c5 0xac417446e9886e))) (q (q (w 0x14c4c083110362 0xb43d7c0db0ed7 0x74412989808f67 0x1ece3d9882f83ae) (w 0x26040d880eb0325 0xc41787b305fa 0xd6442a402d805a 0x2072418c8670f67)) (q (w 0x102a4a4c86d0a02 0x1de42b5494f93d2 0xed42044a6d8d86 0x2dc62388a96953f) (w 0xcba5f6c02d1061 0x2e8418482b10572 0x36c0b48009040e 0x33c65f6805301b2)))))) (q (q (q (q (q (w 0x343654980231a19 0x21e444084271b15 0x21f4441887b103e 0x82407e86af0d5a) (w 0x4740998cc50646 0x33c40b5812f0012 0x3496029830d17da 0xc240eb81d104a5)) (q (w 0x1bda692c0531a4a 0x4bc69280090362 0x1bde5f68cf102d6 0xf6627b8abf07b1) (w 0x4ac678c0d302d5 0x1d0237bcbed0dee 0x220c1da842b0bb6 0x1d06351887b1112))) (q (q (w 0x13741b88ba50eb5 0x34960d882e8974b 0x12ac01283ab01f1 0xeae514816a81f3) (w 0x32c45f64d8b995e 0x119c1b74d9581a6 0x21f466b881e88cf 0x12bc2648d9d90f6)) (q (w 0x2a4c01184570956 0x4cc095811d0012 0xce418880fd025e 0x2fb40e882d70646) (w 0x1bdc4ee80db00a6 0x368e18081929b43 0x1ac44fe87411101 0x21fc43c8d7b0d56)))) (q (q (q (w 0xe1417481330fde 0x241c4857306e2 0x36c4d48c3b025e 0x2407c8ab113ba) (w 0x30ec4b18177025e 0x1bdc4ee80db17da 0x16741d840f99b42 0x1d54477867309c2)) (q (w 0x19fc3b28769110e 0x21fc2808cd70aa2 0x21f440f8879110a 0x2e7c53384af10f6) (w 0x277417586a3094e 0x175c44043b18016 0x1d6418786310ace 0x221443f850109be))) (q (q (w 0x1a8c43d887d103e 0x34ac5848c2f0ae6 0x11d41b5836d090e 0x47400483b108ae) (w 0x258c07e812f0266 0x9c45f68c3b1352 0x277406d8da105d2 0xba207cc0f90dee)) (q (w 0x4bc19680091526 0x36c65880db12c6 0x1d0651781928763 0x2ac637b896313b9) (w 0x12ac25785611b39 0xcb400482e90046 0x3f40978133023a 0xec422b8d951562))))) (q (q (q (q (w 0x2fb44ee80db01f2 0x144445140f98dee 0x21721d8c5fb1046 0x82467645fb8ace) (w 0x2ac610485d68def 0x22125bec64316f9 0xec450b4bed8c7e 0x2886510870c942f)) (q (w 0x37a658c5db1081 0x94a676c4a7168a 0x6a41294d7b836a 0x367600f82529b2b) (w 0x64a115c22b0325 0x36961338da184c6 0x369e1e9812709e5 0x1146228836908a5))) (q (q (w 0x183a229c36d089d 0x12409c4da98b2e 0x36b618786309b57 0x13826d7c3b51075) (w 0x11341b74db1876a 0x36d609484f09b67 0x16e2542c5db1509 0x1a040ef8db78752)) (q (w 0x36e60f785c48d03 0x23ca6ddc4ff1075 0x163a6dec3a9073e 0x16b43114dbf8b62) (w 0x16e46134dc18326 0x37160c681ff1b87 0xb8a6e3c3d30011 0xb9c14e4dc99b2e)))) (q (q (q (w 0x37361b683d69b97 0x373e2f885ab06dd 0x1f826e8c3cd082d 0x31ca48fc567123e) (w 0x16e21adc35b0212 0x12ec4014c73874e 0x18dc05282a09ba7 0x187c1284dd5856e)) (q (w 0x23022dac3a70b6a 0x37541714dd7876a 0x28c2534dd9894e 0x128c1d08b4e9bb7) (w 0x377e2b886409bbb 0xb9c170809d0541 0x1a0c1d08b729bc3 0x12ac1738dd90366))) (q (q (w 0x221c07c86ad01b6 0x12bc404887d0976 0x141c5d184de9bb3 0x26bc4fe887b0b02) (w 0x6cc0d8881f10fe 0x3f41b88457032a 0x12ac25382e702e2 0x222406d802d12c6)) (q (w 0x12bc41b8dd90d56 0x1ecc1ae86a30626 0x1a0a016c3131302 0x24544b6888716e6) (w 0x123424c816b008e 0x28240c9800906d6 0x245625782b5012e 0xac1b483a317a9)))))))) (q (q (q (q (q (q (q (w 0x5b443e891501f6 0x69c0d981b102e6 0x215406382e705c6 0xb44c08053095e) (w 0xb40ba831306b2 0x942016c35d106e 0x75412943598416 0x275c4b1491583b6)) (q (w 0x11c31082509413 0x23dc0c44ba39626 0xa3c1994dd98102 0x159c12f84e29bc7) (w 0x2e2212fc6a3076a 0x37961998335040e 0x379e27c84f1142d 0x37a639a80670d81))) (q (q (w 0x139a263c4c71585 0x151c5ba44e78146 0x2dd606e8d249587 0x2eda581c5451605) (w 0x15245c84bb78a8e 0x2b962a28ae49723 0x349a4abc54712ad 0x15045f44d258006)) (q (w 0xd761ae895697d3 0x35f2266c4cd18c5 0x15045a849578a82 0x288614d8a2096a3) (w 0x3482631c54119dd 0x15043ec4cef800e 0x1dbe2a2876e8fb3 0x1d2331c0030cc5)))) (q (q (q (w 0x18f2690c6bb0da2 0x30a2693c7e50cce 0x1409c4d7d8362 0x159c2bf41398006) (w 0x2e560018b949bd7 0x33ce011858919e5 0x37b644b84290ffd 0x2b8a50ac3b51429)) (q (w 0x2840b54def81a2 0x34407c8df185c6 0x258a6f9c9b90f66 0x6c40048df5808e) (w 0x26046f9825304a2 0x37ce3d983131372 0xb8c00480a5152d 0xe2c2554df781f2))) (q (q (w 0x2cc63518b309bf3 0xba26fdc171103d 0x9b26fec0d10532 0x176c2e24dff92a6) (w 0x47c43d4e019112 0x358c417876a9c07 0x4b400481b101ae 0x26044dc87b30262)) (q (w 0x11c128476b8626 0x26e406d87b2905f 0x2fec2dc4e0582d6 0x109c2064e078b1e) (w 0x1bb438e82f89c13 0x22e42cb88ca85f3 0x121c54d84748ddb 0x6c406d8a970956))))) (q (q (q (q (w 0x18e42b9471d8366 0x173c025820e9c17 0x6c40044e0d8ba2 0x140461e4e0f9ac6) (w 0xf3c43d8109187b 0x37bc0b7881f1c1e 0x21e43d9802d0d46 0x99413081931372)) (q (w 0x37be1d78df311ea 0x1eba708c2db04a9 0x1ebe4dc87b30626 0x21e420b80f91bdd) (w 0x10dc21389b90fde 0xf345244def883a 0x384e004813d0362 0x9bc0c886af0621))) (q (q (w 0x28417182e903a2 0x5ac0ba81711c26 0x21e443e84171482 0x1ecc18987ef0856) (w 0x107430288f51be6 0x5dc43e4e139bde 0x384e6f78e131c2b 0x10ac43c8b1312c5)) (q (w 0x1ecc43e81770fde 0x37be7098def083a 0x384e3fa842b1119 0xb826f7cdef1371) (w 0xd143934e178516 0x17446b686029c33 0x22d42cb88c89c37 0x95c01688f09193)))) (q (q (q (w 0x3aa478cdef1be6 0x1ecc18980090362 0x26146ff4e1d91ea 0x1fbc01686a30f56) (w 0xbf40c988f504c2 0x37fe6f981d70f66 0x22042ea804902d5 0x95c35388891556)) (q (w 0x89470e82311bde 0x75c3d982fd0326 0x38446ff89b91be6 0xbf40c9822511ea) (w 0x37fe6f981d70f66 0x5ac08c86af1a25 0x64c1308dff01a2 0x1ecc0eb888705fa))) (q (q (w 0x344e4dc88f51be6 0x37c2608c0d11821 0x2fe26f8ce0f1482 0x62450e802b09a2) (w 0x2c4c08d85630102 0x36c17189631ab2 0x37c40018df514e2 0x23d46f987b310f2)) (q (w 0x9b26ffc9b90c0a 0x46c22b881f19ae 0x258c6fb8a9701fa 0xb406d82e70362) (w 0x100c4dc88f50f66 0x37fe43d85771bfe 0x37fc43f80db1a45 0x37fe4dc88f50f66)))))) (q (q (q (q (q (w 0x5aa708c1311abd 0x244d78e1d81a2 0x387c0028e0e9c3f 0x387c09889629c3f) (w 0x26e447a87b31bfe 0x138a689cd13110e 0x220422b8dff876a 0x9bc11885d5095a)) (q (w 0x21f420d817710f2 0x21ec70785550092 0x5ac07e876b1822 0x23944c28a0106e2) (w 0x184c3d087ab0eaa 0x6540d3824b0b2e 0x1a8c69182e710fe 0x37cc12b87b3005a))) (q (q (w 0x26e46f7860511ea 0x21fa3b5cd130cd2 0xac42cb82e90366 0x14c0eb831111e2) (w 0x37cc3d9876b05d6 0x1dae689866911ea 0x1daa3d5c6ab10f9 0x1dae4dc87b301b6)) (q (w 0xbf417487af0d6d 0x64c3d98d630562 0x1dac441826704c6 0x172235bcdf311ea) (w 0x37d412a47af876a 0x23d43d981b30d6e 0x21ec5ac881e91e3 0x2443e812d0232)))) (q (q (q (w 0xebc024841d088a 0x1dac441841b0832 0x3ea608ce0501fa 0xad408d81891bb2) (w 0x3e406d82e31be2 0x11141ce843b0056 0x98c0c982690f66 0x23d43b5888304ce)) (q (w 0xae6088e051be6 0xb8a222c6a31879 0x11143eb4c1181f2 0x4b408c887b103e) (w 0x2c4c20b8009075e 0x220c01688790056 0xae70280fd0ed6 0x622016c6a91111))) (q (q (w 0x37dc3d94c3d8d62 0x344e015840311e2 0xa3417180531879 0x98c0c982690f66) (w 0x23d43b5888304ce 0xdac1c5476b9be6 0x23d43d984750e3a 0x46c12a876b152e)) (q (w 0x344c00380470262 0x100c70288f111ea 0xae70281690056 0x1ada38ec4ff1111) (w 0x1ecc01580030362 0x4ea015c9b911ea 0x26c06f46b78136 0x1ece1f886008ed7))))) (q (q (q (q (w 0x23c60af83b513e5 0xcca47ac1210665 0xbdc48d47758eea 0x26e606782e285ef) (w 0x1c524f9c2971b2d 0xa240c94c3d8a56 0x358e24586649a27 0x4ea6ecc64510c5)) (q (w 0x37be67c83350092 0xcca6f9c5970cdd 0x19026c8c1351b22 0x11b431d4df58146) (w 0x38162368b449bef 0x3fe08080ff0d81 0x13ca080c0b50d81 0x2c4c19c4e1f8252))) (q (q (w 0x388e1e98b849c43 0x3896689834f0669 0x15ca713c26904a1 0x389419c4e2993f6) (w 0xd2c144832e9c4b 0x306c00f82e29c57 0x344c1714e2d852e 0x2ca2717c01f035a)) (q (w 0xe7c54a46a38d46 0x2aaa54ac4a7095a 0x141c4cc4e318856 0x38ce1c485909333) (w 0xa243324e358ae2 0x4947154665852e 0x38de53783309c57 0xd5a60ec34d1839)))) (q (q (q (w 0x1ec43164e398512 0x386c11885d09c77 0x38fe1d784f69c7b 0xb82720c0d505c5) (w 0x12c20b4e438366 0xb9c0d78d129c8b 0x1f4c3934e4785c6 0x137c5be868e8fa7)) (q (w 0x241c3ae87d116fb 0x165c2bf4e498fc6 0x393606e82e69c97 0x366a727c27d05a1) (w 0xbf46d14d9b8646 0x39461a683329b47 0x103a5b4cb690ed9 0x2aa2729c7e30e92))) (q (q (w 0xc9272ac0470096 0x13b407e84570e46 0x2502391c02b09e6 0x7ec67c494180c6) (w 0x223c0ce88569caf 0x3966081882290af 0x226272dc16306ba 0x396272ec88d076a)) (q (w 0x2c42534e598226 0x21b466588069cbf 0xac6a34ccb8302 0x424089881a9a8f) (w 0x398e082881c9cc3 0x20460ce80b71021 0x351a732c4bb0a9d 0x6744bc4e67833a))))))) (q (q (q (q (q (q (w 0x21bc41a80b700c2 0x102a734c8070fda 0x1a92384c2450e12 0x11b46834d459a8a) (w 0xe841d488cc9a0f 0x241e78ddc9cd7 0x233431f8585013a 0x31c424a87cf1c0a)) (q (w 0x341c5548e6b06de 0x377623684f1157e 0x310a735c02b0fc1 0xac3904e6d8206) (w 0x175c70583388e43 0x382e5c28137041a 0x2b7a079c20301e5 0x31f423983390b9a))) (q (q (w 0x19dc3b64c7d826a 0x12444b24e6f93e6 0x11b454989429ce3 0x174430b8e3c9ce7) (w 0xa646b382e29ceb 0x359e5c48d669cef 0x25e21ffc3ff0c05 0x1cc0b24e7980e6)) (q (w 0x39f61b188369cf7 0x36e273fc8cf1105 0xa5c31f4e818bb6 0x3a1604e84a69d07) (w 0x6445694e87814a 0x3a2621587be95a7 0x1cba4c7c98f09c1 0x10b4609472f8a12)))) (q (q (q (w 0x85610a8e1a9827 0x3a2e28685090e69 0x2c12746c3d30bad 0x306c6938cab041a) (w 0x1db414b8adf128e 0x12dc5934e8f93e6 0x1cbe286872e964f 0x2d9a748c7770ad5)) (q (w 0x16b46744e93836a 0x378e0908de29d2b 0x1b0a0d1c0130345 0x24547034e9783ce) (w 0xbbc3614e998b1e 0x3a762f38e9b85e2 0x2271bc2071c6d 0x14044e74e9f8242))) (q (q (w 0x3a8e3c885c49d43 0x339a752c4ff0aa5 0x1cec1bc4ea7879a 0x12c425b8c6686f3) (w 0x382e1e98e0a9d53 0x32aa755c1b104a5 0xf3c20b4ead879e 0x3ac608786b49d5f)) (q (w 0x36fa759c02b120d 0x3a8c7354dbf8356 0xf0c2ea4eb58bb6 0xf1c2ea4eb78be2) (w 0x10a44e74eb98be2 0x1a442df84e09d77 0x27144f68b7c9d7b 0x3a9621b8ea496fb))))) (q (q (q (q (w 0x1cb275fc0bb0d69 0x1214043800d072a 0x154c34783e90066 0x5140b181610aa2) (w 0x1b244c287d1028e 0xc7c39289170dc2 0xac1a281030a22 0x13fc4c440338a86)) (q (w 0x21e2a1802b0226 0x2a20a2c5011949 0x9f439040a98906 0x12160158ae887d3) (w 0x1b8646b8d41082d 0xb3a48bc02b1d41 0xb526a0c2f1032e 0x3ac2750c24902ba))) (q (q (w 0x65c35e8eb18216 0x29d475083430336 0x1c6c4de8b3d063a 0x66e01586a50d96) (w 0x3afa760c2f11469 0x15b42bf4ebf8172 0x3b1625b854e9d87 0x29e601581ef14f1)) (q (w 0x3b1e35e86f10ad1 0x62c2b486490c59 0x19c35f4ec98eee 0x11c6874ecb80da) (w 0x7fc2ea4ecd8bae 0xd9c3a984be9d9f 0x89411885d486cf 0x1d4e2258db2897f)))) (q (q (q (w 0x10226d9c1ef0639 0x1cd41df83730846 0x6cc12943738e7e 0x2d860ef8b60877f) (w 0x17b25f0c28d17c1 0x1e3c2e4479d8f3a 0xb82768c5671666 0xd72769c2b30572)) (q (w 0xa646204ed580e6 0x3b5e0d38de09883 0xa1a6bacd751111 0x13fc45042878f9a) (w 0xd3c0c947cd9196 0x81c6054ed98696 0xce411383569817 0x1b6c08b4edb8666))) (q (q (w 0x94c4264edd8d76 0x95c0ca823f1dbf 0xa1e04882869dc3 0x2c5a771cd050d49) (w 0x10c0ac4ee5895e 0x17e62fc85d49dcf 0x17e2774c1951285 0x389c44145f98406)) (q (w 0x21346c289049dd7 0x109c3fd4eed906e 0x2b722abc5570fe2 0x16c42c847f1820a) (w 0x3bbe0a5833295bb 0x12543324ef182aa 0x13fc214888a9de7 0x94277ac5510aaa)))))) (q (q (q (q (q (w 0x3be60fd8ef784c2 0x35e2546ca8d1011 0x69c1294efb8406 0x173a77fc2651dfb) (w 0x1b46f44c5598aa 0x33ec22e847707be 0xe5437584df09c2 0x273c3528ae913da)) (q (w 0x117608285011666 0x20a211cc2390ec9 0x1fc245ec8bd08ba 0x1dd419847f18a02) (w 0x37a61e985d48eeb 0x3c0643c80650fdd 0x1fca781c77f10f5 0x2122782c7ff09fe))) (q (q (w 0x10a43bf4dbb9b76 0x3aee75d87ee9e0f 0x142e287850b0e69 0x3782287c2710e41) (w 0x7bc3ea4de1835e 0x3c2e086872c9e13 0x882786c6c919f5 0x886345868f07ce)) (q (w 0x273c4f683df09c1 0x4ea787c4fd1666 0x3942788c003000a 0x64a789c1931a26) (w 0x1bc476142b7856e 0xbec14689b89d87 0x3c5e14a88f49e2b 0x45278cc1d10b1d)))) (q (q (q (w 0x24c08ac6bb0db6 0x3c6e0588b428db7 0x3b12185c1d70615 0x13fc45c4ec58846) (w 0x3c7e1a581929e3b 0x3c8644885db1125 0x2272791c4fb0e69 0x2c8a792c8c109fe)) (q (w 0x207a61cc3711872 0x17d462a497f92fe 0x28c1994c5586de 0x13d622b84f49e4f) (w 0x5743608f0f0e69 0x2daa794c06700da 0x140440f4b6b83de 0x2c0e2808b029e57))) (q (q (w 0x138a796c1370671 0x64a1ddc1110776 0x6746f54f2f844a 0x136e26d86309e63) (w 0x2122799c1b91c0d 0x26e279ac87706ba 0x21ca5fcc0cf17f2 0x17643814d3b9a76)) (q (w 0x12ec44a470383ca 0x168c0d24f379016 0x168e12e8613048e 0x1f9a79cc4bb10e9) (w 0x3cdc21487fd0976 0x3bb23f3c5510aa6 0x5bc3f74f3b8162 0x206425d88ca9e7b))))) (q (q (q (q (w 0x201e79c88069e7f 0x15542a884ff1bd9 0x1f9c27f8f3e9e73 0x109c40a4f419e72) (w 0x152c2a885531e6e 0x3d0e7908896902b 0x3c8644b8f210d21 0x194a62bc3cd18ad)) (q (w 0x10cc1f288ef0902 0x2ba43ef85971246 0x15bc74744819222 0x12b40118a968ca7) (w 0x33645bf4e8f85ce 0x3d1e50d85d49e8b 0x3c14451843d1de9 0x228a3f3c7e71e82))) (q (q (w 0x162c2564f359e6a 0x21dc08988a29e83 0x201c58380409e93 0x3d2e64b84aa8083) (w 0x1fb27a6c3f50a65 0x58403087f30226 0xdb42694f4f82ca 0x3d4e09384ee9ea3)) (q (w 0x3d564638ae71185 0x3d2a631c07318c5 0xf4420d4f4b8706 0x3d6663984189eaf) (w 0x2e2c60a8ead1339 0x314464b892b18e6 0x3782495ce070706 0x109c47d4c15831e)))) (q (q (q (w 0x37867aa88c491f7 0x253e3b28429129d 0x175a756c3830955 0xe7c2694f55841a) (w 0x24227adc4a7095a 0xe0c4984f5d8b2e 0x25264a4886a9ebf 0x3d8640e810510d5)) (q (w 0x168a571c0c115c5 0x1e9c6b845a38026 0x165c52e4f6384ba 0x3d962ed8da894bb) (w 0x91c087810b0b45 0x97421b890502c6 0x168e3f186c900c2 0x168a784c3451e11))) (q (q (w 0x1a943d089bd14ba 0x97464d45a3920e 0x2c1c58088229937 0x29de0f78a769047) (w 0x176c3ee4f67875e 0x6bc0ed858e9ed3 0x25c64b882449ed7 0x227a3d3c7a714b9)) (q (w 0x332c43a4f6d9506 0x3dc60988d069edf 0xffa7b9c7650fcd 0x36c6084237846e) (w 0x304611d8e7e87ff 0x26fa6f1c34b1bc5 0xac18f4e7f84c2 0xc860158320863f)))))))))) (q (q (q (q (q (w 0xc72192c02b0649 0xac39b431d8056 0x256601589588e6f 0x51254fc545153d) (w 0x150c58341458a7e 0xeee2a383ba9eeb 0x310a2a3c09d11d5 0x152473c48eb86c2)) (q (w 0x2da61448b689887 0x2c9a736c3611cd9 0xa6c63e4b278a82 0x359e0028d6698fb) (w 0x396a73cc53f1d49 0xac4c74e5b8056 0x26ee1af89ba931f 0x262259ec02b1679))) (q (q (w 0x14fc3f845438a86 0x15262a48d728fe3 0x189a3eac02b0fa9 0x151472946278056) (w 0x35ce1b18ea09313 0x393a22ec53f08b9 0xd7c6a0453f8056 0x393e2a08ec49a83)) (q (w 0x36ca6d8c5451b61 0xac5b54db38056 0x15261b1854896d7 0xdca2a2c5451281) (w 0xdac22943738a82 0x4cc6868a0888a7 0x24040a2454181b6 0x3436365831e9283)))) (q (q (q (w 0x2962729c5db114d 0xa646d54ea186e2 0x3a9632084f109da 0x3b164848ae70dd9) (w 0x22ac4578a170fa5 0x115c6da4f77915a 0x25a44b38a6c9ef3 0x386a4b4c5db1d02)) (q (w 0x69c4ec4a6d846a 0x3dee14a800893b3 0xa0a7bec1b31c0d 0x3b1446442838002) (w 0x319a464cde11212 0x160a484c57f002e 0x10741b88aab0ef6 0x23c23bdc4170836))) (q (q (w 0xdc45d648f1820a 0x1cee39d8376975b 0x2d3a6f0c5671181 0x3b162368ac70e2a) (w 0x24aa76bc18f1dad 0x31446988f4b03aa 0xd14081831e9257 0x2fc65f8836e9e97)) (q (w 0x38625dac4af1769 0x2fcc7524e198a0e 0x7bc59e4bf388da 0xdc40ca8a009d4b) (w 0x18c454485829eff 0x129c255845706e2 0x3e060848db09513 0x24da7c1c2951c81))))) (q (q (q (q (w 0x26c6f24f8586e2 0xf447a38c649f0f 0x3e262b38a889e8f 0x3d6a7c5c2991c81) (w 0xa6406a863f0922 0x2752248c47118f2 0x13c0c14f5b81aa 0x74c0dd4f8d8106)) (q (w 0x3e3e6c282488377 0x349a7c8c34f065d 0x2c942b88f9396d2 0x24844d44f95852e) (w 0x10dc3f74921852e 0x3e6659584f29f2f 0x3e6e14a80d5133d 0x175420b82311435))) (q (q (w 0x3e7610583d104a2 0x27827cfc4950c7d 0x1f1461d4fa1818e 0x267a7d1c0c11426) (w 0x191406784a71832 0x30662578889110a 0x339a7c4c0cf1f11 0x30a27d2c3cd174e)) (q (w 0x31827d3c2e9014a 0x152c3594fa9824e 0x36c0b589fe9f57 0x344a7d6c9ff13ae) (w 0x379419c835114e2 0x2e3c12a4faf840e 0x1a8c2b3876511ca 0x21ec2eb85011102)))) (q (q (w 0x49409b8049103e 0x2e3e2cb82071f5e 0x69c17081d704a5 0x26c72883391b1e) (w 0x2e3e5c780091712 0x3ebe19a83511e25 0x1d9425688e511b1 0x220435184570ace)) (q (w 0x21ec2eb850119ae 0x49409b8049103e 0x81c5388faf01fa 0x106443c48d98b2e) (w 0x23e41b8841d084e 0xb8c0ca82eb1226 0x236400482951876 0x23664048597171e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,109962371203209),(21,516155),(22,1974396),(25,4612122900030191558685),(32,47524931347453296399949773378207080470),(41,12416393279),(67,37782510941179011878084630),(84,10183021592041931055122),(95,120407194804371),(117,837765749569536138),(121,1139539913509134509),(124,12416442431),(127,1841989291971141638),(128,15089576277628300705802),(138,17530531315172179787726854),(156,837756402579759239),(162,12765583798204147130397),(171,121508719665298),(192,95),(197,222104838832168),(204,13208413748962376736809),(205,309513421755069538678564274207),(209,10847144907794660253719),(210,30829600828698431366184966),(221,1035923583015133318),(236,932342440987377799),(238,1139531116342476954),(254,8523206506205483950226),(266,9298240006267967193133),(272,7707625169460437423097580949741640),(273,128452353101016640017219596),(276,2039932),(277,130304208887976),(283,138554573168781),(284,1589827849979445286),(303,19109822912278910582534009236425588762),(309,131953275027600),(310,2039904),(321,17531416866987303042629638),(323,34456525915544701768908806),(347,134702188298408),(379,299606879753503323454850826265),(380,2103172047373022330904),(386,102816082665626),(389,1116994424628740273),(390,136351858475160),(391,3449203),(396,842274847224881318),(398,1414163272303001642),(399,1414163272303001626),(400,1414163272302936090),(401,102816753819818),(402,1414162721943142426),(426,1094503917571063974),(428,129204428857483),(429,28413151371721600143843357),(430,1288079525166702606),(435,4427619444241717592088),(441,67797402372312750923445173886997069834),(444,1837524727892598790),(446,132505044328583),(469,87421510303878),(472,1135026963334570077),(477,12765628834200420605963),(478,32039633624114613744893962),(479,127005875372207),(492,8634062630277010899082),(500,4243174508307478405146),(508,76473487157030168680571050),(511,100617260621887),(542,9150566928848098377817),(543,123709286916303),(546,29319808829433625991946266),(552,1080987069898670224),(553,1008923428546789520),(558,34760196392132542531362845),(563,116012168577171),(576,2515318406800869481697668827381822),(578,436900847076180027),(584,9150679558426973110419),(587,2941263),(589,14564352207),(607,129206173704365),(611,123709890978009),(614,1121529362753642697),(621,111829881506892948152139803),(627,133055739748507),(634,990912328102002771),(645,1837521980522823709),(647,806196014372839450),(650,37480131907821365445066780),(667,1135030266232520860),(668,3023201),(671,11437499272096421175318),(672,73146911993219184143327378),(673,29319845686886377174810646),(674,3357663239874520801297),(675,103366643605651),(676,43433863667734),(683,1080977169931051089),(720,37783396483989687744757812),(721,20106865588720844882214712150138806289),(723,891425031574052344718489616454),(724,8338468814851498491950),(730,8597218681173656813736),(756,990912328102273183),(757,61147003124512628533347499552801423432),(764,1058458625931436205),(765,8486321992267675230262),(766,8892375592454766067885),(787,7708172398800109287982643586490397),(807,2072688),(809,76171477315286115515064503),(810,921139219441970303187357958226),(811,9335174031210079281335),(817,460569614185615187195867635847),(818,9298262511619103187123),(832,131957033476281),(841,9150688574425945243852),(847,136355885326525),(849,12987052816778924646425),(850,28991799358),(858,213856219643910),(859,8043492070650799120522),(860,216055242899462),(861,218254266155014),(862,213308745809960),(863,222652312666118),(864,224851335921670),(865,224853617901608),(866,129204361674891),(867,3481969),(868,3514655),(869,3547451),(870,123709890977992),(871,3186959),(875,3350807),(876,3547417),(877,25087350714439489479065606),(878,3350811),(880,8855446083207043825808),(881,3383583),(884,299615645461932319828600889361),(885,3547423),(886,9298276032309361516649),(887,220455571390504),(888,3187043),(889,3187015),(890,990912328437547147),(891,71032730812578761746538634),(892,3350823),(893,3186987),(895,3350827),(896,218258695880776),(897,586835264369383258416033947662),(898,1914089222441615402),(899,3468267134875634810894),(900,1906744597028558015456429025345550),(901,279805883901564223847603159054),(902,1094478076094660755),(904,2892087),(906,15101272268),(909,3547447),(910,138544975421531),(911,123703447691379),(912,423371354281492506),(913,544759813427198308464242081834),(915,14020088512500852293692),(916,136355885244595),(917,3285347),(918,3099395317538511470598),(919,1824026575072108616),(920,3394610777814538117142),(921,1090000867430719627),(922,224306009833544),(923,11585118278274758623261),(925,1837511533753065478),(926,1103511116020621519),(928,842274846687953050),(931,3481935),(932,3514703),(934,3187027),(937,132505379938449),(938,3383643),(939,2842911),(942,3514715),(944,4169401061505166336062),(945,1950108670390165526),(949,6715326496793754263686),(950,1099011914909311159),(951,3948017612972844769342),(953,36573880323514957748928556),(954,8633923006042299809964),(957,4198958953514868380447751885160486),(959,4612122917624391122975),(960,3481959),(966,3383659),(967,3416427),(968,3481963),(973,1058466873409667279),(974,37480832969660159670714408),(975,1035943925054292115),(978,101716973535290),(979,299615645461932319829003722769),(980,1053958323832209555),(981,2072672),(983,13355924648408021327914),(984,3416435),(985,1135037413930393772),(987,3039585),(990,13892198471),(991,37783101309054662612598832),(993,115461137359001),(994,1035929630799093894),(995,3449191),(998,9298276025712023183453),(999,133605831188693),(1001,37783396492988639789695036),(1002,423371354281426970),(1003,1974368),(1004,4169401060405654708286),(1005,118761350283287),(1006,4612208495364099768382),(1007,28186492990),(1008,28454928446),(1009,28723363902),(1010,133605831123122),(1011,7140032177226632345236223594078302),(1016,29319808829427026774695958),(1026,74960116147105199498666038),(1027,9150422813660022513722),(1032,69518842685763405895426071),(1034,871584749913088801011032375388),(1041,86446239585475346231975958),(1047,96768768565387),(1048,12483739711),(1061,6715398548333900587023),(1063,8264925050529462878257),(1067,8486430115490425069607),(1118,40213893342610292016569539368503861279),(1124,41875712504042078660083253263066447928),(1126,133605361385670),(1127,95667176218673),(1128,8377169990560844665221493656510538),(1129,14832836817),(1130,1139545412208287850),(1131,13893189833),(1132,1551054617717079500810626679497834126521477913404435529791),(1133,84122774159498),(1134,36574286156395327020269648),(1135,12215107647),(1136,111227595520068409375907920),(1137,91276186993368266130579473),(1138,3383655),(1139,9150621011627119288416),(1140,9150621011629736509529),(1141,10551960978765486702617),(1142,129206509478033),(1143,3449209),(1144,2170450587824128617940059114618894),(1145,1094503917638443206),(1146,846779546229514387),(1147,14564294809),(1148,299615645461932319830211756057),(1149,2292152473993263865398585815384078),(1150,13872496542763753201752),(1151,2892063),(1152,23287545918),(1153,423372451913875478),(1154,423372451913842702),(1155,27716730942),(1156,7261360160768925166130698052501575),(1157,3088695),(1158,8966176068551625236614),(1159,23690199102),(1160,436900846807679038),(1161,36573843430029008950460454),(1162,15637799081),(1163,3579091738697774096413),(1164,2892091),(1165,3099395317540793450536),(1166,4464634535077439062072),(1167,34760565381074805980643366),(1168,73450729886136376067539078),(1169,36574286196931022201487422),(1170,15503843478),(1171,1058466873409683663),(1172,100617260548153),(1173,9150675063626660593871),(1174,133605428519114),(1175,747680009636225049),(1176,119311240388806),(1177,128658296430691),(1178,11745411115),(1179,13208413754460270772294),(1180,36574175471425634928410672),(1181,127008089776263),(1182,116562259992721),(1183,954876934080757899),(1184,29319919523413265111015453),(1185,129205167055014),(1186,91277699689437103546294314),(1187,1094477526137757846),(1188,8265123232005697019962),(1189,1094478076094898346),(1190,2482463),(1191,106691282672723124969152526),(1192,108205613165563492789141574),(1193,12987016787982040104977),(1194,954876934013632657),(1195,12322934001327489499150),(1196,11142315338119512449038),(1197,1044962120431952007),(1198,1094477525801844870),(1199,981898531575742554),(1200,123708951281809),(1201,12282224794),(1202,1135043461982617785),(1203,14020088512500382261301),(1204,4237642543515028428393852329292736487647207468),(1205,14027399318),(1206,132502896615594),(1207,132506923163821),(1208,232751467506954641783671439374),(1209,10551974489564368805902),(1210,10536878104),(1211,121504357154906),(1212,28411527860064937010446350),(1213,10268442652),(1214,1044962122311065775),(1215,103912170799132),(1216,12483674175),(1217,1139513522008596634),(1218,3514721),(1219,3449143),(1220,3357663246472329019406),(1221,85770296074299),(1222,2892123),(1223,232760536037143348928926007322),(1224,3416379),(1225,2580767),(1226,842259452384133254),(1227,102814874558598),(1228,2535581007247460636867288379924506),(1229,1013431426891784399),(1230,127007553347786),(1231,8486326530506415587462),(1232,1139531116141191322),(1233,3481903),(1234,11437814525719537303574),(1235,1135043461982617789),(1236,1094477526070509718),(1237,1094477526070542490),(1238,986375739971616902),(1239,120407194820742),(1240,101716906573991),(1241,10588710351726105116694),(1242,10588710352276196474902),(1243,133605361385622),(1244,101167352135833),(1245,3800452647788931833870),(1246,3547439),(1247,96768768712843),(1248,1040432131183337622),(1249,139103053766856),(1250,3416445),(1251,1121496924475826326),(1252,213310893555784),(1253,116012369920151),(1254,103366643826827),(1255,436900847076114494),(1256,120409073901718),(1257,842269349062525062),(1258,120411019985043),(1259,102815008776326),(1260,8670811988390934077609),(1261,102815008735371),(1262,12215238719),(1263,1062978718233223343),(1264,102815008735366),(1265,98416693690502),(1266,1139547611231699122),(1267,1094504467595583658),(1268,3383631),(1269,2892111),(1270,3416411),(1271,1094503917571162290),(1272,108203104070562660382826534),(1273,76171477315281164759933111),(1274,1085494517078286505),(1275,990912328639307915),(1276,1044962120432017583),(1277,127005875364010),(1278,15100354663),(1279,11678236735),(1280,13208413754460270542886),(1281,8633787858466026315806),(1282,8929278060856559296542),(1283,8634085096041432768608),(1284,102816619421830),(1285,8265123215508995563547),(1286,102816149790859),(1287,14295441555),(1288,842274297670189203),(1289,842274297670213779),(1290,309517654766501283884396142621),(1291,1135030266030686301),(1292,129206173802669),(1293,1135039063399211180),(1294,1080987070167130256),(1295,127007553347719),(1296,1099011912359174291),(1297,932336392398241927),(1298,8486484158686758821927),(1299,1139539913039519898),(1300,87421308977286),(1301,10671546506),(1302,13893156945),(1303,102816753819802),(1304,8633918497494601515146),(1305,112163474841735),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,13872496542762679066649),(1309,9298275992726473170974),(1310,91277847263391892178780174),(1311,1612380482732572742),(1312,100615985488010),(1313,37783101309053563100954672),(1314,114363102060679),(1315,13651153631026661179442),(1316,1053944579131490442),(1317,990912328639144095),(1318,132505379938511),(1319,85222285721734),(1320,13208332681418425950255),(1321,3121467),(1322,14020088509751603503133),(1323,129207784136843),(1324,129207314800838),(1325,995398333932740762),(1326,111225640025575111036100625),(1327,1139543212648317098),(1328,109413219557511),(1329,129205167063215),(1330,1139531116342493384),(1331,115462613680263),(1332,120410080764051),(1333,990912328639144083),(1334,76171182140359338062487722),(1335,12685009069),(1336,11745444009),(1337,945869731268804746),(1338,11585118260682304167978),(1339,109412029908202683451793455),(1340,3948026603128125538351),(1341,4206235996809310306322),(1342,1693488158186602552),(1343,1058466323049865370),(1344,11437733460926311882774),(1345,14020088508102268911676),(1346,37783101309060161110409278),(1347,1094498968963555482),(1348,916183835901854593781913673826),(1349,15101190342),(1350,136349642858551),(1351,91819892490375),(1352,1013425378772484246),(1353,14094229639),(1354,121510129402006),(1355,1035943376841785478),(1356,1058466322915647686),(1357,120408805466246),(1358,986404330495271062),(1359,12322906976431257542726),(1360,116008879734918),(1361,14094508182),(1362,118761148981398),(1363,123708951306390),(1364,133605361270938),(1365,13577366650333239574576),(1366,121510129442966),(1367,132505044336841),(1368,1058470170803527855),(1369,15101190346),(1370,15503843530),(1371,123709286916174),(1372,1058469622188712090),(1373,113813010833543),(1374,118758464209031),(1375,120410617782426),(1376,14698143891),(1377,12765561280205473407007),(1378,1843324),(1379,1058469622188753101),(1380,10335993886),(1381,995408229403074696),(1382,1080963428250878096),(1383,15101116566),(1384,1040451924539949206),(1385,136351858401432),(1386,100615448576138),(1387,102261762416683),(1388,121510196502728),(1389,12282159242),(1390,1121523314097201318),(1391,1094498968359362743),(1392,133056142303399),(1393,828762948898070675),(1394,104576695564619044209549341),(1395,37783396492988639521259576),(1396,436900847076180030),(1397,3468402267056396288026),(1398,896342341883292443312474710090),(1399,4612122917624525439038),(1400,127007620407462),(1401,1099011915513651410),(1402,136904298872982),(1403,8634067138824709456076),(1404,264947581558443103177536692253),(1405,1135037413930541228),(1406,7505387856700126030729720984199195),(1407,13356005721448725102666),(1408,1288079525166702614),(1409,104576031436796394391986205),(1410,134702725243050),(1411,10551960980964509982742),(1412,7785453852792479875210),(1413,127007687565462),(1414,12765709902292852490266),(1415,9335146991469098057834),(1416,1013413832088191132),(1417,114363102093451),(1418,29319919527921814285729866),(1419,3579082731499056414746),(1420,32039412254177976394006534),(1421,1139539913509396685),(1422,1139539913509298381),(1423,13577312604388663763017),(1424,3468343704314898989073),(1425,13577312604388730871887),(1426,8966176068551893532811),(1427,1585333595798102089),(1428,12987052816779059101721),(1429,995348850271780926),(1430,1035925232752582790),(1431,3468397747512306556950),(1432,37783211944479808920453149),(1433,27918057534),(1434,4612122919274195435549),(1435,69519986937908556828139654),(1436,563003285842886718),(1437,56221766037669437796352171),(1438,423370803921633306),(1439,1058459725509836934),(1440,1094503917638443174),(1441,3468267139824309649430),(1442,14497235079),(1443,113813010128967),(1444,13893189767),(1445,186368428949510),(1446,132506252337354),(1447,1035946675645563080),(1448,1585329197751697487),(1449,14093590599),(1450,623996742240588306150480822446),(1451,8486331036855090659496),(1452,29319808793404828972982298),(1453,13208891140419489685574),(1454,824256049930616982),(1455,950360688727310483),(1456,1040455771153162409),(1457,1121523315976364201),(1458,1121529913046130869),(1459,1040455772629418119),(1460,8966135536155247419546),(1461,94904624852840169098043423),(1462,118761349890119),(1463,977334451762331710),(1464,8966153560996902494342),(1465,1080992019110232231),(1466,100617260753031),(1467,74961665934849711505924247),(1468,1058466873409683661),(1469,8670983144970466771151),(1470,8458366497383650343857979038072858),(1471,9298276039463033012434),(1472,9187514500330804592840),(1473,29319919527915216276021265),(1474,986403780672577675),(1475,8707921672962785788108),(1476,98416425255046),(1477,127008090243279),(1478,972892980246560902),(1480,10551893428619366842385),(1481,896316943107276935),(1482,981886983818403975),(1483,1094475876803010707),(1484,69823546702492462948204682),(1485,120960977158227),(1486,120960976576539),(1487,127007687368839),(1488,101716571013289),(1489,1085481321395085451),(1490,492728548786953075409384194062),(1491,9298240006267967611082),(1492,76171292834334579537576138),(1493,9298240006267967471818),(1494,14496096279),(1495,37783101318056363772248104),(1496,111225787599529900205940815),(1497,76171182131347190535807180),(1498,10067058771),(1499,12765709898993713274909),(1500,3039579),(1501,14094090311),(1502,827042477460491789297842208840),(1503,931039717331005828323848421448),(1504,118761349963929),(1505,139103053611165),(1506,1666456664415027250),(1507,12766097270135124099163),(1508,113652604392412726822567977),(1509,114852565094406983399596124),(1510,1089990971088339142),(1511,1094507216374653129),(1512,136904701657289),(1513,4169401061505434771518),(1514,112163474890905),(1515,76171477315286115515269330),(1516,1094504467595583690),(1517,139104530219221),(1518,118760544854169),(1519,127558852616358),(1520,1139544311555612853),(1521,12322848430735546228806),(1522,1085496717980950733),(1523,6775141880085588885621298107613254),(1524,1585329197751664719),(1525,120410684342406),(1526,134154512908402),(1527,1630361895557636173),(1528,1040450275407184076),(1529,5111781311830288951751681628160156),(1530,1058466873409224843),(1531,1058466873409495179),(1532,65289816507440175504367752),(1533,127008761258150),(1534,12987070831177568550941),(1535,73450951463264434129682638),(1536,127008089751687),(1537,73146911988722182323912850),(1538,8929066404872709161106),(1539,11437787504121840328726),(1540,1139544311555645621),(1541,846779546028187787),(1542,1058449279075721355),(1543,10268893322),(1544,131951059410991),(1545,13577366650333038387277),(1546,8929264565456276480169),(1547,14496194583),(1548,61481906571504978343791846908503203929),(1549,1094477526137757862),(1550,139100906021032),(1551,121510733349021),(1552,127008089825415),(1553,118760544657543),(1554,118760745910407),(1555,8560329705972183711912),(1556,8929061901822569136274),(1557,1085496717980852429),(1558,16711885004),(1559,127008090022023),(1560,1094495670428213395),(1561,8929070911221921120426),(1562,17531343052985563827470346),(1563,4280162592940142247998),(1564,911193692718559914615343013959),(1565,842273746773524627),(1566,123709890961565),(1567,8966176069101918019757),(1568,1094498968963309715),(1569,2914801762269296582678),(1570,130306826453197),(1571,986403230916870298),(1572,1094478076094898330),(1573,1121529911972421813),(1574,73450729886136926427529384),(1575,1121529913650503881),(1576,127558852821199),(1577,1058466323519676623),(1578,9335110971468507898056),(1579,71032730817082911062605962),(1580,13208765036330985783399),(1581,117108257144966),(1582,13960339591),(1583,15503851727),(1584,986399382491603098),(1585,34155733468823776722804767),(1586,129206576603275),(1587,3099404326940413845510),(1588,8265136760399987286172),(1589,9187577554573945405591),(1590,13960339531),(1591,36272091640008665385730100),(1592,121510599155912),(1593,1117024664621293736),(1594,7785089002391273553982),(1595,7707625170669437038695704552898632),(1596,133605159788691),(1597,136905506963669),(1598,8966176086144348250259),(1599,1058460275534569670),(1600,133605159518355),(1601,13960339657),(1602,851282596369686674),(1603,13893156939),(1604,1094477525197996179),(1605,127007486197895),(1606,13355924648406880313355),(1607,1089990971155439762),(1608,127008090218643),(1609,127007485812883),(1610,500916249596007452945182734355896176640080),(1611,9150666051479267909830),(1612,130306356682952),(1613,34155991763781452579594257),(1614,13577348635934461657136),(1615,8965964399367460831366),(1616,1040423333815083071),(1617,1117024664621359281),(1618,104575551798932480008347677),(1619,74962367014719950362837190),(1620,116008611299462),(1621,116009685147786),(1622,8375664079363223412871),(1623,10671571079),(1624,8633787863964255625246),(1625,118761148563591),(1626,1085496716369977514),(1627,846779546028163211),(1628,123708346933398),(1629,1058448728716075162),(1630,4612231007314721095705),(1631,1094503917571096746),(1632,14020088505352482938909),(1633,13892763783),(1634,13892837511),(1635,9003105598140983894171),(1636,1058448728715903115),(1637,67706708771828323725066298),(1638,1842004685268148230),(1639,1824007878944710662),(1640,123709890822301),(1641,851283146058317978),(1642,102816485294234),(1644,133605831155925),(1645,1058449279075868826),(1646,1085497816351367338),(1647,1094503917571219669),(1648,1035927981598785670),(1649,109413152407687),(1650,124807925784691),(1651,120960977551507),(1652,1044962122311000233),(1653,1053962173465280650),(1654,7969939295830436675730),(1655,8929066404873044705419),(1656,10671571091),(1657,128106460790951),(1658,1121529913046163637),(1659,1040428282691272873),(1660,103366643761299),(1661,10551947471814895312910),(1662,1121523865061097589),(1663,986402131471908998),(1664,972892978635948166),(1665,118760544723082),(1666,15975159617400802197518),(1667,133605360877718),(1668,1135011021960085660),(1669,1135011021960126620),(1670,1950091627960090650),(1671,120410416431258),(1672,8966135548799832473746),(1673,842273747646120104),(1674,1053944579131490459),(1675,14020088509751536091181),(1676,8486488675484553076870),(1677,133605831172274),(1678,133605831172277),(1679,8966135553747634798738),(1680,23575750664013640577925126),(1681,1040432681274695830),(1682,936862534161784971),(1683,9298276039463032750258),(1684,8523413684433464967302),(1685,117111881121927),(1686,9298226489421435928732),(1687,1135039063399309484),(1688,127008761307302),(1689,127007821758663),(1690,8523413689381267292294),(1691,1666447868322136114),(1692,599232499111764944048062873734),(1693,8855274904080005603375),(1694,129206173147179),(1695,129204025663563),(1696,11437526291494759424041),(1697,1878064824006098994),(1698,3468267135425726201894),(1699,11437499272096421175334),(1700,8154370701173376368779),(1701,15638012054),(1702,1067464173972308107),(1703,76171182131347188388020378),(1704,10067058759),(1705,13651396827605965365330),(1706,127008090169494),(1707,74961665912330613857386646),(1708,13893181590),(1709,120410684514451),(1710,1040455769877831815),(1711,120410416038027),(1712,13892198475),(1713,1135041812513841332),(1714,8486511180284925698087),(1715,1099011909875818634),(1716,123708950929547),(1717,100616522227758),(1718,129207784546474),(1719,927828394320977935),(1720,13577312602188029493265),(1721,6288294709540321106910483858055195),(1722,1135026959375073342),(1723,8264843959344266731547),(1724,1085496717980573866),(1725,127005405601927),(1726,73146875099735434166681735),(1727,113257281757265),(1728,13577731441903123890273),(1729,1121530461661241528),(1730,113260301246479),(1731,164378196393990),(1732,17531121683048928624328710),(1733,10671571082),(1734,846779545692659851),(1735,842272098110234792),(1736,986399381686542483),(1737,93469629726783),(1738,96768768680071),(1739,9298276039463032791218),(1740,264948488215860274008162517009),(1741,842274846889312426),(1742,96768768532615),(1743,1035952720878821511),(1744,1085466478122492072),(1745,136901614297260),(1746,132503232192687),(1747,1058466873409249419),(1748,13577348635934797389872),(1749,7490215850328657715346),(1750,1896078671618916402),(1751,8043492043707663343646),(1752,12765628834750780792858),(1753,11585037196439035723823),(1754,990912328639144093),(1755,1117024664621359272),(1756,13355929156955920621615),(1757,9298140884736309698590),(1758,1094503917571219657),(1759,1121523315976298665),(1760,72846488535430073897320620),(1761,614090803558139179633424580776),(1762,5030631863957386563715866889134251),(1763,1058466322579603590),(1764,76171477315281164491440278),(1765,56221839824645732097507474),(1766,981901830581215370),(1767,8892398125847945208020),(1768,129207314809039),(1769,5829855740962542395422),(1770,134704335896755),(1771,9298212923638247186507),(1772,9150404784419448447030),(1773,118757658902675),(1774,133606300934298),(1775,1094503367748239538),(1776,9298212923639857995875),(1777,102816485187731),(1778,6936818041062713122950),(1779,9298167934925336166493),(1780,1062978719373934731),(1781,13208386729564038815782),(1782,9298086833846011830353),(1783,65893947393870761792094364),(1784,828762948495466634),(1785,13872496542763753201720),(1786,1094498966211616915),(1787,134156727894235),(1788,8486475164689026433158),(1789,15100796956),(1790,1094475325906346131),(1791,104576031423285595711594522),(1792,13356577678601401155626),(1793,87421711769690),(1794,133605361385607),(1795,9150666051479267508390),(1796,100949475338883040650248206),(1797,1058472370967634059),(1798,8707921672960638042284),(1799,6789226074074862731402),(1800,120410416078987),(1801,8265069165717538734161),(1802,10671497312),(1803,828762948898177171),(1804,114852565094406981922807837),(1805,9298240006267967209642),(1806,100615985512595),(1807,990912328102273181),(1808,7674777882602323132555),(1809,1058466323049701515),(1810,6899906535768945041562),(1811,132502896590993),(1812,1089995916675768490),(1813,6899906541816393212043),(1814,1094477526137757831),(1815,6899911046515666509959),(1816,111225787599529898527817745),(1817,127558852329607),(1818,1053969871388590215),(1819,842270998598623371),(1820,76169300347255247863120028),(1821,1878064824006230066),(1822,9298240006267967250602),(1823,120410617364555),(1824,101167352135827),(1825,1040432681274720431),(1826,114363102224523),(1827,8523238036351483216022),(1828,4929066278123741773621262914387994),(1829,13208413754460270772262),(1830,101167352037511),(1831,12987052816778924777545),(1832,1139513522210095258),(1833,8634085101539662078048),(1834,133605361016971),(1835,846779546028318867),(1836,981870484633411611),(1837,86446239585475346231975950),(1838,8265123242997524987979),(1839,14497234967),(1840,711654509138894875),(1841,6862891406993494630427),(1842,106389936675054052161749017),(1843,93695994235173915207327791),(1844,38219077798237607465094493431413473327),(1845,28454928443),(1846,86441664356074460052430873),(1847,9298253512116429856951),(1848,1135043461982658745),(1849,8966176086144348184711),(1850,1135036313881682090),(1851,1099011912090706067),(1852,12987070839973862924305),(1853,86441664446150301964296214),(1854,10603716655),(1855,96218878451851),(1856,109412398870107956040917039),(1857,1099011913835569335),(1858,118761350127763),(1859,14496981139),(1860,309519165923775795572653817873),(1861,1837537373954220104),(1862,1058470171944239243),(1863,8486448143090188738710),(1864,222109000056931),(1865,1040455772629491847),(1866,1085494518957334697),(1867,15089702393262884872232),(1868,9150666051479267565734),(1869,1842038771873669164),(1870,123617277286611945135743031),(1871,842259452384067718),(1872,129207314800711),(1873,1914089222441812010),(1874,3948026602577765720090),(1875,1058466873409659027),(1876,36573585112556085078188038),(1877,100617126535303),(1878,127008090218646),(1879,120410483581067),(1880,1751932692720738310),(1881,27716730939),(1882,37783101309056862575353898),(1883,1085496716705767594),(1884,1085496717511073962),(1885,5313099194075426971710),(1886,63145347823023719496319548222385512474),(1887,1751930493697449994),(1888,299598718729367594470465421318),(1889,117581244339748101895807014),(1890,73450914547254989904527560),(1891,3911169165217732329512),(1892,8195009592078595304595239553302568),(1893,1823983689688825871),(1894,8670987648569691422859),(1895,1062978718233125037),(1896,34760565381074806249078826),(1897,103916131229862),(1898,10551947481162623344671),(1899,8929061902373466005673),(1900,103916399558813),(1901,9298001285247925452954),(1902,27202970889757340920266758),(1903,11812519982),(1904,3288653839),(1905,3468267135425726201870),(1906,8006323827737442795546),(1907,66497856824778177679360139),(1908,129205167054887),(1909,96218677125232),(1910,7600842271571225067542),(1911,995398884292706461),(1912,121508585685149),(1913,9298262516566905512115),(1914,871575681714698272473384419345),(1915,96218878656657),(1916,102816082665617),(1917,1085496717980688557),(1918,100617126535337),(1919,100617059377297),(1920,113259361722383),(1921,8043343419422468980767),(1922,9298140877039728304144),(1923,37782510941178462323597329),(1924,309517352055286901528244494362),(1925,225330477396380492665574211590),(1926,15827716276895827075086),(1927,3579091738697572794394),(1928,981871590655615111),(1929,9334894775044209442970),(1930,133602945179801),(1931,846779546565058707),(1932,1044962122311082153),(1933,5571340082713876422706),(1934,9298194897145512566875),(1935,851283145454321821),(1936,940910601039015841510602686524),(1937,15052980064444247277640),(1938,9298212975316300472413),(1939,950362888019001491),(1940,132045178640181866207150280896558869397519),(1941,85768417288283),(1942,986391134678106251),(1943,98967926169768),(1944,108203104088588605979025455),(1945,614090803558139169737283010694),(1946,86447494243346119557873678),(1947,9150512885652569923662),(1948,871585957584250565214289485912),(1949,7600842271575050534974),(1950,10671595536),(1951,9298275989428407902297),(1952,1040456322586566806),(1953,9298240005716868702286),(1954,9298276039463033053394),(1955,76171182131336742020923531),(1956,9298140900131283918875),(1957,11585118260681968443421),(1958,9298167940976811344081),(1959,5801308944721869864794707848323094),(1960,9150593986187239162008),(1961,8117553796212875042955),(1962,1058470170803527819),(1963,129206509420683),(1964,9150666052577504313512),(1965,120411020255379),(1966,36574175471425635465281592),(1967,127008157368527),(1968,8043618171433854951451),(1969,34155991750262405615443985),(1970,111225787635561995961163824),(1971,109415276571190654321254447),(1972,37783212016547850399481918),(1973,1040455771018895529),(1974,940906973449409311594649436220),(1975,74961665795205130460053562),(1976,1094495116645810315),(1977,8356976753445732570673058671239262),(1978,10551974491763392094230),(1979,41875712504037242514240564064210632764),(1980,990912327095394387),(1981,842273747645841542),(1982,74962256293718160435437736),(1983,13208765064919227703399),(1984,104576031414278396255363101),(1985,102816686727315),(1986,13208765039629923311714),(1987,6936818041062511763590),(1988,916183835901854595431181148263),(1989,133603012305043),(1990,554660008236435890131394715784),(1991,91281500151065700165042214),(1992,6899884019420209848474),(1993,623996742166783301713237786778),(1994,623996742166801316111747072139),(1995,79172421296209),(1996,66196141802114401211973694),(1997,8486344547653704114310),(1998,9298240006266692165771),(1999,1094496219781808306),(2000,842273746303787142),(2001,69520134534379144507187334),(2002,76171182131347190535807123),(2003,8929174493463661822102),(2004,986399382491603083),(2005,138555110064225),(2006,842273747310264383),(2007,9334894775044075225242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3e19c8e511b1d 0x8e246cc8d910fd 0x140444085510ace 0x12440f887b0bae) (w 0x69c7d78125026e 0x335e1738207032a 0x335c7d8cf830011 0x335e029887f019e)) (q (w 0xd4c6058f170011 0x165c66b88d89e2f 0x39fc0c948d990fe 0xa2400481a7030a) (w 0x14c17182e71426 0x12ec4048fa1019e 0x221446c8f170a96 0x2e8460d48d98ae6))) (q (q (w 0xd341a88193034e 0x22509c2071296 0x12462a58a130922 0x124466bc0531371) (w 0x335c4044491852e 0x124446c4cd78976 0xac4338fab1f5a 0x1d8443c44919106)) (q (w 0x39fe0258f9891b3 0x12844e184430829 0x3c5e1e784f709e6 0x3c2a776c0b11dda) (w 0x191c27e843300da 0x2ba448889051206 0x1fbc776887b1246 0x2c442685971936)))) (q (q (q (w 0x1a142408031106e 0x207c3f8887a8c8f 0x243238125026e 0x20dc05888090976) (w 0x191e43f80db01aa 0x107459681bb1f19 0x152c7ae8911125e 0x21fc2cb8c9b0fde)) (q (w 0x278442688090976 0x21ea0ddc6470012 0x4dc323c81f08ba 0x3e6c0dd47f1824a) (w 0x24be0bc881e8377 0x55c07d49e188ba 0xf3c4d084f311ee 0x3ebc17f802911b2))) (q (q (w 0x278443d8e7f066a 0x326c3f780cf0012 0x3e8c442887f0b2e 0x3e8441b80cf1242) (w 0x4843234157909a 0x55c3f88009026a 0x20dc0678921110a 0x1fba0abc84d1f42)) (q (w 0x21ea323c84d0f4e 0x3c4a3d3c88513c2 0x2fe24f0cfaf0402 0x278417f802902f2) (w 0x1fc432387a708c6 0x129c0048921110a 0x55c2578fa3019e 0x21fc4268fa1106e))))) (q (q (q (q (w 0xa62488fab0376 0x2004406845d102d 0x117445a41579006 0x6ee41f88271136) (w 0x191e1bd89a106dd 0x220a3d3cf7b0665 0x13e437a40298052 0x361447d46f590f2)) (q (w 0x2cbc43d8f1710f2 0x165c25d8c9b0fde 0x21fc4338809106e 0x21347d580db0162) (w 0x1fc606780290922 0x154436084331e45 0x205e25d80b30aaa 0x22d62a88501125d))) (q (q (w 0x280404682411679 0x12c425b8c671e52 0x1b440b8809116a 0x1f1c3f7835d1daa) (w 0x168c78787650d92 0x2cbc48387e30fbe 0x219c41b887b0226 0xb1c018884d10fe)) (q (w 0xa43f8849102d6 0x2ba43b086f48b47 0x21e43a48e088deb 0xdc432387e31b0a) (w 0x12bc25384ab08c6 0x1fc40b585a30dea 0x168e248884d1f56 0x2f23f8ce1d0011)))) (q (q (q (w 0x19c40b80010daa 0x1d94364835d00da 0x2cbc48387e31e1e 0x29dc44046d58226) (w 0x13e427983af079a 0x241c3b285510902 0x275240bcb330f1e 0x12bc25d8809019e)) (q (w 0x22d440b88d8916b 0x1fc441b86d510f6 0x219c4268685058e 0x3eac43f8009010a) (w 0x168e2d180290922 0x319420a8c591101 0x12043b0841d10f2 0x1f7c3e385971222))) (q (q (w 0x18342de85ea8fe3 0x165c27184df0a9a 0x34e22dec4b70962 0x15f42de887b08da) (w 0x12ac253837108ae 0x12bc25d8809019e 0x1e843ae87c70fe2 0x1a1448387e30fbe)) (q (w 0x124003887f0b2e 0x46440f481781fa 0x21436a8501106e 0x339c7b38880810b) (w 0x21e4042887b124e 0x2ba4240876109f2 0x2ccc3c780a30d0a 0x1b5625784a6810b)))))) (q (q (q (q (q (w 0x2404d80a3010a 0x219c42682c7102e 0x124401485a310fe 0x64a014c8831f56) (w 0xd341a8820714e2 0x2722042c207066a 0x1d421984fb0d9e 0x1d844888ae912a6)) (q (w 0x3e122d1c9070eca 0x1b5422b84ab0b7a 0x3478785a3095e 0x2cbc1ae81130162) (w 0x1b2448387a110ce 0x1f7c3e387e30eba 0x12ac7bf8c288b47 0x20240678d070b7b))) (q (q (w 0x21ec37a84af0976 0x20dc3ef87c70b46 0xc4003868510fe 0x33c02088028d9f) (w 0x2c0421e40418162 0x2c40678803100e 0x21411d86ce8deb 0x1b3e1058e8c810b)) (q (w 0x12447d589630109 0x1fc443f40858052 0x207c4a0887a900f 0x36c36a845710ce) (w 0x4bc08d8131100e 0x2c4c43c48078092 0x14044e7841d084e 0x4dc092881f10f6)))) (q (q (q (w 0x1b5423685bc902f 0x1f1c05887f1095e 0x168c3ef890310f6 0xc4003887f106e) (w 0x3eac3428807102e 0x3f4014823b0922 0x30ea042c0850092 0xa545c781a701aa)) (q (w 0x385c0c945a38012 0xdc4500819501d6 0x21e43f78eff0832 0x1d844a982eb083a) (w 0x241c3b28f5d1222 0x3e9a2dec7df0f8e 0x31e436a84ab1efe 0x242de84af01aa))) (q (q (w 0x16f643f87df0f8e 0xa42488fab0b46 0xa5419c45a3810a 0x21ea403c2090fe3) (w 0x1b5457488179e56 0x28c04d81350242 0x168c24880850012 0x21401484910b7a)) (q (w 0x21629384f08053 0x220443d8dff10f1 0xa601488828923 0x221a1dec0390779) (w 0x128427740298052 0xad615a815889df 0x137a2d1c08f14f5 0x1f8c3ae8ae9176a))))) (q (q (q (q (w 0xaec07883108b7b 0x31e417480a7034e 0x35414c84711f16 0x240c05885bc81e3) (w 0x23662578e5e8577 0x56247dc6a90761 0x121c6fc44998932 0x20da243c47506d6)) (q (w 0x35e471c494192c6 0x83452f8339066a 0x55c7c4882c93ab 0xaec25784bb020a) (w 0x1f1c18788fb15d2 0x21343ef81bb117a 0x15a0abc15b13fe 0x13471382630876))) (q (q (w 0xed443c8a0d082e 0x202202bc207075e 0xc3c54481bb819e 0x1d6425784bb0f02) (w 0x15c27084450eb6 0x22042b38501020a 0x275443f8885103e 0x3e2441440578ae6)) (q (w 0x4144008827105a 0x2ba415d84af0976 0x1f7c3e3830f1e56 0x55c2b989d500ae) (w 0x15cc4a0802913aa 0x200659c802c80af 0x3062416c15b13fe 0x12ec01688090d0a)))) (q (q (q (w 0x27fc3ef830f105a 0x20b64a0815b0052 0x22144408f891011 0x29c46d048bd90fe) (w 0x81c7158029141a 0x202202bc057105a 0x3e52416c4bb1832 0x15e01480570d52)) (q (w 0x21ea47dce7504a1 0x3e6c004405780ae 0x273a53bc05713ab 0x1d02544c4ff0442) (w 0x3e0c0d3805315a6 0x15c00480d51876 0x201c0044b2d94ee 0x22145738888900f))) (q (q (w 0x221448f8880971f 0x30661b88bf990fe 0x6545c784af0956 0x3e0c17580d51876) (w 0x201c59680090d52 0x29de02b802914ee 0x8242b886a91f25 0x2754596c2970672)) (q (w 0x15e02b802914ee 0x202a53bc02b10cd 0x202e410883902da 0x20da410cb391111) (w 0x1bd25c7c867165e 0x12ec69c86f581b6 0x36c59788489877 0x1aa469c88770162))))))) (q (q (q (q (q (q (w 0x121e2438a9698b3 0x30ec0038b3918b1 0x1c01487e30d92 0x204a61dc05714ee) (w 0x2e3a62cc84102da 0x306420c4b8f8162 0x2e3c2438c29032a 0x258c0038911083a)) (q (w 0x12bc25d88bc971f 0x1f7c3e3830f171e 0x3ce245ec05714ee 0x33742e9490f921e) (w 0x174e10583d1082e 0x20845c7c4bb1011 0x297c2e98487019e 0x29dc61d88bd0416))) (q (q (w 0x1c02b80290ae6 0x23045b588488ba7 0x26044008028917b 0x1dbc62c88289003) (w 0x5142de81131016 0x3ca2405c7e30eba 0x212479a8b2f011a 0x1b2c3f186c9117a)) (q (w 0xac59c48bd8d4a 0x202a5b5c88914bf 0x1b5422b8aef18da 0x273c364841d0dea) (w 0x13fc25d802b0fc6 0x1aa44338b6b1112 0x2b22405c0570052 0x1b2437a85bd0226)))) (q (q (q (w 0x2ce425d84ff0fc6 0x222402b898110ce 0x1752564c0290d52 0xf441ac84170c32) (w 0xac48743598416 0x243e1338efc8c33 0xaea5b5c20b11f5 0x200c79f811309fe)) (q (w 0x186425d89631e2a 0x82c71388670056 0x25bc354819306b2 0x174c4058ac9121e) (w 0xa22e9c0570052 0x1e7c32046198d52 0x2082405c0090532 0x15c30c8c1994ee))) (q (q (w 0x30ee0158bf88c33 0x222448387d11511 0x12dc25885810cd6 0x21fc01587df0f8e) (w 0xdc43028c3b0b76 0xa406a84af0956 0x3e9c0ca88670d52 0x2406a86190daa)) (q (w 0x15e01485d300ae 0x2b2402b80f10011 0x69c12740578ba6 0x5e43f940f184ce) (w 0x15e02b887a8ba7 0x3de230cccb70f4d 0x2ba461b881f09f2 0x258c4ff47a7966a))))) (q (q (q (q (w 0xd2c48781929513 0xcec598881f069e 0x159c3d38a890c32 0x221443f80291102) (w 0x382c40389d48f4f 0x221432280570f4e 0x1e0451f82e68f4f 0x18ac61b87b500a6)) (q (w 0x1ed643f88810ace 0x115c23780091c16 0x33c25584a706e2 0x1e9c25784bb1012) (w 0x15c44288890c8a 0x2faa3d3c0290d52 0x30dc2b3888107a6 0x13e427884f308ae))) (q (q (w 0x20b4544c64515d2 0x1f7c18788851112 0x13da416c98110fe 0x2b262578f5b1b8e) (w 0x20b602b87a71059 0x219c0158a8910fd 0x2dac3da4a899112 0x1b54255845706e2)) (q (w 0x22d44048009019e 0x191454484af0976 0x1ed62b988851112 0x20b245ac0a516bd) (w 0x1e9e02b87a70f6a 0x1e9a3dac79f1a71 0x3ea3d3c0290d52 0x2207dc39f0746)))) (q (q (q (w 0x11b427843a39f2a 0x3a0a416c0570f4e 0xe8c19984730d3e 0x14845bf469f852e) (w 0x2b2406d80410ae2 0x12ec364846d094e 0x1a7c57487e3095e 0x20b427c80570f4e)) (q (w 0x15c34f8a768083 0x1aa43d3882d0082 0x293420940418052 0x20dc0ab887a80af) (w 0xa44ea812f024a 0x1bd436a41578082 0x1bd43da469f8976 0x1b246ba84bb0d3e))) (q (q (w 0x55e0ab89810fc6 0xd2422c83b30ee5 0x2c5c27082a30cda 0x64c40f86450e4e) (w 0x221443d88891102 0x27143b2875510fe 0x15443b488ef0ece 0x243c4b683498762)) (q (w 0x10407e8047024a 0xd221d9c02902ae 0x69c574805315a6 0x4847c182e90762) (w 0xecc00480a10136 0xd260ab804101fa 0x12ec25781bb094d 0xaec43d41bb8692)))))) (q (q (q (q (q (w 0xec4689883719ae 0x4bc092890f12da 0x6ec0518009008e 0x55c02080fd0692) (w 0x208441d41bb8052 0x1dc43758a7702c2 0x2c406d80cf0fce 0x6ec07e8ba3090e)) (q (w 0x11c0ab8e27000e 0x3dca1a4c0290082 0x121c37a80cf0dc6 0x389c1a484bb1746) (w 0x55c0208007008e 0x30620abc1bb0052 0x1b520ddc87b0376 0xd260048a4f0146))) (q (q (w 0x55e02081570376 0x6ee09a81370011 0xece4448511103d 0x49c53b87a795d2) (w 0x2409187a68f6b 0x6ec3da87a794ee 0x2204784881e8f6b 0x6123f3c8671112)) (q (w 0x1f9c416c84d1c4e 0x29dc023854b01fa 0x3d6c0048131024e 0x55c0dd87b5095e) (w 0x23ea0abc0410052 0x55c52b89d50412 0x1020ddc0410ae6 0x1ed60ab857314ae)))) (q (q (q (w 0xd240dd8a771ae9 0xc821a4c0410f6a 0x295c3d347b59232 0x3d6c00447a78ae6) (w 0xd2452b87a7095e 0x15cc02081570376 0x6ee0508b3682af 0x55e01486a902ad)) (q (w 0x11c58286a91a4d 0x2b7c3b680a30012 0x55c0208029052e 0x3a9441443498ae2) (w 0x2846fa47a79292 0x46c13887a68fcf 0x3f406d880b133e 0x21ea3d3c84d0ae2))) (q (q (w 0x21da400c3491002 0x14043d386a9117a 0x1bac37a85bd09fe 0x10407e80290d4a) (w 0x55c43d89810a96 0x12c425d8349109a 0x228a3d3c801096e 0x3c144108b131dea)) (q (w 0x24445748765083a 0x3c5479f4801920e 0x13fc2de480b8326 0x1a9437586f510f6) (w 0x29dc40084bb1016 0x11c4878e2712da 0x1aa402080fd0012 0xd2401481570f4e))))) (q (q (q (q (w 0x15c40ab80410fce 0x16f627c84ec8693 0x2409386a917e5 0xa423689af15be) (w 0x55c2b883490fce 0xc8c62643498082 0x273450c8357031e 0x240248047024a)) (q (w 0x24723d3c2970d52 0x3e6c3d348019252 0x1bd431c899e8f4f 0x295c35286eb0d3e) (w 0x17bc43d88210976 0x2402480470baa 0xd2401487a71302 0x1040dd804102ae))) (q (q (w 0x1240238cb48377 0x1bd64b781928d3f 0xba431f82bd034e 0x28404d80a305c6) (w 0x1040dd869f0012 0x6ee0ab83490052 0x123c5a786151ba1 0x11b4276853d06d6)) (q (w 0x49c2ea85ef0be2 0x152c0048049008e 0x55c1a480290082 0x190c40043498376) (w 0x4d453b863f0daa 0xd24050809b0146 0x1060dd81570082 0x55e4208db11071)))) (q (q (q (w 0x22220ddc44918c9 0x159c3d74349810a 0x14ca3d3c8790bdf 0x112420c48018f9e) (w 0x208602088869017 0x3aba405c3711015 0x5c409e48bd8892 0x24660028c2891f7)) (q (w 0x2d9a494c3cd1a1d 0x27cc7164949836e 0x27560d88a4892df 0x6341728e470541) (w 0xa862dc8681031e 0x14695847514cd 0x27ce10383388d03 0x2a4250cc2551099))) (q (q (w 0x293e21c843f08ca 0x2a2614c84710c81 0x119e55384671521 0x3462548c3c909d9) (w 0x32440044aa781aa 0x2c5e2378a6a9593 0x13b2548ca9115ed 0x10fa598caf707a6)) (q (w 0x2d8460a4b3788c6 0x2d9e1e0871496bf 0x34aa5f9cd0109e1 0x2b645d34c159b3a) (w 0x2bda56cc7cf16fe 0x32025d3c36d08d2 0x4c45fa4c1981a6 0x233669988cc97eb)))))))) (q (q (q (q (q (q (q (w 0x3382611c3851845 0xf6c20d4c3b840e 0x2d3c2b78d1098b3 0x26604c80aa9903) (w 0x173a5cdcb9b148d 0x2a3442a4c9187ee 0x225c6d888a29937 0xfbc1ea4cb59182)) (q (w 0x32de4808db087ab 0x32d426f8f6d1139 0x335e0c089c513da 0x21e444485db1429) (w 0x220c40f887b1102 0x1dbc4204a158302 0x137a66ec83b1072 0x1ffa680c1810226))) (q (q (w 0x32f443e4d1980c6 0x3d3265ec8871012 0x6042a94da188a6 0x6042a988ae9b8f) (w 0xaee08982ba9beb 0x263a5e9cbd3113d 0xed40c08109068a 0x36c418b8a82931f)) (q (w 0x1e443ae87d10b8e 0xac73587e3120e 0x12126fcc1810bb6 0x19438444858302) (w 0x382606c8b889bff 0x604015850f1c91 0xfec3e7853a8a1f 0x143a29dcbff0ade)))) (q (q (q (w 0xdac2994e178212 0x253c2a94e3986d2 0x253e0c0842900ca 0x21f465e8c751781) (w 0x32f622b876e98eb 0x12ec723c16d1011 0xed40158c749c93 0x21e4356888110f6)) (q (w 0x30646404c758d62 0xe2c31c8b929903 0xfec1f78bff0b9e 0x129c25584890a66) (w 0x20225c9ce3901b6 0x604732816b0192 0x397c2148f3c9cbf 0x27b44c284df01fa))) (q (q (w 0x320422b8b330fc6 0x21f43568b93110e 0x13e463a887b10f2 0x38e429b83130056) (w 0x2d3a5c9c1810d62 0x37d263ac897197a 0x26140b788af1bda 0x14dc01584f90fc6)) (q (w 0x2e4e0c08b930d62 0x21f2480c9011a01 0x32060c088791d76 0x1c1e0c0819d0e0d) (w 0x20dc4408113196d 0xfec4004cb790f2 0x32da400cbff0ade 0x32de0c0802b09f2))))) (q (q (q (q (w 0x2d3c22b8901106d 0xac27c8cb71002 0x6043588b931c72 0xed46fc490190f6) (w 0x13e443c88831102 0x32de43d8b939202 0x337265ec3451c2d 0x24044414ded9a02)) (q (w 0x13e465e881e9beb 0x2f5c5e38ba89bf3 0x5c46fc4bc78302 0x2dfc1b88b5a9c2f) (w 0x340443f84570946 0x14ac70b8837178e 0x13e46fa8df90a52 0x1f1c59989ed196e))) (q (q (w 0x60401589010fbe 0x109c72f4529910e 0x220c43c887d106e 0x261428780fd0226) (w 0x143e0c0802b0fc6 0x12c45d786891791 0x109c3ec8e4f1646 0x220c43f887d0b2e)) (q (w 0x1f04287833f10f2 0x1f8c48389850f42 0x2d4219fc1810056 0xcfc443450f8ece) (w 0x240427c85291002 0x200219fc87b196e 0x2e4c627853b19a2 0x39e43f74529867e)))) (q (q (q (w 0x5bc441887d0a57 0x60401587e3130a 0x240419f86af0a6e 0x115c68088368a77) (w 0x38e429d8b4f09f2 0x14a459989ed0d5e 0x14a60c0833f0056 0x2d4229dc3031371)) (q (w 0x32c44214689930a 0xcfe357833e96b7 0x13e40c0802b139d 0x222c19f8899084e) (w 0xcfe4808529113e 0x2342294c181139d 0xcfc44448d18302 0x21f22adc55b067f))) (q (q (w 0x394c4544485890a 0x12bc52f887c9203 0x2e4e574889894bf 0x12bc01584f914be) (w 0x297e0c0855b067e 0x12125d7c18115d1 0x2caa242c4af09f2 0x109c44f4b2b8056)) (q (w 0xed457f4bc79116 0x22bc2578b2a9793 0x6042ad8a5f067e 0x1dbc6528828867f) (w 0x34422adc1810056 0x297e60c84a701b6 0xac59989ed0ab5 0x2c4411455b8302)))))) (q (q (q (q (q (w 0x36c422b8841094e 0x2ccc4f68e610ab6 0x60401587e30d92 0x313e1c08a329657) (w 0x3aca658c6ab067d 0x2d0c42a4cb78302 0x204a680c1811936 0x261445388bf1652)) (q (w 0x204e0c087e30ede 0x60444c843d15d1 0x37d6354833e9653 0x204a6fccf3715d1) (w 0x5b427c8b2909f2 0x229c7c088249c2f 0x1f8c4f68985102a 0x20960c0802b1666))) (q (q (w 0x20945e084570ab5 0x2f4c44c455b90f2 0x21e4015855b104b 0x37d465884f90302) (w 0xdfc5ea8df88ab7 0x14c427c888d1786 0x2d4445d4bd38302 0x1f8c3b78985114e)) (q (w 0x2fc422b818109f2 0xac5e985310a5e 0xdfc5ea8b2897a7 0xac27c8bd31786) (w 0x156c2988df51962 0x5b440a4b29867e 0x1f8c4c2818117a7 0x60401584f9111a)))) (q (q (q (w 0x37d4658802b1c2e 0x15c452f84570ab6 0x21e22adc3131652 0x20944454a5f9656) (w 0x13e46fa8a5f104b 0x6042ad8cb10056 0x3974561883c94bf 0x2743204b29914e)) (q (w 0x37b2595c4a71a22 0x10a42e94ded8056 0x13e457489cf087a 0x2caa21ec1810056) (w 0x129c5f880cf0ae2 0x2ca440a8ded08ae 0x2ccc3f189ed130a 0x13e40c083130056))) (q (q (w 0x32c419f852f0a62 0x20946fa8a5f0ab6 0xac27c8cb11bea 0x9a4129455b8302) (w 0x6044da81608ba7 0x26d6658887c904b 0x15bc1fd8bdb0a69 0x1aa44154a5f97fe)) (q (w 0x261443c8ca516a2 0x115c59987e313da 0x60401584f9169e 0x2ffe1b48c689653) (w 0x297c5ff8b2910f5 0x26d42a5833f0ab6 0x26143548bd28ab7 0xac0c084f90fc6))))) (q (q (q (q (w 0x2ca619f855b136a 0xaee0c0802b0575 0x2f4e41c84271085 0xac4e786a90576) (w 0x10f444542bb8302 0x2ca419f84f90576 0x309215dc9b50ab6 0x34343b8443d81ba)) (q (w 0x1a9c15d455b84e2 0x7c69442bb867e 0x15bc1bf8bfb0956 0x26d65d7887c867f) (w 0xaee15d85590909 0x1542242c18116dd 0x26043b745598302 0x1db414b8b549303))) (q (q (w 0x207c57c88369653 0x2be60c088791102 0x2bb229bc55d0a6d 0x3da43b7878f0c86) (w 0x2482576c3b51666 0x2bb255ec9a9157a 0x31d44604aed8302 0xed42158dfe96ab)) (q (w 0x304444088830fde 0x6743f54b6f8302 0x1c1c42a4c258fee 0x31a673e8d8510fe) (w 0x332a63ac04d0011 0x81c4b188751062 0x21d63568c750012 0x1fb443683b5129d)))) (q (q (q (w 0x31d64348871109a 0x9c45468f1b02d5 0x1ab4199885513ba 0x308443a8c751412) (w 0x134a43ac1811832 0x329671c848f0d5a 0x5bc652887510f5 0xf5415d84f902da)) (q (w 0x1ac40a9814b02aa 0x3c1c43641538a6e 0x1fb643488350fda 0x33b243ac2911b1d) (w 0x29dc7b74cb19d0a 0x303c600895c9997 0x37b660583331a1b 0x61c6f68a770fd9))) (q (q (w 0x37b66ce8c0094ef 0x332c64fcc0b193d 0x29dc0bc82691bda 0x52c0aa82bb09f2) (w 0x29de0a985370d62 0xa441c489f50325 0xcd41998c9f03f6 0xaec53b886b13eb)) (q (w 0x14dc356814b02aa 0x332e2448f9e94ef 0x60442682571dc5 0x80457d8dc09bdb) (w 0x7941488ded1a1a 0x35bc63a83350666 0xaec27c8da1030e 0x14dc358814b02aa))))))) (q (q (q (q (q (q (w 0x2bee0a989ff109a 0x32c443c84571025 0x5e44338333052e 0x55415d84f915f6) (w 0x14dc35886ad0296 0x21ec53b815313fe 0xaec4fa87ec94ef 0x237c0bc814b02aa)) (q (w 0x329407680f71a46 0x54c53b85370d62 0x13e469188df1726 0x3dc07684af02a6) (w 0x60453b86b1194a 0x27fc27c8c8081db 0x29dc652817901da 0x3b60a985370d62))) (q (q (w 0x20643f6c0b70a91 0x21444a787ff02f2 0x31241da886513ea 0x21dc4608849115e) (w 0x54c07688971146 0x13e40aa814b0d62 0x1b6a076c5370576 0x13746d8803500be)) (q (w 0x1d944f487550816 0x6041da84290aa6 0x54e0c08b8280bf 0x17e420805f0fd1) (w 0xcca2a9c8df1901 0x28c236dc33510ea 0x115c5b6485192ba 0x12ac22b8ba490eb)))) (q (q (q (w 0x26a24a7c181094e 0x3a7a4fac1b701ba 0x29de4a58c49008e 0x327c36d82671b29) (w 0x204a57dc11d02aa 0x2bec43c855302f2 0xaec358853710ce 0x15c43e78b7f08ae)) (q (w 0x26522a9c4f901da 0x154a4cacb2d12de 0x219c57d899511be 0xaec5bf84710a6e) (w 0x154e07685710f9e 0x2606434898110e1 0x27740b6881310f1 0x2202409c5711652))) (q (q (w 0x2dfc22b88790ede 0x115c40989ff0ae2 0x2604358857116fe 0x13e45bf84570aa6) (w 0x15c43e785370576 0x1dbc45340ed81da 0x21ec35680ec8aa7 0x1d6c3c88bc881db)) (q (w 0x302c74f8c9e9027 0x3b42ae86b29303 0x1dbc21388ba932b 0x1a243c949cf939e) (w 0x1e4e0aa89808d13 0xb140c94afb968a 0x5340fd867d0b62 0xccc198838912b6))))) (q (q (q (q (w 0x53631986391302 0x7f42d88e350011 0xd3c19c8193040e 0x18e40a6814f0696) (w 0x219c57d814d88e2 0xb161c4895a83fb 0x24193814f0099 0x18fc14d82c51302)) (q (w 0x30b433a867b07fa 0x536433814d03fa 0x25720a7c1ab15b9 0x164a0fec641168a) (w 0x64a1fec389036a 0xff44c0834f1b7e 0xaec433814d19ea 0x53629b899507aa))) (q (q (w 0x21cc43686891791 0xf56434887110ee 0xcc419a812512b9 0x33b40b78b6e8d13) (w 0x273431a8683060e 0x312c0c985470422 0x7944ee884d094e 0x257447a80088c6b)) (q (w 0x29dc34486350402 0x128c2c28879168a 0x1abc0a6856507aa 0x13e415d80ed0a6e) (w 0x1ebc4404635932a 0x21f42a887650f1a 0x24092833503ca 0x1a260c084af0aca)))) (q (q (q (w 0x21e434481210e19 0x210a344c6af09f2 0x39ec42488411792 0x1dc43b286eb0f1a) (w 0x213443c887d0aa2 0x12b44ee80b101b2 0x12bc344838913ea 0x5342b283d50c6a)) (q (w 0x3b429b89950d5e 0x18d60c084f90576 0x3bba344c901115d 0x15941ea86350c72) (w 0x3b429b89950d5e 0x14dc0aa84f90576 0x18d64fa8a7687ab 0x5bc19a81e516dd))) (q (q (w 0x1a0a3c6c84d023a 0x16c467686371e32 0x3044621805e91eb 0x74c2538acb0162) (w 0x163c31b8195039e 0x16c447a83070d06 0xcd44ae82010326 0x13e44cb870d0666)) (q (w 0x1e3443e8cf5027e 0x2134357886710f2 0x340c2c9405f93ba 0x18d402f80030712) (w 0x26d202fc15510ce 0x29dc257830793ba 0x18d44fa83068c6b 0x55425786af09f2)))))) (q (q (q (q (q (w 0x1f3c299886700be 0x2654357814d07aa 0x21ec07685370576 0x53608e8cae80bf) (w 0x22a20aac6af1329 0x1f8c57689850aa2 0x5343c943078302 0x12bc46f830687ab)) (q (w 0x15465d788a6860f 0xc1c46387d9115d 0xc1e46f84af0aa2 0x1dfa2a8c8df0edd) (w 0x33742a888bb084e 0x2d3c5aa84570aa6 0x38e41ea88df060e 0xaec433815510f2))) (q (q (w 0x13e429b80ed00be 0x115c0c089ce860f 0x18ea2a8cb4f07ab 0x15c42a8867507aa) (w 0x21e418389dd10fa 0x55471c899509f2 0x3bc202fc0ed00be 0x14dc433805f052e)) (q (w 0x219a02fc87b0576 0x123c5a740ed8576 0x18e437b41558912 0x26046058331168a) (w 0xfbc4ef43078412 0x55429943d587f6 0x157471c880107aa 0xcfa2a8c0ed00be)))) (q (q (q (w 0x154e2b78ad9187a 0xedc66780910229 0x2c426e84df05aa 0x128c255877708ae) (w 0x15fc1b883750ada 0x21542cb819d1402 0x21e4441887f110e 0x1f7c4f689870f8e)) (q (w 0x4fc31284f91666 0x21340c08c3d0b76 0x1ac42a982bb13ba 0x45629b805f0aa2) (w 0x31e421e89970745 0x4543298c3d19a2 0x456076805f0a6e 0x18e426f80fd14b5))) (q (q (w 0x27b427c8b4f08ae 0x31a209fc1811666 0x55409f84d302da 0xfbc2ea85cf03ca) (w 0x14dc0aa853307f6 0x27744268e3901da 0x17c08a88010aa2 0x674408883e822b)) (q (w 0x122424a8e82827f 0xa5c77885368747 0x1abc08ac0ed022a 0x1ab45a88872876f) (w 0x21b441889070eca 0x45415d84f910d2 0x218215dc181076e 0x21f221ec8b3033a))))) (q (q (q (q (w 0x277427c88830fb2 0x5346344551895e 0x21345a784710012 0x21e22a9c20d03ca) (w 0x1ab42ea85530aa2 0x45429b82bb07aa 0x55429983ef07f6 0xedc71c805f1002)) (q (w 0x368c56d89468577 0x175407685f9041a 0x55429983fb07de 0xedc4008e39022a) (w 0x17e43d82bb00be 0x55429a41158d56 0xcfe6de833e8577 0x301a1dbc1810fbd))) (q (q (w 0x2a54320871b0162 0x13e43b784570d4a 0x1aa402f43fb8302 0x15465e088088a6f) (w 0x115c3ec84af0976 0x221c43e88830ede 0x21e427c887b1102 0x21ea29bc537022a)) (q (w 0x14de27c853715f2 0x23440b5848f16ed 0x2d445ac876501fa 0x21e444183b5084e) (w 0x237c43e84f90d52 0x14dc40f888110f6 0x123e02f811517fe 0x14de02f86ab14bd)))) (q (q (q (w 0x304421580650e15 0x2b2a2a9c8830fde 0x28ac255838b003a 0x3e3c2a78257095e) (w 0x1e0c4de89850486 0x109c2a9857f0f0a 0x21f4441819d0b2e 0x21e443f888710aa)) (q (w 0x21340f2820d0aca 0xfbc1ea85d50b9e 0x1aa434c81550a6a 0x14dc076805f09f2) (w 0x60408a8bff091e 0x27741ea82ba82ab 0x14dc08a8bff02aa 0x2fc20aac0ed091e))) (q (q (w 0x1dbc22b8ae9095e 0x90e0c088791102 0x90c6de8307067d 0x260479d424390f6) (w 0x115c0b68c4f152a 0x22041fd876f151a 0x60443c84f90ae2 0x1a641eb89de8577)) (q (w 0xc1e1a985311816 0x2d442cb85650471 0x1aa434c8883170e 0xaec183884d033a) (w 0x14c427c824310fe 0x21ec07683530a5e 0x21f442a888710f2 0x17c0aa8bc30a5a))))))))) (q (q (q (q (q (q (q (q (w 0x237c0a689808473 0x5541a9823913ba 0x241a0aac0ed00be 0x90e3b282398302) (w 0x210215dc18115d5 0xed40a943079b5e 0x17c353815482a7 0x3124023894a82ab)) (q (w 0x11c44fa8008867f 0x27343b68e830ae2 0x3b414b869d0d2a 0x21f21fdc15500be) (w 0x134c55e80dd0052 0xd4461f448f8302 0x14be17f81928a5b 0xf542478f151372))) (q (q (w 0x4545ff8a5f0a6a 0x1aa429683a3052e 0x55407683fb00be 0xd4c0a58c48822b) (w 0x17c0aa80ed022a 0x1cda02fc05f0d4e 0x22076ce1914a6 0x4561748b7501aa)) (q (w 0x5920a5c18102c1 0x6042aa41558302 0x58e0c0816282c3 0x59a0afc18102bd) (w 0x6044a941658302 0xe8e0c084e082cf 0x13721eac18109bd 0x60427143fb8302)))) (q (q (q (w 0x102e0c0840a891f 0x1022206c1810819 0x60420744098302 0x13760c08904881f) (w 0x2b9a26fc18112f1 0x60458344e18302 0x14c60c088f889c7 0x247229bc1811685)) (q (w 0x604352454f8302 0x18d60c08b328aab 0x1f8231bc1810fc5 0x6045f346538302) (w 0x1a960c08bbc8d3b 0x240a385c1811679 0x60431347838302 0x1e160c08be28c4f))) (q (q (w 0xd6a3c6c1811221 0x604542435b8302 0x1f660c0891e8f27 0x23723efc181186d) (w 0x60437447e18302 0x1f8e0c089228dd3 0x1c22400c18111d5 0x6043ee47098302)) (q (w 0x20460c08e5a8fbb 0x1f4a434c1811cd1 0x60439047d38302 0x22be0c08e6c8e43) (w 0x39aa468c1811d11 0x60475a48dd8302 0x23d60c08ebc91d7 0x1efa47cc18114f1))))) (q (q (q (q (w 0x6045be47bf8302 0x66e0c0819a9203 0x3b42481c181122d 0x6046a249058302) (w 0x24460c089ba920f 0x1f5248bc1811e1d 0x60459047d58302 0x20560c08814923b)) (q (w 0x12021f4c18107d1 0x6044b844818302 0x23260c088c8923f 0x3da2491c1811eb9) (w 0x6047b149538302 0x23c60c088f092e3 0x208a4bcc1811eed 0x6047a748238302))) (q (q (w 0x26d60c08bfc932b 0x1024dcc1811669 0x6045fc40418302 0x12460c084909377) (w 0x1d82014c1810051 0x60449c47618302 0x273e0c08b2e9273 0x2c524fac1811cf5)) (q (w 0x6044104a538302 0x208678686368303 0x137a52dc75d0c6d 0x21a44294a5f833a) (w 0x219c1a28db290d3 0x29de4448881103e 0x29e60a58b011cc5 0x175a542c06302a9)))) (q (q (q (w 0x267255ec2091bde 0x2eb42064acb8782 0x12cc25c873495b3 0x12e61b8840c8967) (w 0x1c2256ecccd0965 0x32ca384c3b503de 0x1cc2064ae781ba 0x107c27e8dc695d3)) (q (w 0x2bb627c8a8295d7 0x389257cc10302c5 0x75c76b4afb8252 0x1b8c3b28160960f) (w 0x2c864fa8427162b 0x2ca623c80930e59 0x120e24180890e59 0x371a596c46f1615))) (q (q (w 0x1e7c54b4b2f93d6 0x2240a5479f800a 0x1552044c0b301ca 0x4bc6644b338dd6) (w 0x2cf64e28634966b 0x1c2a5a1c18f0b71 0x27ac2064b4f83de 0x2a624f5c42702c2)) (q (w 0x238a1cfc3a5073e 0x238e0ad8e7d04ba 0x207a54cc1731011 0x3a0c4424b5582de) (w 0x2dbe716854096db 0x3e0c17e8d8f0fe1 0xac43381b10012 0x376c46f89ff034e)))))) (q (q (q (q (q (w 0x237c4ff81b10012 0xae479384a696ef 0x69c2578b770622 0x247c18053052a) (w 0x219c46f89ff0362 0xac3d24b7d8056 0x1e946c783388f4b 0x247c18295034e)) (q (w 0x219c46f89ff0362 0x2eec2c147a58056 0x17e447288810ace 0x11142ac83af0eca) (w 0x3a0c43e88850a02 0x2ddc33c8c2d0992 0x6cc43f819515a6 0x4d443d80fd16fa))) (q (q (w 0x3e0c0298121103e 0x1e94051802b10ce 0x27fc46f81b10012 0x1116358888280a7) (w 0x12b41b889130b2e 0x2df40d9887f032a 0x221c3d280a305d6 0x69c029819305fa)) (q (w 0x27fc0d880091f06 0x160e015886711be 0x160c33cc18110f9 0x3e0c029819305fa) (w 0x6c401588670012 0x237c4ff81a70366 0x81c0d3825480a7 0x237c4ff802b10ce)))) (q (q (q (w 0x3e0c17380dd0012 0x27fc0158867034e 0x342c127458391be 0x2784712861905ba) (w 0x81c00188df0672 0x1e964ff802b10ce 0x389c0af80630fdd 0x26643af88830dd6)) (q (w 0x219c103883715ca 0x22220afc9ff0056 0x219c19d815f183a 0x10ac478415f8056) (w 0x98444187ef00c6 0xb74689824d12da 0x49440f815f0662 0x237c41b87a501fa))) (q (q (w 0x27fc0158867040e 0x342c129415f8162 0xce44f0861905ba 0x57c43d813715f6) (w 0x81c001858311be 0x1d7e4ff802b10ce 0x38ac0928f910325 0xcc23d2c02b10ce)) (q (w 0xac43388e5983a 0x81c16e825491e3 0xce47148a569227 0x237c3af88811226) (w 0x27fc0158867040e 0x204e4098ae48ebf 0x123a4ccc4571d1d 0xed44cc86311772))))) (q (q (q (q (w 0x21ec2eb88810ace 0x100c07e81370092 0x9c4691857310fe 0x81c442875f05c6) (w 0x237c4ff802b10ce 0x2b9635688869333 0xc4cc8a6f0c31 0x27fc3af82e31a26)) (q (w 0xac433858311be 0x4dc0af887a8ebf 0x81c46f82970672 0x57e015886713fe) (w 0x18444fe842710f9 0x176412b88830afe 0x277c417869f0aca 0x1e8c0af88810bae))) (q (q (w 0x21ec28389010efa 0x12440f888910fe 0x6540d980fd026e 0xcec17187a511e2) (w 0xcfc14b8c1b0672 0xac43382070ebe 0x57e2c188df13fe 0xac43381b11f61)) (q (w 0x1d7e0af88df13fe 0xac4338f8315a9 0x57e0af877d91be 0x237c0af875f05cd) (w 0x6c4508800882bf 0x1e8e0b0887c8ebf 0x2b9433480410fad 0x2bb24efc3bf1333)))) (q (q (q (w 0xd647ce49fd8676 0x220c2838a429423 0xcec5d1887b083a 0xce419881371626) (w 0x27fc5068257040e 0x2204015886710f2 0x1e94444881f1422 0x81c12a82dd11e2)) (q (w 0x27fc01588670efa 0x57c43c858311be 0x2846014887c8efb 0x1dec44486a70d56) (w 0x174402488810ace 0x25b411883051106 0xb8c44285731a26 0x95c12a8195128e))) (q (q (w 0x219c0018207141a 0x57c43c85830056 0x27fc3be8d2310fe 0x1d7c173415f91be) (w 0xac433877d02be 0xba20afc8df13fe 0x27fa029c8df00a6 0x14c16b82890632)) (q (w 0x57c015886711be 0x160e322888880a7 0x159c409877b10f1 0x252c19788850092) (w 0x20dc4b68a6f1106 0x95c0ca89fb10fe 0x22243d2881f04a2 0x237c12a82d711e2))))))) (q (q (q (q (q (q (w 0x14c103815f1742 0x1d7e4ff802b10ce 0x21ec3af83230325 0x14c103815f1742) (w 0x3cb44ff802b10ce 0x57c46f825505ae 0xac4338053040e 0x38dc0c9475f93fe)) (q (w 0x22044a1832305ae 0x14c1038ba10ebe 0x237c4ff802b10ce 0xb6c6c9405382be) (w 0xb5e0af88df00a6 0x219c16b82070229 0xb6416d89ff0056 0x14e0af88df00a6))) (q (q (w 0x37ea0afc20919c1 0xb5e27f887d0a0e 0x29c43afc3050325 0x1df613488828ef7) (w 0x164a3bdc2070ef5 0xae44d847a58366 0x26ac62482e3044e 0x1152409c2971352)) (q (w 0x2dbc17348f18102 0x31746958ab6928f 0x219c4eb80d910f2 0x2b3a4b6c0530056) (w 0xac43389d701b2 0x4ac4a349b180a6 0xb2c6d6494781b2 0x3f4248825f0eb2)))) (q (q (q (w 0x219c029813310f6 0x22042b384030056 0x24dc24b8a9e84bf 0x2e0444384450856) (w 0x22142b3825f08ae 0x215420181770fde 0xe2443f838106e2 0x26c401189431102)) (q (w 0x3e44eb894713ba 0x219c029813310f6 0x29f212fc96d0056 0x18ec25788871936) (w 0x124422b81fd1702 0x1d0c3a289ed11de 0x1ac4441842b153e 0x4cc43d812f01fa))) (q (q (w 0x100c0bb87ef02ea 0x22041c0837112da 0x277401189430ae2 0x26c41c480f9128e) (w 0x14c015886713ae 0x14c4b181fd84be 0xb2e515805284bf 0xe0602981fd02d5)) (q (w 0xe04222c9f30595 0x219c12f89dd03fa 0xacc3bd43818056 0x36470482b39bca) (w 0x97c4ee838102d6 0xac433805303fa 0x5a406c82b283fb 0x277401588671c12))))) (q (q (q (q (w 0x3b9212fc05301b6 0x8c54984ab08ae 0xb9c2a089408567 0x3e47c1829704be) (w 0x14c0ad802b10ce 0x14c12f816a81f3 0x1fbc2138eea8703 0x21f41da8d9916b2)) (q (w 0x3f407c89dd03fa 0x21ec08e881f065a 0x219c02983810266 0x32846cf44978056) (w 0x125c44086f71286 0x3e44ee89db0806 0xe0409989d704be 0x3e6029802b10ce))) (q (q (w 0x106c20e83af16b1 0x21e41c28c5d04bf 0x4cc40f887b01f2 0xe0407e89d7023a) (w 0x21f4015886700a6 0x97c43d40f983fa 0x4cc1c28c5d103e 0x219c07e89d7023a)) (q (w 0x14c0fe887d0056 0x64c1a5818884bf 0x3494197822d0102 0xb2c1038a71141a) (w 0x21e412f816b0192 0x27740fe802b10ce 0x97e02980f907fe 0xac433844502d5)))) (q (q (q (w 0x14c07c83ff13ba 0x220c3518ae48597 0x5cc21387651012 0x36c43f78b590eaa) (w 0x3f412f8d99076a 0x21ec08e881f0a02 0x219c02982cb0266 0x97e0fe887d0056)) (q (w 0x97c44082b31285 0x5a440f887b0a02 0x3f44eb811d0266 0x3e41ff89dd0596) (w 0x219c02981fd10fa 0x5f43f740538056 0x44c082897e81f3 0x97e2b388be83fb))) (q (q (w 0x2132159c757091d 0x1bac0b142cb848e 0xd4419a43818e96 0x11160ba883687ff) (w 0x1fba24bc17f1011 0xe04205454182fe 0x1a8e03081628703 0x21323a1c9930641)) (q (w 0x1074294474580c2 0x14a450587828e97 0x208c53c886a8eb3 0x18b418783b69047) (w 0x251e27c8dc69283 0x32f24b6c6c70ca5 0x141c480497f8a0e 0x7fe0ff8ef69203)))))) (q (q (q (q (q (w 0x1a324c9c71b0aa9 0x1b240b149b1967a 0x18d24eec0730c6e 0x41440049ff9a86) (w 0x28361b885909417 0x194a521c7470ca5 0x13fc2ac47058e0a 0x29f65508c4a94f3)) (q (w 0x26c2550c7910ca5 0x1e0432949b18bb6 0x29414f4acf8afe 0x2bb621b8dc6814b) (w 0x952314c629091d 0x9c0124b59836a 0x1c161da8704804f 0x58c0aa80bb01fd))) (q (q (w 0x2dde27f852896df 0x21ea5bec0db1351 0x2e061d783cd0746 0x1d2e029874b082d) (w 0x12bc6618c190011 0x2e043aa87650ab2 0x3f41d9874b07a2 0x24dc43f4b8382d6)) (q (w 0x15942b78371126f 0xa645cb8d971516 0x1ac444186af110e 0x2a2c01189a89727) (w 0x2406b816b027a 0x2e043ad87811726 0x5aa3adc3cd07a2 0x1d6c07e8b939482)))) (q (q (q (w 0xf341e8887b0a0e 0x1d6e40f88891566 0xd146608d3d0641 0x26a401189d69567) (w 0x1b2c4e28ab310ce 0x5a46e387710ece 0x3f420b841b083a 0x106420e8dc69567)) (q (w 0x1d945be89d70046 0x207c5598b810eaa 0x21f41d9896301fa 0x2e0a5bec8890eb6) (w 0xf445be813d01a2 0xecc4b18ab3079a 0x222440f875b10fa 0x2ace06b8cc28eb7))) (q (q (w 0x258c08c811b0012 0x108439a475b8eb6 0x14442944421884a 0x2df60f287d4884b) (w 0x27225c0c6450fb9 0x13c2217c42f086a 0x14ba21ac4ed1b56 0x14c31a4b8385f6)) (q (w 0x2a8655085c8974b 0x2eb644f811310e5 0x2ee659a820d1805 0x33da5ddc27d0e15) (w 0x2ccc1ae4bbd84ce 0xf4410585d686bb 0x2f8e1e68ecc9787 0x12e63a484b90955))))) (q (q (q (q (w 0x1c09a87a907b1 0xac05b89ce8f53 0x2fc62938e1e97cf 0x250a5fcc3cd11ad) (w 0x2ff61048251039e 0x36325ffc9851b8d 0x109c2984c03841a 0x301e039840e8a63)) (q (w 0x250226fc06109bd 0x109c3df49418ace 0x281e50388a49817 0x3dea61bc9ed1749) (w 0x2d6c3074c3d81ba 0x184a621c8431092 0x1264332496d92da 0x14c31b44999de6))) (q (q (w 0x31d624584748ccb 0x20f2640c3cb0ba9 0x152443c4c9f9b76 0x36c0588ca1906e) (w 0x14c0588782994b 0x244c61e4cb1906e 0x244c652884c9227 0x155c70988a8994b)) (q (w 0x3f43c188368aaf 0x32f6294887c9967 0x184c4614cc980a6 0x16042be823f0ace) (w 0x8fc78e895e847f 0x1e843e3887d1e4a 0xdc411c83b709ba 0x14a211fc0531992)))) (q (q (q (w 0x8fc41e88c3993e 0x64c20d841d0b62 0x8340258e451a1e 0xa2414b832d0402) (w 0x32943568c3d0162 0x244c42686a70d5e 0x8062ca80db00a6 0x222411fcb3d1505)) (q (w 0xcd419d88831102 0x14c65e841d1626 0x4dc0928a169227 0x21ec67f8e1e92bf) (w 0x21f427f84f90766 0x1abc00189131112 0x161420d49138d4e 0x244c1e88f550ae6))) (q (q (w 0x30f414a82970402 0xcd2100cca50d5a 0x83402980b11966 0x1614194804c8b0b) (w 0x8341e885d5046e 0x1a9c65286ad187a 0x13c22a458581b6 0x235c20b804d00a2)) (q (w 0x8cc026404f8d5e 0x329461e804f1a12 0x13619486a70d5a 0x1a9c5c28d6318d5) (w 0x13fc2ed889e809f 0x1a3c34686891e4a 0x30b43418643167a 0xcec02683cf078a)))))))) (q (q (q (q (q (q (q (w 0x8043578c3d05b2 0x1a9c02985851112 0x20da026c6ad194a 0x2c4c4af841d0eb2) (w 0x1460298137024a 0x1a0c24c8a171991 0x106c027841d093e 0xcd4021804b1c8a)) (q (w 0x14410082d90512 0x36c65286af0d4e 0x13e14b80b1187a 0x13602783270099) (w 0x34c455a83d10ae9 0x1463c1883c809f 0x20fc5028e3b1749 0x295c6a74201908a))) (q (q (w 0x2c426e4233841a 0x126610485d08513 0x273a2c2cb3315f1 0x13fc0a947598056) (w 0x1fd442784de82a7 0x22242ed8880908b 0x10ac206484f8c1a 0x1d060e887409227)) (q (w 0xba40eb82b10325 0x2c4a4e7c25301d6 0x64a502c82f0102 0xfb420c4a839dfa) (w 0x16245b943ed8836 0x2cf602682e68b13 0x2ad261eca4d0831 0x3542564c6b8096)))) (q (q (q (w 0x3882652c38308e2 0x1d041744cb39c8a 0x89c14b8d671cee 0x3a0c0518c491356) (w 0x8c01089a8997b 0x13ac34b8c489993 0x15c456f863d1cde 0x38b4001829707b6)) (q (w 0xd3c3ad8f1087b7 0xce419181930a5a 0x6b471685cd1296 0x332414b82e914b2) (w 0x18f446a8e6e8eb7 0x106c1ed85bb0eb6 0x37417481b707da 0xf6e6648e2d052e))) (q (q (w 0x1a5c56983190ee9 0x18f473786770cbe 0xf6c43c4319852e 0xc6455a857087b7) (w 0x834025852f1836 0xcfc7698c1b044e 0x21f428085428633 0x1b9448088890d56)) (q (w 0x20dc43d881f0296 0x3f4092812f026e 0xcec18c83390a5f 0xa5c659841d067e) (w 0xcec29743198162 0xa5c659841d067e 0x128456f452f8162 0x64a372c41b0ae2))))) (q (q (q (q (w 0x1b940d7858b16d2 0x2c94113804b0836 0xcfc18c852f1356 0x26ac11387408633) (w 0x18f434b8e6e844f 0x38dc3e2452f852e 0x106c297858b0326 0x74415c82270092)) (q (w 0xcfc18c82e905c6 0x162c62c4319852e 0x18cc537892113de 0x4d40e882bd0326) (w 0x25941b682e9044e 0x2465e86770d2e 0x89e18c829705c6 0x4d4490858b19d5))) (q (q (w 0x89c6248e57187e 0x2465e82bd0326 0xba417181d10632 0x1f9c0044227852e) (w 0xb8c113852f1892 0x22113c319052e 0x55441b452f8a8e 0xc6456d82268cef)) (q (w 0x89e02983db10f2 0x220443f89411109 0xf6e19582508633 0x106a1fcc19107f1) (w 0xb82372c3850782 0x118c0ee4741967a 0x35c0b541dd86d6 0x1a841f885fe8eb7)))) (q (q (q (w 0x13c427981fb0e52 0x1a9c35483350666 0x6b418087408bff 0x12941c28af6835b) (w 0x151e2a3816a894b 0x15c2297c33f0a5d 0x1dd668d846d1e82 0x3e6a3e2c2fb15c5)) (q (w 0xd8c4fa4921800a 0x27d60028aa69283 0x2be24a2c35f1289 0x27dc5484aa78056) (w 0x2b8e4fb8b309523 0x313a4c7c507131d 0xd8c48f4af986d2 0x26561b18994923f))) (q (q (w 0x20924ddc0531375 0xac384482586c2 0x1dee097877a8e13 0x2ee21b0c36116dd) (w 0x14c18c4b25800e 0x154e02985528633 0x10222ec36308b9 0xd7c38340418cd2)) (q (w 0xd8e1b18b2086bf 0x3402383c0d50f3d 0xea4150479f80a6 0x232633488c88543) (w 0x5aa590c4d11c09 0x4dc4f940c5818a 0x35ec0ed8f5893e7 0x341a598c38712b6)))))) (q (q (q (q (q (w 0x2cf62368f711732 0x2da66108389192d 0x105a5b7c93d18b9 0x345a5ccc8d71932) (w 0x40c3a14bb98686 0xe842c44c3f954e 0x162668c88488743 0x22944558a07159d)) (q (w 0x2b3e36486649157 0xf561ea875702c5 0x1d5e40680b710b1 0x33da627c3531301) (w 0x204264ccce903b6 0x1c923a1ce590e86 0x21b25ffc32517fe 0x226442d880f17ce))) (q (q (w 0x3d840b14be7907a 0xa6c32048119022 0x73c5ae4cb388e2 0x230e46f88c296bb) (w 0x1c1246fcdd71145 0x226444688a70d12 0x33462148528997b 0xb4c143c2a5050d)) (q (w 0x2c0443d42a585aa 0x18dc364883710ce 0x14c44414cdd80a6 0x21e443f88871012) (w 0xbcc374453190fa 0x211c40188430fd2 0xbce41e883f1066 0x247a374c7611189)))) (q (q (q (w 0x1e523f4cd6f1822 0x2c540b147638ec6 0x200e461883c8f2b 0x21e43f7854510cd) (w 0x75c60d454590f6 0x20da461c1a713b2 0x225a2a2c0530a8a 0x30c05349d989fe)) (q (w 0x33b60da8a48962b 0x3d0a4ecc9d91115 0x33de309860f084e 0x8ae2e7822b0bad) (w 0x12d425e82f505ed 0xbde1e78fa885eb 0x182c20a83710b01 0x12d620e8945033a))) (q (q (w 0x241e784ef0835 0xb5c43d8caf1582 0x5ac029852909f2 0x31405f8008897b) (w 0x12f620e84bc817f 0x106420e86d50f19 0x4cc4d78a490046 0x13be43e805302d2)) (q (w 0x182e20b8a451539 0x13940c483530bfd 0x2924444841b0102 0x2a3c25e80211b3a) (w 0x24305887d02d6 0x2aec52445ff9ab6 0x242ff813309d6 0x12f41a445ff9ab6))))) (q (q (q (q (w 0x292c4cd887d0312 0x29146ce8a490102 0x5ac05f8a7f151e 0x12f632088848693) (w 0x5a4277855f0949 0x106c27483ed0832 0xd240998a490046 0x7943da8dc6894b)) (q (w 0x222412a887d068a 0x107401184f91336 0x296449388d714ca 0x3f425283cd1ba2) (w 0x47c40f813310ce 0x2b0400443498692 0x158c2ff43498692 0x5ac05f802114b2))) (q (q (w 0xd246ad80090c16 0xd242758b48817f 0x2fa1a4c9af0262 0x220a05fc3491abe) (w 0x134425343499afe 0x2d141e98bf2894b 0x3a2a274c92d08da 0x13be2ac81610846)) (q (w 0x38122afc37b1879 0x9940c945ff895e 0x32946ef460b84c2 0x3b2320c29908e2) (w 0xc67540ed84fa 0x21fc64e88868f6b 0x296c6d8499b9106 0x296e1da840a9497)))) (q (q (q (w 0x21ac0828e611039 0x7bc3ea481d9cb2 0x2a7640e8782951f 0x38c2484c9090af9) (w 0x2aee44187ef1822 0x1ba644a86e91159 0x2dc25a4caa900bd 0x1ac1af4b71800a)) (q (w 0xf9c2e1406b83da 0x7142bf41ed87be 0x15bc3f341cd839a 0xf9e5b08e0687bf) (w 0x2fce23284c5094d 0xdfc6de8d0317f5 0x33645c64bfb8ade 0x64a5c6c4650fca))) (q (q (w 0x21ba64ec2b9046a 0x217a652c8710ace 0x8c3da45fb8bf6 0x25123dac25519c2) (w 0x3ba44334cd983de 0x1c6c58082d319ff 0x14c2aa80530dd6 0x202442a80b71936)) (q (w 0x3c01a8edc9a03 0x52c04482d30a7e 0x1bac36c871b12e6 0x19144da86710f96) (w 0x12ec02986a91112 0x14fc67f4089816e 0x2dc029871b05a6 0x2246e883488f97))))))) (q (q (q (w 0x1f2c3b88161083a 0x221c25d8d0110f6 0x2264048c9b10aa 0x120a3e5c0530aa9) (w 0xb4c00780670732 0x25cc0a580e701ca 0x1f2c37586d90e36 0x14c0b0855907ca)) (q (w 0x213412180b70976 0x221c40480530112 0x35d2044cc9b10aa 0x2c4c0b540e580a6) (w 0xe6637e81f881cf 0x1612241c95d1975 0x165c798458580a6 0x173c38185d68db3))) (w 0x2b241c18f568e07 0x12e7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(13,109962371203209),(19,7305658334849832984711),(20,9150666050926625734753),(21,516155),(22,1974396),(25,4612122900030191558685),(32,1035928528602734689),(38,1121499123834839191),(39,1089998117309563019),(40,8264852966543722758166),(41,63),(43,1085484072322023622),(47,133605495619790),(53,3800385095994014294027),(66,1139531116342124698),(67,37782510941179011878084630),(68,74962071605560355104497695),(76,954879131560116373),(82,1089987120515678387),(84,10183021592041931055122),(95,120410416210079),(98,87421510426759),(114,138553095626840),(115,936862532618076299),(117,837765749569536138),(118,37783396492986988307603485),(120,1085468127255675049),(121,1139539913509134509),(124,15100780560),(125,7416487435122425118868),(127,1841989291971141638),(128,15089576277628300705802),(138,824256600089084042),(156,837756402579759239),(159,69519064483545852848431127),(162,12765583798204147130397),(165,1288063580369010710),(166,102815008792711),(167,1121523314097250473),(169,37782879903088132489469969),(170,1288063580368977934),(171,856725236946700783730016108570),(175,8671005645374336917638),(176,193520556769360),(177,1288063580369010702),(178,10551816850382935736334),(179,1585329197751664657),(192,1117019163707097185),(197,222104838832168),(204,13208413748962376736809),(205,37781108826483329887191071),(209,10847144907794660253719),(210,30829600828698431366184966),(214,1121499123834757255),(221,1085496716705276043),(230,1612345298024603689),(236,932342440987377799),(238,139102919499930),(246,1630361895557537869),(254,851248505401106459),(255,129204361732241),(256,73148646198826344638726174),(266,9298240006267967193133),(272,7707625169460437423097580949741640),(273,128452353101016640017219596),(275,133603213631566),(276,2039932),(277,1058470170803470504),(281,9298240006267967332491),(283,138554573168781),(284,3383358),(287,4612194984015327379516),(289,2891838),(303,9150638968851158327395),(309,131953275027600),(310,2039904),(321,17531416866987303042629638),(323,34456525938062699905761286),(324,83017288900622),(336,41210976806738123073608841993915646098),(338,51509897184882402690535419521808809990),(345,1292583126337929242),(346,66497856869826268782346380),(347,134702188298408),(349,414381199000584218),(354,127558852403335),(357,11142617080943813640206),(363,87419563778139),(377,5030631862445970836599073125040158),(378,4464512927989814886425),(379,986402131270672523),(380,2103172047373022330904),(386,102816082665626),(387,8634058098081557733406),(389,1116994424628740273),(390,136351858475160),(391,3449203),(396,1089999768120098866),(398,1414163272303001642),(399,1414163272303001626),(400,1414163272302936090),(401,102816753819818),(402,1414162721943142426),(415,1094478076094898315),(420,131955220553809),(426,1094503917571063974),(428,1085496716705521803),(429,3394610777814538248221),(430,409861654910853134),(431,463901001343385614),(432,15090724712026491559950),(433,34155733468823774910734358),(435,4427619444241717592088),(441,67797402372312750923445173886997069834),(444,1837524727892598790),(446,132505044328583),(448,24181431311156688969744398),(460,14905446625006609326090),(463,1058466323519627465),(464,131957033328807),(465,1558296054712582170),(469,87421510303878),(472,1135026963334570077),(473,138548934877277),(475,3440702),(477,12765628834200420605963),(478,32039633624114613744893967),(479,127005875372207),(490,27808651527887142542065678),(492,8634062630277010899082),(493,851283145722814619),(495,1094503917570711699),(499,74962256293718160569720998),(500,517946946456313882),(502,13893214406),(508,9335142475223409205418),(509,1558296054712647754),(510,127008761045127),(511,1139513521673158810),(516,1504246261309063238),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(528,1837530776011939919),(530,563003285104476189),(535,1747449987371507729),(538,66499000698567076326113426),(542,8855473083357954695207),(543,123709286916303),(546,15100747806),(552,1080987069898670224),(553,1008923428546789520),(558,4243188036147985244189),(563,1013423729303273619),(576,307045703955184262902547415102),(577,73450914353572713774268550),(578,119303521927230),(579,73148498570856949995421830),(583,1558295504352788506),(584,12766200861180406939674),(587,15100682264),(588,1062978719843836079),(589,14564352207),(594,136903291773078),(601,1837521980254421017),(602,59489078611643519304379446552884011050),(604,15828279275231048753166),(606,124258908258418),(607,129206173704365),(611,123709890978009),(614,1121529362753642697),(621,111829881506892948152139803),(622,34086941016078),(623,1771099121151404851217),(624,4612231017210124419128),(625,1288061931101593622),(627,133055739748507),(628,1094503916833038552),(631,15054128499941815550031),(634,990912328102002771),(645,1837521980522823709),(647,1873559573903409231),(650,37480131907821365445066780),(660,53332488618046),(661,12987156414964926521435),(662,9335147005211651268781),(663,8965964399369407094918),(664,74962256289213462839754808),(667,279253966913945622),(668,3023201),(669,136901480038553),(671,11437499272096421175318),(672,15100747792),(673,29319845686886377174810646),(674,981897980947972240),(675,846779544954421395),(676,43433863667734),(679,544999332492329016),(680,118761349963800),(681,8855085730906832756774),(682,3539006),(683,1080987069696835665),(684,193520556802136),(685,1589869078779486234),(687,132505379922121),(705,138546586230899),(706,32437673631758),(708,9297870661063897899023),(720,37783396483989687744757812),(721,4206235996809310306327),(723,891425031574052344718489616454),(724,8338468814851498491950),(730,8597218681173656813736),(734,120410617757789),(745,132502896558225),(756,990912328102273183),(757,61147003124512628533347499552801423432),(759,109412029908202684592807978),(764,1058458625931436205),(765,8634112154473641828406),(766,8892375592454766067885),(767,133605360722009),(773,98967926202513),(780,6936818045462168944774),(787,940939013525403965817992208413),(788,104576326593708772664172570),(794,3407934),(795,3506238),(800,1094503366204514451),(803,9335038906177552965786),(807,2072688),(809,3473470),(810,921139219441970303187357958226),(811,9335174031210079281335),(817,460569614185615187195867635847),(818,428),(827,1288116359007485966),(828,1117019166458962054),(832,1089990970483851399),(836,9298240005718076661856),(841,9150688574425945243852),(846,827043686533867342118183862342),(847,1085496714557874315),(849,10551816859179364335633),(850,100957333674368742474727496),(858,213856219643910),(859,8043492070650799120522),(860,216055242899462),(861,218254266155014),(862,213308745809960),(863,222652312666118),(864,224851335921670),(865,224853617901608),(866,129204361674891),(867,3481969),(868,3514655),(869,3547451),(870,123709890977992),(871,1058470171944280203),(874,14094090329),(875,3350807),(876,886401642377635721902182293551),(877,8965964399368870363290),(878,3350811),(880,8855446083207043825808),(881,3383583),(882,120410416455815),(884,74962256262181963698995262),(885,3547423),(886,9298276032309361516649),(887,220455571390504),(888,3187043),(889,3187015),(890,1085496714893582504),(891,71032730812578761746538634),(892,3350823),(893,3186987),(895,3350827),(896,218258695880776),(897,4766925866810822756533348409401358),(898,3984978655114472964138),(899,1035941176275222675),(900,264946674421302480245042307086),(901,32438948806682),(902,1094478076094660755),(904,2892087),(906,15101272268),(909,3547447),(910,138544975421531),(911,123703447691379),(912,32989308665882),(913,544759813427198308464242081834),(915,14020088512500852293692),(916,136355885244595),(917,3285347),(918,3099395317538511470598),(919,1824026575072108616),(920,3394610777814538117142),(921,1090000867430719627),(922,224306009833544),(923,11585118278274758623261),(925,1837511533753065478),(926,1103511116020621519),(928,1121499123901980838),(929,65892212823396703455666190),(930,95659592130575),(931,3481935),(932,3514703),(933,113813010260060),(934,3187027),(937,132505379938449),(938,3383643),(939,8043600154838469697559),(940,50031738740758),(941,100615985512583),(942,3514715),(943,842272098110210202),(944,508960090113040446),(945,1634856696474230806),(949,6715326496793754263686),(950,1099011914909311159),(951,3948017612972844769342),(953,36573880323514957748928556),(954,8966171582544116768918),(957,842272098110136459),(958,97318524297328),(959,4612122917624391122975),(960,3481959),(961,34086941048854),(962,1504253408134668358),(966,53332220182590),(967,3416427),(968,3481963),(969,4612194984016132833342),(970,29319698112933787498397710),(973,1058466873409667279),(974,37480832969660159670714408),(975,1116992773346967574),(977,193529079595088),(978,1040455772025577647),(979,109415387251655096578826282),(980,8634062628076712738963),(981,2072672),(983,13355924648408021327914),(984,3416435),(985,1135037413930393772),(986,70730646931628243549544618),(987,3039585),(990,13892198471),(991,4612194984014522073136),(993,115461137359001),(994,100617461899411),(995,3449191),(997,432),(998,9298276025712023183453),(999,133605831188693),(1001,4612231017210392854588),(1002,32989308600346),(1003,1974368),(1004,4243233078742872473638),(1005,118761350283287),(1006,563013732344234046),(1007,522480785270915134),(1008,4464634540575601393744),(1009,4464634545523806371902),(1010,133605831123122),(1011,133605830647955),(1012,594273484366512356833978736666),(1014,355814610286403609),(1016,842273747041992851),(1024,1288059732078313497),(1025,76170591758951444814364702),(1026,74960116147105199498666038),(1027,71031291808897980798419078),(1029,132505043869767),(1032,86446239720617420114878478),(1033,1094477526070411414),(1034,106394622792125097779667036),(1035,119857237205085),(1038,8043618172539943247899),(1040,409861653031788558),(1041,86446239720617420114878486),(1042,2066283055127776673814),(1046,8892339543313627709486),(1047,96768768565387),(1048,12483739711),(1058,4543690597877144389958563132596246),(1061,6715398548333900587023),(1063,13577938674006771957840),(1064,73450877460084016599351430),(1067,8486430115490425069607),(1076,4665414777546453007189362027659311),(1082,118757322809415),(1109,599233709661082646261868773414),(1111,10551803352778528759833),(1114,116010826260627),(1118,1085487920612253835),(1121,8966176068551893704873),(1124,623994928667391393435467890744),(1126,8966158071747785162956),(1127,95667176218673),(1128,37783101309046415067316241),(1129,14832836817),(1130,1139545412208287850),(1131,13893189833),(1132,14093590551),(1133,84122774159498),(1134,3473467),(1135,9298212975317508284491),(1136,111227595520068409375907920),(1137,11142342353119804121105),(1138,1139513522008703144),(1139,9150621011627119288416),(1140,9150621011629736509529),(1141,4612194984015730008106),(1142,129206509478033),(1143,3449209),(1144,8855446076609772716209),(1145,1094503917638443206),(1146,7708172341677700124820318760296474),(1147,14564294809),(1148,481918149437308975),(1149,68010120971495980710117514),(1150,13872496542763753201752),(1151,2892063),(1152,1032515441575152628214060523546),(1153,436899197003194397),(1154,4243233078743140909098),(1155,279249568330498086),(1156,886396504000112935318688727112),(1157,3088695),(1158,8966176068551625236614),(1159,132503433502889),(1160,463901001410535438),(1161,12322933991431280402446),(1162,15637799081),(1163,436899196801892378),(1164,8929061901822569136263),(1165,3099395317540793450536),(1166,355818457503285265),(1167,1771099123350428139534),(1168,1035930730914758803),(1169,4464621029226359275576),(1170,15503843478),(1171,1058466873409683663),(1172,129207314800794),(1173,9150675063626660593871),(1174,133605428519114),(1175,10268844060),(1176,119311240388806),(1177,128658296430691),(1178,11745411115),(1179,13208904651218371756102),(1180,4464621029225822404656),(1181,127008089776263),(1182,116562259992721),(1183,954876934080757899),(1184,1288072927291629590),(1185,129205167055014),(1186,11142297321521979711530),(1187,193528878342224),(1188,1040455772629557383),(1189,1094478076094898346),(1190,2482463),(1191,65287528696793287098974222),(1192,108205613165563492789141574),(1193,4612208498113751253054),(1194,954876934013632657),(1195,12322934001327489499150),(1196,11142315338119512449038),(1197,1044962120431952007),(1198,1094477525801844870),(1199,9298167922280885215325),(1200,123708951281809),(1201,12282224794),(1202,1135043461982617785),(1203,14020088512500382261301),(1204,4237642543515028428393852329292736487647207468),(1205,14027399318),(1206,508963937866727472),(1207,76171477315281164759916679),(1208,4169432578454475628561),(1209,1058472920522285190),(1210,10536878104),(1211,121504357154906),(1212,5111781311527983705351631355232316),(1213,10268442652),(1214,1044962122311065775),(1215,1094443435035156509),(1216,8965964399368870273158),(1217,1139513522008596634),(1218,3514721),(1219,3449143),(1220,3357663246472329019406),(1221,85770296074299),(1222,2892123),(1223,37782879876059936313393181),(1224,3416379),(1225,2547774),(1226,86446239720610822038478870),(1227,102814874558598),(1228,132506587684998),(1229,13577920662914648899632),(1230,127007553347786),(1231,8486326530506415587462),(1232,1139531116141191322),(1233,3481903),(1234,11437814525719537303574),(1235,1135043461982617789),(1236,1094477526070509718),(1237,1094477526070542490),(1238,986375739971616902),(1239,120407194820742),(1240,4612208498113751007292),(1241,10588710351726105116694),(1243,133605361385622),(1244,563003285641347101),(1245,1089999768119722022),(1246,3547439),(1247,96768768712843),(1248,1040432131183337622),(1249,139103053766856),(1250,3416445),(1251,1121496924475826326),(1252,213310893555784),(1253,116012369920151),(1254,103366643826827),(1255,56221876731642479375466634),(1256,120409073901718),(1257,842269349062525062),(1258,8633913996643820191879),(1259,102815008776326),(1260,9298140911124588765262),(1261,102815008735371),(1262,355818458577100826),(1263,1085468127322824838),(1264,9334894775043940892811),(1265,98416693690502),(1266,1139547611231699122),(1267,1094504467595583658),(1268,3383631),(1269,4169401058206027399182),(1270,3416411),(1271,1094503917571162290),(1272,108203104070562660382826534),(1273,986391134678147211),(1274,1035948324644380819),(1275,990912328639307915),(1276,1044962120432017583),(1277,127005875364010),(1278,14020520895449146466411),(1279,522480784197009458),(1280,13208413754460270542886),(1281,8633787858466026315806),(1282,932341340536184971),(1283,8634112177563386011744),(1284,102816619421830),(1285,10551947467966604615705),(1286,127558852329543),(1287,14295441555),(1288,9150666050929377599622),(1289,9335146978823103701131),(1290,76171182126839191989092411),(1291,1135030266030686301),(1292,11409866798),(1293,1135039063399211180),(1294,1080987070167130256),(1295,127007553347719),(1296,1099011912359174291),(1297,932336392398241927),(1298,8486484158686758821927),(1299,1139539913039519898),(1300,87421308977286),(1301,10671546506),(1302,13893156945),(1303,102816753819802),(1304,8633918497494601515146),(1305,112163474841735),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,13872496542762679066649),(1309,9298275992726473170974),(1310,91277847263391892178780174),(1311,1612380482732572742),(1312,100615985488010),(1313,2744382),(1314,114363102060679),(1315,13651153631026661179442),(1316,1053944579131490442),(1317,3948017612972643303450),(1318,132505379938511),(1319,1094498418536603798),(1320,13208332681418425950255),(1321,3579082731499056414794),(1322,14020088509751603503133),(1323,129207784136843),(1324,129207314800838),(1325,12322906976431257542670),(1326,111225640025575111036100625),(1327,31131869213123432016953358),(1328,109413219557511),(1329,129205167063215),(1330,1139531116342493384),(1331,115462613680263),(1332,120410080764051),(1333,990912328639144083),(1334,76171182140359338062487722),(1335,12685009069),(1336,11745444009),(1337,945869731268804746),(1338,11585118260682304167978),(1339,94909975052706117683920943),(1340,1585335794821455960),(1341,4206235996809310306322),(1342,75264598230903135491145862),(1343,1058466323049865370),(1344,11437733460926311882774),(1345,824257699667894444),(1346,10551893428619366809617),(1347,1094498968963555482),(1348,133605830877331),(1349,15101190342),(1350,136349642858551),(1351,481918149437284378),(1352,1053963273782313099),(1353,14094229639),(1354,121510129402006),(1355,1035943376841785478),(1356,10671497240),(1357,120408805466246),(1358,65893320069447217167196182),(1359,12322906976431257542726),(1360,481939041164967978),(1361,14094508182),(1362,118761148981398),(1363,1288061931101593614),(1364,133605361270938),(1365,13577366650333239574576),(1366,121510129442966),(1367,132505044336841),(1368,1058470170803527855),(1369,113811735699591),(1370,15503843530),(1371,123709286916174),(1372,1058469622188712090),(1373,111230030490288337657126959),(1374,581900130816564151434351984796),(1375,120410617782426),(1376,14698143891),(1377,12765561280205473407007),(1378,1843324),(1379,1058469622188753101),(1381,1040451924406165709),(1382,1080963428250878096),(1383,287),(1384,1040451924539949206),(1385,136351858401432),(1386,100615448576138),(1387,102261762416683),(1388,12323397862743259406350),(1389,12282159242),(1390,240187269025021027455676391430),(1391,1094498968359362743),(1392,133056142303399),(1393,990912328639283339),(1394,1974392),(1395,118761148833927),(1396,12322785372643577421855),(1397,1585320401255915597),(1398,1585329197751697425),(1399,4612122917624525439038),(1400,127007620407462),(1401,1099011915513651410),(1402,136904298872982),(1403,8634067138824709456076),(1404,13490135175),(1405,8080516178031825715357),(1406,7505387856700126030729720984199195),(1407,13356005721448725102666),(1408,1288079525166702614),(1409,104576031436796394391986205),(1410,134702725243050),(1411,8929061901823307538601),(1412,7785453852792479875210),(1413,127007687565462),(1414,12765709902292852490266),(1415,9335146991469098057834),(1416,1013413832088191132),(1417,114363102093451),(1418,7748434236364347834515),(1419,120960977428627),(1420,32039412254177976394006534),(1421,1139539913509396685),(1422,1139539913509298381),(1423,13577312604388663763017),(1424,1121529912576123015),(1425,13577312604388730871887),(1426,73148682898672905106964619),(1427,1585333595798102089),(1428,28110587807869520008265734),(1429,8966135552099978002614),(1430,1040451924338589843),(1431,184174707966032),(1432,9150666051477992497287),(1433,2351166),(1434,1058448728715944075),(1435,1013430326843285711),(1436,563003285842886718),(1437,56221766037669437796352171),(1438,1094501717742182550),(1439,1058459725509836934),(1440,1094503917638443174),(1441,1117024664621220021),(1442,14497235079),(1443,113813010128967),(1444,1094496219311980698),(1445,186368428949510),(1446,132506252337354),(1447,481917599077490714),(1448,1585329197751697487),(1449,14093590599),(1450,10671497244),(1451,8486331036855090659496),(1452,127005338452103),(1453,8855491084563197567006),(1454,100617193595030),(1455,8929264587446643253417),(1456,1040455771153162409),(1457,1121523315976364201),(1458,1121529913046130869),(1459,1013430327245922507),(1460,9150666051479267434631),(1461,1135036313881665675),(1462,1098993770350174322),(1463,116562125267079),(1464,1094501167113879699),(1465,1080992019110232231),(1466,100617260753031),(1467,563003285842821182),(1468,1058466873409683661),(1469,8670983144970466771151),(1470,94012271190042),(1471,9298276039463033012434),(1472,4612231017211466842174),(1473,101717107900569),(1474,986403780672577675),(1475,8707921672962785788108),(1476,98416425255046),(1477,127008090243279),(1478,1094498968560287878),(1479,83571004678233),(1480,10551893428619366842385),(1481,100615985512586),(1482,981886983818403975),(1483,1094475876803010707),(1484,130306356666570),(1485,916142128071627735384957280306),(1486,120960976576539),(1487,127007687368839),(1488,101716571013289),(1489,1085481321395085451),(1490,416),(1491,8966171583096624423118),(1492,76171292834334579537576138),(1493,9298240006267967471818),(1494,8855419042361449373723),(1495,53332488683582),(1496,111225787599529900205940815),(1497,76171182131347190535807180),(1498,10067058771),(1499,12765709898993713274909),(1500,14020088509751536082989),(1501,517946396431958042),(1502,1085494515534741673),(1503,931039717331005828323848421448),(1504,118761349963929),(1505,1058470171138973835),(1506,1666456664415027250),(1507,8855419053355559501905),(1508,109412398870107956041179215),(1509,114852565094406983399596124),(1510,1089990971088339142),(1511,1094507216374653129),(1512,136904701657289),(1513,8855364983771751915550),(1514,112163474890905),(1515,76171477315286115515269330),(1516,1094504467595583690),(1517,139104530219221),(1518,118760544854169),(1519,127558852616358),(1520,1139544311555612853),(1521,1058470171944542347),(1522,1085496717980950733),(1523,67707889516604968001536096),(1524,1585329197751664719),(1525,120410684342406),(1526,134154512908402),(1527,1630361895557636173),(1528,1139531115805499549),(1529,133604958216342),(1530,1058466873409265803),(1531,1058466873409495179),(1532,129207314800841),(1533,1094503917571088522),(1534,129205167055017),(1535,29319845686884729182568474),(1536,127008089751687),(1537,1058449279075737739),(1538,8929066404872709161106),(1539,12322780866295170981919),(1540,1139544311555645621),(1541,37783101309056311812931632),(1542,1058449279075721355),(1543,10268893322),(1544,131951059410991),(1545,13577366650333038387277),(1546,959380531895984263),(1547,14496194583),(1548,133605159592083),(1549,1094477526137757862),(1550,139100906021032),(1551,121510733349021),(1552,127008089825415),(1553,118761148637319),(1554,8486322008206566809616),(1555,8560329705972183711912),(1556,8929061901822569136274),(1557,1085496717980852429),(1558,16711885004),(1559,127008090022023),(1560,1094495670428213395),(1561,8929070911221921120426),(1562,17531343052985563827470346),(1563,347),(1564,911193692718559914615343013959),(1565,8486344547104015343750),(1566,132505379922118),(1567,2213875024314985848846),(1568,1094498968963309715),(1569,911200040096166688525549699102),(1570,130306826453197),(1571,986403230916870298),(1572,1094478076094898330),(1573,1121529911972421813),(1574,73450729886136926427529384),(1575,9335146978822566682758),(1576,127558852821199),(1577,1058466323519676623),(1578,9335110971468507898056),(1579,71032730817082911062605962),(1580,8634058125027982229642),(1581,117108257144966),(1582,13960339591),(1583,15503851727),(1584,986399382491603098),(1585,34155733468823776722804767),(1586,129206576603275),(1587,3099404326940413845510),(1588,8486430115495793778730),(1589,127007485943947),(1590,13960339531),(1591,36272091640008665385730100),(1592,121510599155912),(1593,1117024664621293736),(1594,1103514964244193426),(1595,7707625170669437038695704552898632),(1596,133605159788691),(1597,136905506963669),(1598,8966176086144348250259),(1599,1058460275534569670),(1600,1062978718434410635),(1601,13960339657),(1602,851282596369686674),(1603,13893156939),(1604,1094477525197996179),(1605,127007486197895),(1606,13355924648406880313355),(1607,1089990971155439762),(1608,1058470171273437386),(1609,127007485812883),(1610,500916249596007452945182734355896176640080),(1611,9150666051479267909830),(1612,1040455770481967273),(1613,136351656902713),(1614,130304812982440),(1615,9298167939323516395550),(1616,113260301246486),(1617,1117024664621359281),(1618,8634112156672665083962),(1619,74962367014719950362837190),(1620,116008611299462),(1621,116009685147786),(1622,8375664079363223412871),(1623,10671571079),(1624,10604437530),(1625,133605830910099),(1626,856730678146176996341057290266),(1627,3383355),(1628,123708346933398),(1629,1058448728716075162),(1630,5111761502069503500065462410526762),(1631,1094503917571096746),(1632,14020088505352482938909),(1633,13892763783),(1634,13892837511),(1635,9003105598140983894171),(1636,1094484123408851079),(1637,133605495578802),(1638,1842004685268148230),(1639,1824007878944710662),(1640,436899746691923985),(1641,851283146058317978),(1642,102816485294234),(1643,69291121041790809157195973726378098714),(1644,91277847448039477437923375),(1645,1058449279075868826),(1646,119859250970646),(1647,1094503917571219669),(1648,1035927981598785670),(1649,109413152407687),(1650,124807925784691),(1651,120960977551507),(1652,1044962122311000233),(1653,1053962173465280650),(1654,8634116660276319305863),(1655,8929066404873044705419),(1656,10671571091),(1657,128106460790951),(1658,1121529913046163637),(1659,7464550728467797728579036809797680),(1660,103366643761299),(1661,10551947471814895312910),(1662,1121523865061097589),(1665,118760544723082),(1666,15975159617400802197518),(1667,133605360877718),(1671,120410416431258),(1672,8966135548799832473746),(1673,842273747646120104),(1674,1053944579131490459),(1677,133605831172274),(1678,133605831172277),(1679,8966135553747634798738),(1680,23575750664013640577925126),(1681,1040432681274695830),(1682,936862534161784971),(1683,9298276039463032750258),(1684,8523413684433464967302),(1685,117111881121927),(1686,9298226489421435928732),(1687,1135039063399309484),(1688,127008761307302),(1689,127007821758663),(1690,8523413689381267292294),(1691,1666447868322136114),(1692,599232499111764944048062873734),(1693,8855274904080005603375),(1695,129204025663563),(1696,11437526291494759424041),(1699,11437499272096421175334),(1700,8154370701173376368779),(1701,15638012054),(1702,1067464173972308107),(1704,10067058759),(1705,13651396827605965365330),(1706,127008090169494),(1707,74961665912330613857386646),(1708,13893181590),(1710,1040455769877831815),(1711,120410416038027),(1712,13892198475),(1714,8486511180284925698087),(1716,123708950929547),(1717,100616522227758),(1718,129207784546474),(1719,927828394320977935),(1720,13577312602188029493265),(1721,6288294709540321106910483858055195),(1722,1135026959375073342),(1723,8264843959344266731547),(1724,1085496717980573866),(1725,127005405601927),(1726,73146875099735434166681735),(1728,13577731441903123890273),(1729,1121530461661241528),(1730,113260301246479),(1731,164378196393990),(1732,17531121683048928624328710),(1733,10671571082),(1735,842272098110234792),(1736,986399381686542483),(1738,96768768680071),(1741,842274846889312426),(1742,96768768532615),(1746,132503232192687),(1747,1058466873409249419),(1748,13577348635934797389872),(1752,12765628834750780792858),(1754,990912328639144093),(1755,1117024664621359272),(1756,13355929156955920621615),(1757,9298140884736309698590),(1758,1094503917571219657),(1759,1121523315976298665),(1761,614090803558139179633424580776),(1762,5030631863957386563715866889134251),(1763,193520556802128),(1764,76171477315281164491440278),(1765,56221839824645732097507474),(1766,981901830581215370),(1767,8892398125847945208020),(1768,129207314809039),(1769,5829855740962542395422),(1770,134704335896755),(1772,9150404784419448447030),(1774,133606300934298),(1776,9298212923639857995875),(1777,102816485187731),(1778,6936818041062713122950),(1779,9298167934925336166493),(1780,1062978719373934731),(1781,13208386729564038815782),(1783,65893947393870761792094364),(1784,828762948495466634),(1785,13872496542763753201720),(1787,134156727894235),(1789,15100796956),(1790,1094475325906346131),(1792,13356577678601401155626),(1793,87421711769690),(1794,133605361385607),(1795,9150666051479267508390),(1797,1058472370967634059),(1798,8707921672960638042284),(1799,6789226074074862731402),(1800,120410416078987),(1802,10671497312),(1805,9298240006267967209642),(1806,100615985512595),(1807,990912328102273181),(1809,1058466323049701515),(1811,132502896590993),(1813,6899906541816393212043),(1814,1094477526137757831),(1815,6899911046515666509959),(1817,127558852329607),(1822,9298240006267967250602),(1823,120410617364555),(1824,101167352135827),(1825,1040432681274720431),(1826,114363102224523),(1827,10671595544),(1828,716158660535656537),(1829,13208413754460270772262),(1830,101167352037511),(1832,1139513522210095258),(1834,133605361016971),(1838,8265123242997524987979),(1843,93695994235173915207327791),(1847,9298253512116429856951),(1848,1135043461982658745),(1849,8966176086144348184711),(1850,1135036313881682090),(1852,12987070839973862924305),(1856,109412398870107956040917039),(1859,14496981139),(1861,1837537373954220104),(1863,8486448143090188738710),(1864,222109000056931),(1865,1040455772629491847),(1866,1085494518957334697),(1867,15089702393262884872232),(1868,9150666051479267565734),(1869,1842038771873669164),(1870,123617277286611945135743031),(1872,129207314800711),(1873,1914089222441812010),(1875,1058466873409659027),(1876,36573585112556085078188038),(1877,100617126535303),(1878,127008090218646),(1880,1751932692720738310),(1883,1085496716705767594),(1884,1085496717511073962),(1887,1751930493697449994),(1888,299598718729367594470465421318),(1889,117581244339748101895807014),(1890,73450914547254989904527560),(1891,3911169165217732329512),(1892,8195009592078595304595239553302568),(1893,1823983689688825871),(1895,1062978718233125037),(1897,103916131229862),(1900,103916399558813),(1901,9298001285247925452954),(1902,27202970889757340920266758),(1903,11812519982),(1904,3288653839),(1907,66497856824778177679360139),(1916,102816082665617),(1917,1085496717980688557),(1919,100617059377297),(1920,113259361722383),(1921,8043343419422468980767),(1922,9298140877039728304144),(1928,981871590655615111),(1930,133602945179801),(1935,851283145454321821),(1936,940910601039015841510602686524),(1938,9298212975316300472413),(1943,98967926169768),(1944,108203104088588605979025455),(1945,614090803558139169737283010694),(1950,10671595536),(1953,9298240005716868702286),(1954,9298276039463033053394),(1955,76171182131336742020923531),(1956,9298140900131283918875),(1957,11585118260681968443421),(1960,9150593986187239162008),(1961,8117553796212875042955),(1962,1058470170803527819),(1963,129206509420683),(1965,120411020255379),(1967,127008157368527),(1970,111225787635561995961163824),(1973,1040455771018895529),(1976,1094495116645810315),(1978,10551974491763392094230),(1981,842273747645841542),(1982,74962256293718160435437736),(1986,13208765039629923311714),(1987,6936818041062511763590),(1989,133603012305043),(1995,79172421296209),(1998,9298240006266692165771),(2002,76171182131347190535807123),(2003,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16362c6867b192d 0x26d666f8dbd06dd 0x1cf453f8cc70ba9 0x371a564c469079a) (w 0x1f3c3b28db50766 0x14c56485710472 0x1e32564c46910fa 0x27dc05080090bfe)) (q (w 0x15c43e787e5150e 0x11a443e841d00a6 0x7941388bfe8bff 0x175431f80fd09f2) (w 0xf3439e8a7f124e 0x107456488670bfe 0x14a22ffc46910fa 0x2a4c004463f80a6))) (q (q (w 0x164431f83b31862 0x107427689f70822 0x109440f441190fa 0x10740298411183e) (w 0x17fc234888910fa 0x1aa430d86150d62 0x104643c8441149a 0x21f42ffc0530f19)) (q (w 0x27de20e86b10c37 0x3c0a530ca611465 0x20bc713804b188e 0x5cc41b8a610012) (w 0x27dc25d8809141e 0x14c22687530896 0x1ac443e8621083a 0x1aa444486ad110e)))) (q (q (q (w 0x2c448e88368897 0x113c1ce896b17aa 0xe763f7887900a6 0x1074226c05316ed) (w 0x2224358887d089f 0xf241ce496b8d52 0x12ec27c880909e6 0x25ac43d878d0a52)) (q (w 0x188420e8053105e 0x112c356888710fa 0x18c206439d8d62 0x12ac0b68371106e) (w 0x12ec40f8809181e 0x1e342128749095e 0x1fbc43c80530c6e 0x107443e88871112))) (q (q (w 0x1ab4358844b073a 0x277c42a439d8d52 0x5843b488ef1472 0x21f435688870976) (w 0x10446ba43c98d62 0x12ec1e48645110a 0x14c0048a0f1012 0x221c358887d083a)) (q (w 0x1ab420186a91112 0x18841ce8a4d182a 0x343c5bb887a8793 0xf2441782510096) (w 0x188420e8053073a 0x1aa444486b110fa 0x129c231887a873b 0x1e3429484af09fe))))) (q (q (q (q (w 0x21f420e83c980a6 0x104635488890d62 0xbdc40484bb1ae9 0x114c2088a2b0192) (w 0x21f4354805306d6 0xbde35688870d62 0x32440484bb0f19 0x12e2225c88700a6)) (q (w 0x114e3c68665095e 0x293443c8f010896 0x1ac443e841d05ee 0x14c1ce884d0d5a) (w 0x1524058845285ef 0x21f420e887908a7 0x21343f780610d62 0x104225cc053073a))) (q (q (w 0x18425c8a4d0512 0x1fbc029839d109a 0x104602984248513 0x207c358887d083a) (w 0x2224144883705ee 0x112c1e442898d52 0x361422942f79112 0x1d4c43c82f7106e)) (q (w 0xe7442682890892 0x1ac435686a910fa 0x205a144c41d00a6 0x125c43e42f782f2) (w 0xf260be881e873b 0x114e07e8271169d 0x11a409c8c1f124d 0x2aaa25cc36b1252)))) (q (q (q (w 0x1d023a9c8831822 0x184421467d8cfa 0x77c68947698ff6 0x35f2477c2e705d2) (w 0x10dc3c6496b800a 0x34ac2578b6f0fde 0x220c43e8ae701ba 0x277e35680530d5e)) (q (w 0x21f43f781671105 0x275600189d493ef 0x1fc2530c0dd14cd 0x17523f8c009026a) (w 0x30ea533c3d11c8a 0x98c1274ac98006 0x31e25b7c1b103f6 0x4e233fcf8b0cfe))) (q (q (w 0x13cc1d8413981ae 0x63c56643b189f2 0x1a6c0248334959b 0x163a5bbc9e7197e) (w 0x2f560da82530c3a 0x18ec278869516fd 0x1a563f38473150e 0x3572543cf451689)) (q (w 0x6d474c4bff803e 0x6dc1f382e6982b 0x163c0ef8e0687cf 0xeb40f085b883bf) (w 0x30ee2578b44875b 0x3a42536ca6d0ba1 0x7bc4ac89451d96 0x3b2c1af856a98f3)))))) (q (q (q (q (q (w 0x96c35e818b0de2 0x7bc7408c7904b2 0x34a42508d1098f3 0x1dec1038cd2997f) (w 0x19452d477b9bca 0x331e33a8af294b7 0xe0c628861f0831 0x34d400f8cc299a7)) (q (w 0xfb41b74cdf9a62 0x340605b8b0099ff 0x2afc06c80d31359 0xad24d6c46d167a) (w 0x33fa15ac29d190a 0x26341fd4c858706 0x2e2c2328c84931b 0x2d741588f2e99ff))) (q (q (w 0x34261258e0f05d2 0x342e4538a4b1119 0x5540a5805b1d61 0x38f4531402b8056) (w 0x2f8c62b405b8412 0x1e0c047848e98af 0x343631b875d021a 0xebc27c8b2f0815)) (q (w 0x13b2597c4f709e2 0x1b8c1d78765128e 0x2cbc07e81630702 0x251e00f89428703) (w 0x361a212c4270849 0xac44e04b2f811a 0x106c0258cea9a2f 0x6c40d980409a33)))) (q (q (q (w 0x94c67984189a57 0x106c57085d699e7 0x76c0e7859095c3 0x31fe21c8c7e9a7b) (w 0x4526a1c1b31285 0x35160d989fb0416 0x279a6a7ca431225 0x76c79781930462)) (q (w 0x6cc5a0828d077e 0x2b546144d5b9a8a 0x27ec1058f2f0516 0x35146a181b3160e) (w 0xa2e42683bf1ab6 0x13dc213808710f5 0x20dc357888910fa 0x21e44b184a10d4e))) (q (q (w 0x105a56ac0b10f4a 0x8e43d08613083a 0xb1c33485a915aa 0x25f42ca857700a6) (w 0x94c12b828b0aea 0x20da2d4c84d0366 0x15544b186eb150a 0x187c3f7841710f2)) (q (w 0x16a4703861384d2 0x11c0258c290162 0x2d7c1298a49000e 0x25f40d9805310ce) (w 0x16a6426828b0aea 0x23bc6f28f6b1b39 0x7ec193832d1a26 0x15d44be81b30b52))))) (q (q (q (q (w 0x3e1a2d4c84d0516 0x81c6c780091da6 0x240608ad28c3f 0x12c30948ef8426) (w 0x14c0ef88ef04a6 0x2d8430f80b112fa 0x16a44e08e430042 0x6cc14585750f4a)) (q (w 0x3cbc1294613909a 0x390c5b081b305fa 0x213414585750b52 0x23bc023861292fb) (w 0x845b0861f12fa 0x6cc2d489c11c86 0x213414585750f4a 0x36922d4c84d13f6))) (q (q (w 0x184e72183bf051a 0x187e1b880531a9d 0x27e430f838310f1 0x1fbc441826f03b6) (w 0x6cc12989fb044a 0x258c33b461f909a 0x12ec0b087710dd6 0x21e43eb80530852)) (q (w 0x221c3f7804718d6 0x184c17d88090d5a 0x64c14689c10162 0x27ec112861f04ce) (w 0x21342d481b304a6 0x99c0c9828d022a 0x27ec12982250c3e 0x184e2d4884d0366)))) (q (q (q (w 0x20dc1c1806310f1 0x2d740ed80db13f2 0x20da0edc1b304a6 0x31ac06d887900c6) (w 0x64c14689c1022a 0x27ec129822503b6 0x21340d987ef0c26 0x1d8c3d741db8b52)) (q (w 0x395455a887b10f2 0x219c4fd81e50096 0x36c56d852f106e 0x3b4c145888116ea) (w 0x77c2b289c10162 0xa3472182fd0366 0x98413281930b52 0xefc0ed884d04d2))) (q (q (w 0x14c26e41db909a 0xefe084881e844b 0xcd2309c3af15f9 0xebc0f284f313fa) (w 0x187e2ed8aff0b8a 0x1c0413c845b0c61 0x1e743cb87990d6a 0x87c0e586090bda)) (q (w 0x241c1c980390022 0x15544de8deb0492 0x18d43d886530f02 0x9e62b38aa107c6) (w 0x26c21f1c3450fa5 0xdac2af445b8c8a 0x19de5218a9e8bdb 0x2a12380c5671791))))))) (q (q (q (q (q (q (w 0x1c82031c06315b2 0x135c4ff4763868a 0x191413e87d307d2 0xd561aa888489af) (w 0x13ee27d84fd1391 0x1e5e49e8c8306dd 0x31e20cdc1ef0335 0x1e4413e827304f6)) (q (w 0x1554329819b137a 0x1e7668d88848f33 0x20223d2c9b509d1 0x97452f48ef816e) (w 0x25f603088c71172 0x21a24d8c51b09e1 0x9dc18f48699a76 0x349c442433d867a))) (q (q (w 0x27e631e88849383 0x1d7a4feca9304a9 0x1d7e1048cd517fa 0x221252fc17b11dd) (w 0x2dc44424a859912 0x1c3434b89a695ab 0xa6c3f3863d0fca 0x2c1e36a85588c7b)) (q (w 0x2224440845b1105 0x24de49b888296c3 0x19865eb866115e5 0x2dc61e78c1f1ea5) (w 0x196612806510ad 0x211a4f3c9e71109 0x11b44424c6b9ba6 0xa36146888488db)))) (q (q (q (w 0x2212148c2911109 0x196c44242938526 0x197e32f88848cb7 0x221231dc63b1109) (w 0x2574442456f8ade 0x15d6312857492bb 0x221231cc6391109 0x189414f46338c66)) (q (w 0x11d63128474853f 0x221232ec65d1109 0x119444248d591aa 0x11a6234888488cb) (w 0x2212235c46b1109 0x11c4442447388e6 0xa5e14b888488e3 0x221232cc6591109))) (q (q (w 0xa64442429b8536 0x1cce31287328533 0x15ca554caa91109 0x2b7c44245738c4a) (w 0x2dfe5bf888495bf 0x2212486c90d1109 0x2c3c44249a99352 0x2f5e5eb8884961f)) (q (w 0x22125e6c6251799 0x2f3c4424bdb97b6 0x23ce4798884979f 0x22125cbcb971109) (w 0x1f9444247cf8f9e 0x31e663d88848fcb 0x22125eccbd91109 0x329c4424c4d989a))))) (q (q (q (q (w 0x133631284cc98f7 0x2212618cc311109 0x189469c4c839a3e 0x329e68e88849913) (w 0x2212614c6251851 0x2ea444246578cae 0x33d667a88849753 0x139a677c62519dd)) (q (w 0x1c3444244e78c4a 0x288651088848e1b 0x22124f2c9e51109 0x37dc4424d1b9c0a) (w 0x347e71688849a3b 0x22123b6c76d1109 0x306c442494b9296 0x312e62588849837))) (q (q (w 0x2212688cd111109 0x39cc4424d279caa 0x26de4db88849a73 0x221269dcddd1109) (w 0x30244424d079a0e 0x350e73788849813 0x221263ecc7d1109 0x2f844424b6596ca)) (q (w 0x35166e4888497c3 0x30ca6a7cf151109 0x18944644c338c4a 0x24ae312892a9193) (w 0x22124bcc62512f1 0x3b144424af395e6 0x35767b888849ab7 0x22124ddc6251375)))) (q (q (q (w 0x31044424a899512 0x358e3128fa69883 0x2212340c6250d01 0x18942434a4f949e) (w 0xa8631282a0890f 0x24624b7c96f1109 0x284c44249198c4a 0x2d7e3128b5e9427)) (q (w 0x22123f3c7e71109 0x2604442405f80be 0x2cae59588849303 0x22125d3cba71109) (w 0xcfc442492d925a 0x1b6e36d8884867f 0x2212296c52d1109 0x306444248cd919a))) (q (q (w 0x25fe4bf88849833 0x2212428c8511109 0x29f444249ab9356 0x2d065a0888494fb) (w 0x2c92624cc491109 0x89c4424b258c4a 0xc663128318844f 0x2212480c9011109)) (q (w 0x14bc44248139026 0x30163128c048a5f 0x22aa647c625191d 0x1dd444248ab8c4a) (w 0x2c8659088848eeb 0x80259ecb3d1109 0x189402742018c4a 0x31d63128c74809f)))))) (q (q (q (q (q (w 0xfe2664ccc91109 0x313c44243f98c4a 0x13a62748884989f 0x22125a4cb491109) (w 0x32cc44246418c82 0x230e46188849967 0x22125bbcb771109 0xf7c4424bfb97f6)) (q (w 0x26d64da888487bf 0x25aa65fccbf1109 0x33fc442496b8c4a 0x120e241888499ff) (w 0x22125c6cb8d1109 0x18940524bf397e6 0x19fe33f8884814b 0x2212543ca871109))) (q (q (w 0x12e444249ad935a 0x1a5634a88848973 0x2212663ccc71109 0x18945704d679bfa) (w 0x16a631285a895c3 0x2212312c9ef1109 0x1e9444249ef9996 0x18f631e88848f4b)) (q (w 0xb2a330c6611109 0x19ec65142cb919e 0x129c22b82ba910b 0x2ebc29484af178e) (w 0x1f451188cf997a 0x288e0f2805304de 0x7ec51181d9119d 0x954129894303ca)))) (q (q (q (w 0x285c35680d901fa 0x1a9c02986af029a 0x22620ecccaf0266 0x233e0298baf0576) (w 0x2a4c2578a2388ae 0x285c0ec80231a06 0x53400186a70d5e 0x766657813301fa)) (q (w 0x15c40fd8c090325 0x288a651ca6304a2 0x2a4c2b084af01fa 0x8c6818caf0266) (w 0x8c43504a238006 0xca414887290326 0x285c651824b11ca 0x15846478a2309f2))) (q (q (w 0x8c0d48d031526 0x5340028003036a 0x7660ec8caf0266 0x30ea125c81710f9) (w 0x21ec5d782bb08ae 0xe14675432990fa 0xca2651c0031447 0x92e02980fd0496)) (q (w 0x158425384570921 0x328c31b875d0496 0x53402981d91286 0x364657813301fa) (w 0x21fc3d3887a829b 0x92e40b8db083b3 0xcd2194cc8f1525 0x292a2b0c70d13a6))))) (q (q (q (q (w 0x223d3c0530a0e 0x4ac0978a4b829a 0x332e23683d89947 0x292e6518cf11495) (w 0x124c0a882bf015d 0x11c425380a701de 0x29e069829b0e1a 0x292c4ed814d0ef5)) (q (w 0x317c50a40af9946 0x9bc3df816f083a 0x2bc43388891106 0x6440c782571102) (w 0xd1447a832081df 0x21e2084c1090a0e 0x371c20e84291a4a 0x207c0b882d710fa))) (q (q (w 0x1f443ae89910212 0x8e431b86350eca 0x53605788671062 0x21ec07782690fde) (w 0x220444480af1062 0x9f4356879e81df 0x326c54041518162 0x54469386ad04aa)) (q (w 0x261c06480b110ce 0x5460578831076e 0x220c1378c0b1c29 0x3bc05f887902a2) (w 0x2224418818f0322 0x3be12b8881015e 0x21e446881511105 0x22040578831017e)))) (q (q (q (w 0x53443d415184ae 0x3bc30587ef02a2 0x1c12077c8811112 0x1ab443d88830bb6) (w 0xb4c13e8c9b1552 0x21e41db898705aa 0x7940258195156a 0x3bc417825104a6)) (q (w 0x222441880b10192 0x3be44080af10ce 0x21e443d87a7103d 0x249407e81310236) (w 0x220444480ef02d6 0x536676800881df 0x5c43f78cd110f9 0x42440f816f05ae))) (q (q (w 0x18dc3ae82390fa2 0x2bc43386351322 0x544560887a82a3 0x28ac4928879029a) (w 0x2224418888101de 0x11bc56840ef815e 0x29e443e412d825a 0x1c94443898515ea)) (q (w 0x129c39b80ed095e 0xf7c051881f04fa 0x4b443d816b0232 0x28ac05788671112) (w 0x3d403e802e829b 0x942c883a91a7a 0x6d41c48c2104a6 0xbe515814d0012)))))))) (q (q (q (q (q (q (q (w 0x46c40f834507d1 0x2bc433816b01fa 0x12242ae8d2c80fb 0xf4c27984f70baa) (w 0x222440f873710f6 0x3d610580af10ce 0x5361e98d4909e5 0x12bc214897310f1)) (q (w 0x21ec16b8a791b8e 0x5c43f7887d029a 0x22240b480f502de 0x26144c8820b0006) (w 0x2c416a87190e26 0x219c444827d00fa 0xbc3628195015e 0x1f42b78b6a80fb))) (q (q (w 0x2bc41880ef005e 0xc1058ce0805f 0x3be668887880fb 0x5aa07ac627103d) (w 0x12c128411b8236 0x3b9a0a6cab50012 0x159c7514151808e 0x223c44881698ca6)) (q (w 0x263c40f429b80a6 0x592190c88110f2 0x165c6f541659366 0x21bc7988852868b) (w 0x9f418c449390e2 0x3cc442a455d90aa 0x2d3a305c87f1102 0x14c242470d84fa)))) (q (q (q (w 0x1c661b48f50890b 0x326a3bdc51107c5 0x2845f6482f82ea 0x25ce02d8c2691eb) (w 0x14a24c7c56f00b5 0x1ecc31146878d0e 0x1ece224841719e6 0x9424d9c0611221)) (q (w 0xefc43d49db83f6 0x285608289dc877f 0x68e16881a3059d 0xb460018d331a51) (w 0x244c2bd859110fd 0x26f43a485950596 0x14c2aa863712da 0x10ac42686051822))) (q (q (w 0x2746834a4b8fde 0x29e6641879d0fce 0x12ca540c0530295 0x1ad427d44b38d82) (w 0x2bd61b889129583 0x32f2641c9150325 0x1f344564ca380a6 0x207c28387d28f9b)) (q (w 0x221a65ec88910f6 0x262c4444b6196c2 0x33463428e031317 0x7e2676c5db02d1) (w 0x132c5e04cf3843a 0x25ae06e896a9783 0x3743404d2d8052 0x26ce12e89b29a93))))) (q (q (q (q (w 0x15a4c6c98d1b8d 0x10622f6c5ed127e 0x18426e493f927a 0x35f602987ef1aeb) (w 0x20da159c1130565 0x33fa6bec0b11afa 0x2c02027c04f15e2 0x123421f42b38566)) (q (w 0x207427c8159030e 0x30dc22b848f07f6 0x2bc619d832f10f6 0x60471586b112f1) (w 0x29bc341819304de 0x89c19789e118ea 0x16d40228af119ba 0xb7416d841914e2))) (q (q (w 0x1244fd825104aa 0x2b9c00483cf0096 0x35f4426809f093a 0x106c1d780cf00a6) (w 0xcbe20180b1106e 0x27c24e8ae70011 0x21ec15988668b6b 0x115c16c80b10672)) (q (w 0x1241e783af106e 0x16d4025841b0b6a 0x165442742d98836 0x1343538683175a) (w 0xc3c3188a070052 0x8e41db87830f42 0x14c02782e104e2 0x127457384570162)))) (q (q (q (w 0xb862458465083a 0x22a445285971155 0x2dcc3418181115a 0x13fc43645b5832a) (w 0x52c15983fb1e92 0x1e84375875510f6 0xacc439414b8f5a 0xce40a5884f113e)) (q (w 0x24ac62885950d4e 0x14c17082dd0b6a 0x127457384570162 0x11942ba848b083a) (w 0x111c49e84490886 0xb641d788370832 0x12c1e883cf065e 0x2b9c004841b0092))) (q (q (w 0x21b20a5c09f093a 0x52a16cc8990566 0x3cc43fc414b8942 0x1ffa170c7eb0fee) (w 0x55403087690f7e 0x110e4be87fe865f 0x22ea197cb33065d 0x217c3fc88b11366)) (q (w 0x262c433432f865e 0x122e12e84de888f 0x371a221c44310c9 0x263226fc7f51e0a) (w 0x291420d841d075e 0x1d5627f85b58042 0x24fa3d6caef1111 0x122a3dfc4650942)))))) (q (q (q (q (q (w 0x20ec3f9889f144a 0x1a4e34989f88917 0x106a3f5c8d513f1 0x27c3f9c0cd167e) (w 0x1d6424547ff8942 0x64a179c2f310d2 0x9ac18681e301e6 0x213e35382f31812)) (q (w 0x21164548d651089 0x211424587550885 0x110e42680b11006 0x9ac18681e311c9) (w 0x213c17985cd0c72 0x2c442684430d4e 0xd5400c87bf08ae 0x293420e841b003e))) (q (q (w 0x12841f6836f074e 0x1ffc06f8c5d08ca 0x95200cc09f0296 0xa743f541e38b9a) (w 0x78c12985bb159a 0x78e2328c5d149a 0x1434435802b1391 0x3c143648f4909fe)) (q (w 0x18dc3c1878d08fa 0x2f9c0f188030a52 0x7c3df80b100a6 0xdbc1c6841d0836) (w 0x317423284a107da 0x1ffc06f8019128e 0x16d200cc09f0296 0xae41e883b1b76)))) (q (q (q (w 0x128404f87f3030d 0x78e04f88da830f 0x3f419b81591039 0x8dc0c8829f0f06) (w 0x15cc2e88e1b14da 0x203456e886a846f 0x1e347a487550a1a 0x2c402987830a52)) (q (w 0x9ae05882d90016 0x1dfc27e84b31031 0x9d40c542d98f1a 0x333c6b9825b04b2) (w 0x216c4548d65128a 0x21ec68683fb05b2 0x1d744de871b006a 0x18dc2aa84dd0f06))) (q (q (w 0x14c1358947109a 0x2292135c00b0162 0x9ac44d88b90eaa 0x2c4029823703ca) (w 0x12745e68489091a 0x61c62e8449083a 0xac250841b075e 0x27c0a581e301be)) (q (w 0xb6211bc4570032 0x13743c18d0d006a 0x2c400580530b6a 0x1832135c41d10fa) (w 0x8e43ef87a10d0e 0x9ac44f88991146 0x34c42c885650b2a 0x115c029802b046e))))) (q (q (q (q (w 0x112420e8cab0032 0x106c1d7818718ba 0x27c0a581e301be 0x22441b402b8942) (w 0x1e340448c6a830f 0xac353887d00a6 0x78c06f8c5d083a 0x3d5c00c809f0296)) (q (w 0x662508a590942 0x16543ef8cfd0ff9 0x1fe41708567068a 0x6741db87c71366) (w 0x2263b481548057 0x1c6c0ce89a50055 0x35d43fb402b8aaa 0xac42584dc83c7))) (q (q (w 0x2c4426808903c6 0x18dc364849d08ae 0xaa404882828057 0x1f7c3188afd006a) (w 0x17ec00584dd0f06 0xedc187800910be 0x1722044c6350f1e 0x142c5764091926a)) (q (w 0x22ec4538edd0d82 0x9fc13e80910ff2 0xc3c11c87650c62 0x24cc31a878f076e) (w 0x2c26e8783006a 0x14c2ba8d310162 0x14c01580890012 0x135404f84570162)))) (q (q (q (w 0xf041b7838d075e 0xf3c6558d3108c6 0x52c00c85751396 0x118c2508c3d08da) (w 0xae23184a1127e 0x9f40f28c051069 0xc3c3c786310b92 0x20fc1db86351406)) (q (w 0x34c401588331082 0xebc27583cf1956 0x14c23685751396 0x640a5809f08ae) (w 0x36ec4a988488057 0xac2508cea8113 0x346412a40918032 0x2164159885283c7))) (q (q (w 0x334c68c8250846f 0x3382135c5751a6a 0x9ac0df82a99a32 0x33bc69a81be84d7) (w 0x1240bc8a9d003e 0x10641358a1d0836 0x14c681801f01be 0x27c41b814b0162)) (q (w 0x12845e680190aea 0x208a0dfc02b093a 0x1b24029899502f2 0x37c0f1884d0c6e) (w 0x20dc05880530006 0x6fc01584a1013e 0xdb462c814b0032 0xac24e84a1179a))))))) (q (q (q (q (q (q (w 0x12c60241bf8032 0x106c029878301fa 0x27c05881bf0122 0x6fe41b84a10296) (w 0x1840368c250549 0x14c564884d1096 0x1d120f1c3130062 0xd3c0c984df0356)) (q (w 0x1140ac834b06a6 0x106455a841d009e 0x13743b2871b03c6 0x14c11c85550f06) (w 0x12740588179024a 0x37c25088370056 0x6fc04f814b0006 0x137438d81e284d7))) (q (q (w 0x78e02985550f06 0x1194135893f0309 0xcba135c4a1037e 0x3e5c44142a59822) (w 0x21341a982a510fa 0x37c074826a854b 0x3a604f814b0006 0x2b2402582a50669)) (q (w 0x4940298c5f082a 0x12c31c833684d7 0x313c0f18ab505a2 0x9ac1fa853306a6) (w 0x49423285ed0006 0x317c0f1417982f2 0x14d41e283f512aa 0xac05880e902f2)))) (q (q (q (w 0x6fc23288370032 0x52c00180df0942 0xaa442640e9813e 0x14c31b86c9132a) (w 0xc6c55041798006 0x1c6c16a88671102 0x31442b287830aaa 0xebc1d38195046e)) (q (w 0x14c20d8c85009e 0x119449e817908ae 0x127405880e90832 0x6fc41b80190056) (w 0x66048814b0942 0x2a2a015cb370831 0x6600c80918942 0x24443e40e981b6))) (q (q (w 0x14c35487ac8297 0x115c51583cf10f6 0x5e600c814b075e 0x6fe00c80d91951) (w 0x21ec64d8aef0451 0x78e22b80b105a6 0x21540f1819d10fd 0x21320f1c3b7130e)) (q (w 0x14c0f1822999c2 0x78e00c80d901d2 0x34d41d388f10299 0x1c446e3423798a2) (w 0x56454684f905a6 0xc2404c8a6f1b06 0x2b34137818910aa 0x1074029814d14e2))))) (q (q (q (q (w 0x360c225409988ca 0x1e5c04c81b903a2 0x15d4319846519fe 0x13c20e8195046e) (w 0x27c05881e318be 0x127406c80e90122 0x39e2027c019037e 0x13a048caab0a72)) (q (w 0x1241e280450096 0xebc0df83cf07a2 0x2132022c1790296 0x324022404f817e) (w 0x24200cc9cb0032 0x13144984045886e 0x1946824091893e 0xf62032c9070aaa))) (q (q (w 0x38bc3a0409988e6 0x3ab204fc19105fa 0x30b405fcb8b0032 0x35ec3108a1e81d3) (w 0x15e62980568297 0x34741b784950f49 0x5362b78bcf17ca 0xf3405f838300ad)) (q (w 0x2ab4058854280af 0x6e626480be82f3 0x16a0dfc3851261 0x32640c941d18d4e) (w 0x263c1048c0901e6 0x31fc38a40f38ade 0x15bc0798a7883c7 0x13e420e8178846f)))) (q (q (q (w 0x9ae2f98ece82f3 0x9ae13580f10325 0x2672152c26704a5 0x24c2154c0bf11a6) (w 0x6b40c942b38982 0x1634681409f813e 0xc1aa856f0d62 0x2ea420c83d6835b)) (q (w 0x2dac2dc8c7306d2 0x75435886af0d56 0x15bc694835511e6 0xdac5eb41ad835a) (w 0x35e42fb86af18f6 0x15bc31d84bd056e 0x279c1aa88f303aa 0xb7434942b788ca))) (q (q (w 0xdbc6e784ab0b5e 0x279c6b689b5056e 0x6b447983550ade 0x16e41b48ba8856f) (w 0x2d945f087e51b9e 0x12c5ec822b051a 0x23cc0ea856f056e 0x340a0d6c1ad06aa)) (q (w 0x6b41aa856f192e 0x34ca0d6c6af0d62 0x7560d6856f1ada 0x25cc68842b788ca) (w 0x129c70385b905ba 0x279c3588603031a 0x1f941b58d6d136a 0xadc357856f03aa)))))) (q (q (q (q (q (w 0x9440c68dc2856f 0xa6435886031c7a 0xdac6b689e7056e 0x1abc2b781d50fca) (w 0x11c400441d58d56 0x1abc5eb8389056f 0x2f6402586ab035a 0x320c67442d183aa)) (q (w 0xa4c6e28b3b0326 0x243400486af0532 0x1f945c386b1070e 0x12c168836b06da) (w 0x7540d6856f17b2 0xb663588ba885a3 0xb442e586ab06da 0xa3461342e183aa))) (q (q (w 0xa72179c56f031e 0x2d04179822b035e 0x63c6e5422b8ade 0x8ac1d085b903be) (w 0x63c6e141df8ade 0x8340ef89c11a8a 0xe24238800916d6 0x17c43578bd70942)) (q (w 0x1aac0d6856f06de 0xb840ea82d10b96 0x1aac1b482d8835b 0x6b40ea82d10b96) (w 0x1a40888162835b 0x406059810083ab 0x1b6a0efc1ab0549 0x24cc55042a59e3e)))) (q (q (q (w 0x1eaa168c5bb00a6 0x135440f835b102e 0x7bc1908889076a 0x277216cc4030b76) (w 0xbce43c82e180a6 0x18c20a4c1491295 0x1642184c57d10ea 0x30046558b090b56)) (q (w 0x3742186cb450712 0xc6e5d983cd1922 0x8341018e2f0011 0x11bc06a8ad08643) (w 0x139454a432f8e0e 0xd6e57c836e866f 0x2d021b5c3cd1551 0xea462843a18b62))) (q (q (w 0x35459643a7817e 0x13a456387148753 0x2c6c4da43c588da 0x35521ebc56f136e) (w 0xada1f6c36f136a 0x294a15bc4a71802 0xebc43e887b0e3a 0x6b463d85f117b2)) (q (w 0x11b433d8c7b0d52 0x26d447984ad08ae 0x30041c48bfb095e 0x6ac0c943fb8006) (w 0x110e3548dc51c1a 0x2ebc3c68501178d 0xda43548dc48897 0x26142808b068913))))) (q (q (q (q (w 0x19b43f087c9178e 0x56440f887d0dd2 0x64c2d688310d2e 0x110c5a085950912) (w 0x2bcc14980970c86 0x11c46598a89097a 0xadc00484af0fce 0xfcc1e583ef0d4e)) (q (w 0x35b42fa8bd90786 0xf5c1f681ad06d2 0x25e1fd856f17b6 0x1c2388b8d17ad) (w 0x2d0c11542938ade 0x63c79943d7853a 0xfc410583d71382 0x11941f683691ada))) (q (q (w 0xa4c004856f1a22 0x119425343d787f6 0xf5a1f6c9b507da 0x17c400483f11eaa) (w 0xfec14983ed0ade 0x35bc3818bac87af 0xfbe2ab8c110fd2 0x8ac7b581e10106)) (q (w 0x15bc0d689c10326 0x78641b884d00a6 0x1cc124894d1021 0x269c161815110f2) (w 0xa3470389f9032a 0x258c41b81e1031e 0x213402985f107ae 0xfdc63280431692)))) (q (q (q (w 0x82c102820d17b2 0xa4c00480470096 0x35b40f2836d07f6 0x64a0a8c56f07da) (w 0x7862b78b6316ca 0x5ac04183ef106d 0x64c1d081cf03a6 0x73e2b78a57035a)) (q (w 0x36143a183d510d5 0x20dc50b8447103a 0x196c4fc816b056a 0x7846888457039e) (w 0x213402985f107ee 0x8344928b490b9e 0x10c1e5820b040a 0x35b40f2800714ae))) (q (q (w 0x5440d6856f07da 0x11c466341cf812e 0x5440e78009056e 0x1e7204bc09707f6) (w 0x25c6938d0713c6 0x15bc1fd83ed1ada 0x163431c84ac812f 0x24920a8cc010712)) (q (w 0xe4433641cf8162 0x28020e9c59d0afa 0x197c57941e186e2 0x14c52142058cc2) (w 0x9c432189f88457 0xad602989928527 0x2fb2121c0530485 0x14c11c42b78cb2))))))))) (q (q (q (q (q (q (q (q (w 0x75475f84fa8473 0x1e345d786c90846 0x19da161c0530c6e 0x14c2a684fb0722) (w 0x188c35486008743 0x2f7a1e5c18d04ce 0xe241aa43d59a96 0x24aa00fc3fb003e)) (q (w 0x2ba21aac0bf09a2 0x14c29b422b8456 0xfb62b388ba87af 0x25a1f7c053175d) (w 0x115c5e243f181a6 0x19fc5878e7087e7 0xa643208bed0b76 0xfee2388c19172e))) (q (q (w 0x129a211c0530f05 0x14c12344438186 0x9160298244848f 0x552124c0530491) (w 0x14c0b1415580a6 0xb4e02982d282c7 0xb52167c053059d 0x14c57742d580a6)) (q (w 0x122e02984e08913 0x153a246c0531671 0x14c1db449f80a6 0x12ce0298652876f) (w 0x2e42260c0530edd 0x14c67d44c580a6 0x137e029879289bb 0x1f7a270c0530fb1)))) (q (q (q (w 0x14c3f144e580a6 0x13f602987dc89d7 0x2342280c0530fa5 0x14c4c4452980a6) (w 0x14d602989048a67 0x245a29bc053120d 0x14c48e453980a6 0x120602984808a87)) (q (w 0x248a2a6c0531191 0x14c4a9454f80a6 0x15f602989708aab 0x1d822c6c0531371) (w 0x14c49c459180a6 0xaee02982ba8b3b 0x20822d5c0531701 0x14c55045af80a6))) (q (q (w 0x16d602987048b63 0x22aa028c05300a1 0x14c4ff45b980a6 0x172e02987948b93) (w 0xd722f6c0530dd1 0x14c685435d80a6 0x17de02986a28be7 0xe02300c05312d9)) (q (w 0x14c686438180a6 0x109602984248c43 0x302a319c0530f31 0x14c26b463580a6) (w 0x9e6029827889af 0xb2a31bc0530ced 0x14c03142cb80a6 0x116e029845a80c7))))) (q (q (q (q (w 0x19231cc0531979 0x14c3bd406580a6 0x3be02980ee8ca7 0x22232cc05319d9) (w 0x14c1f1408980a6 0x596029816487c7 0x5a211fc053047d 0x14c51e416980a6)) (q (w 0x19860298b608cbf 0x1a1a0d1c0530345 0x14c50a467780a6 0x5e602981788cf7) (w 0x112a0eac05303a9 0x1c6c169405380a6 0x2184426843d0f96 0x5260a489aa8897))) (q (q (w 0x198a343c20d16ed 0x4e448c4663815e 0xbe163802e8273 0x1a4e05f8c8f1615) (w 0x16164338585103d 0x21f2351c3cf11ad 0xc7c39289851b8e 0x1b3427c80fd10ce)) (q (w 0x9c420e8a65088e 0xfd41b7849517da 0x10d435183cf082e 0x100c1138007024e) (w 0x12566af846d1c22 0x21b2351c4af0f45 0x14641e80511aee 0x1422dec5bd0c7d)))) (q (q (q (w 0x129c05885bd01b6 0x118c33289850d46 0x1074526846316e2 0xf3c5578b4d082e) (w 0x16f62db85fc80a3 0xf3c02881371a1d 0x3e740ca89ba80a3 0x106c4fd825506e2)) (q (w 0x11c0288495079e 0x107411e86108bfb 0x17546e88aa70bb2 0x199436388810d92) (w 0x207c46e87d5151e 0x21344418867106e 0x111c02883cf0bfa 0x357c098804701fa))) (q (q (w 0x17f600c8c8880a3 0xf3c003800309ee 0x49c6af46a3892a 0x4dc6af405180a2) (w 0x30b4508405180a2 0xaa428d855f0956 0x13cc00c836f0c8e 0x4dc5c289a103ba)) (q (w 0x77602883cf0006 0xf3c27982a90d45 0xe94251455f83ba 0x139c4e1837b0832) (w 0xe942fe84ec874b 0xf3c0038003156a 0x157c0ee8051092a 0x6545f189ba80a3)))))) (q (q (q (q (q (w 0x11c4fd82550ae6 0x14420d8d0f06e2 0x6f2028c3cf092a 0x24f40c241bd831a) (w 0xf3c0988127082e 0x7745028a1c83bb 0x158c1e78ba3082e 0xf3c68783cf082e)) (q (w 0xe9620e863e83bb 0x1fd46b2806102c9 0x18fc41e416582f2 0x64450d88bd02ca) (w 0x2a54138829d0162 0x2dec28f89ef09f2 0xfdc42a892d08da 0x37442b98b99083a))) (q (q (w 0xf3c0038be30baa 0x3f40ee884d00a2 0x357c0988137008e 0x206c2088848808f) (w 0x13843fb4165907a 0x5942fb87f9184a 0x118c53286650d92 0xdc420e8a4d14f2)) (q (w 0x106c5a688d7082e 0x3f402883cf117a 0x357c0988137024e 0x77442680470ae2) (w 0x11c2b88a78824f 0x5e60288d5f026e 0x13820c8c05110a9 0x67436085990e76)))) (q (q (q (w 0x1c34439886f0926 0x340c880b91102 0x108c36487c702c6 0x100c0bc8665076e) (w 0x77442680fd0062 0x357c09b8047024e 0x1c3453c412780a2 0x15c44198841106a)) (q (w 0x21340288047024e 0x4c409b80fd03ba 0x11e1e78ab51abe 0x1460238ea70011) (w 0x13c2093c0690d81 0x32cc53c417988da 0x7766a8840c8323 0xa762a78d511401))) (q (q (w 0x1ebc2e1821d1b11 0x12fc2de421d876a 0x299c10786ad031a 0x10ec2f88eb7133a) (w 0xb8a107c3c306d2 0xf3e14b8d1f0a5e 0x14dc3d085790c1d 0x38f412743f78472)) (q (w 0xb9c0eb8192849f 0xc4e7440d84a6 0x6c44a182e70362 0x374661443b81ba) (w 0x12562b289508927 0x2dac2b28a3f04a9 0x12546a244bf8416 0x125625f80090532))))) (q (q (q (q (w 0x22021dcc3b91919 0x176c2da44bf95ae 0x147e07e8bba89cf 0xe021d2c4f90749) (w 0x2c416a455f884e 0x9e613c81688ac7 0x6f610981bd1491 0x37a22dec0fd02c5)) (q (w 0x34c09645f18416 0x353434c8d2e825b 0x2fd42f883d30262 0x17c62bc862c8263) (w 0x1b022fecd171a45 0xf8431f4647821a 0x19943a4841f0816 0x2ce05986be87c3))) (q (q (w 0x103e0378375081d 0x219a351c639110d 0x2b02366c87b0226 0x102420580110722) (w 0x10260ea810d09b2 0x2722374c4ff0b55 0x75475f82c30962 0x164a381c6650d92)) (q (w 0x1402382c1b70712 0x674169470789fe 0xaf41588bec8e1b 0xaf6598884c8563) (w 0xb4a076c0ed103d 0x1ae439c47119aca 0x122c46c853e8d73 0x1c9605882d28e3b)))) (q (q (q (w 0xb5239cc19d053a 0x3b1c316473b832a 0x24405f47439a82 0x23dc4db4091924a) (w 0x11b462288f68e8b 0x11c447a4755936e 0x12ac64784ac8ec3 0x1dbe203848e8ed3)) (q (w 0x3cba3bdca491099 0x75e129825503ae 0x2fa129c44707d1 0x2a8c1b74255895e) (w 0x221c1f188888eff 0x21321f1c867103e 0x64251424d849a 0x165c6c0887c8f07))) (q (q (w 0x30e0618ad48f1b 0x21323c9c6450cd9 0x7742c8426984d2 0x1d2443e88790692) (w 0x126c25641dd8cca 0x305c15d449b8956 0x35040fb47958846 0x3afc35f86bd0dfa)) (q (w 0xfa419e80370682 0x40c05d80b91776 0x7de13e8f75154e 0x1c0a19ec4570b91) (w 0x8e43b2875915d6 0x1e6638184228f2f 0x1e8e23780d3094d 0x2a1a3d2c06f1999))))))) (q (q (q (q (q (q (w 0x10742ff47ad88da 0x1efe08684228f5f 0x3e007801109c1 0x1f2601d803d0b61) (w 0x21323e9c2631099 0x2dbc42641fb83f6 0xc16182884c8fab 0x21323eccbfd1099)) (q (w 0x61c43e414f829e 0x1f7660a884c830f 0x1b6a3afc75f1099 0x2062152c2a5069e) (w 0x23fc2ac47df891a 0x3ce079884c8fc3 0x21323f1c7c902c5 0x2d7c7be47e99562))) (q (q (w 0x19cc4858d468fd7 0x13e427a46738b2a 0x98e13189da89eb 0x1fce44785911165) (w 0x292a3fac4330bfd 0x1d2444187ef15ea 0x304412381950cca 0x1ff63e589bd109a)) (q (w 0x5923ffc1d71a45 0x150c3f7480d97a6 0x946128884c8a87 0x17f60d985fd0ffd) (w 0x1ffe31f84050745 0x17f621180b10bf9 0xe82408cb270e05 0x2c404b481d9d7e)))) (q (q (q (w 0x208e0bd881e9043 0xa161428ecb0e1d 0x19ca387c4f90a01 0x34c462884af032a) (w 0x17f44264673817e 0x3afc35e45fd85c2 0x1e5c25b82c29063 0x2ad41e88ada8587)) (q (w 0x73c3ac4797924a 0x2fc1c181e2906b 0x3404161839c83c7 0x17f42a286eb10aa) (w 0x56c43c87cb0eb2 0xb0e43386cd10f6 0x219c2a2c83510f5 0x371a161c8870586))) (q (q (w 0x34ea41ac41f0a1a 0xb745c48b4114ae 0x15bc04b801f0f3a 0x12c4322822085bb) (w 0x149c1f7863f1112 0x1f442798b2709f2 0x161465b80fd0eca 0x16ec0ad8d8505c2)) (q (w 0x211643c888710ce 0x133c1bf833d0945 0x1914019881f183e 0x215413e86a91112) (w 0xd6c004433d90ce 0x207c0f28da71d72 0x222432280330e46 0x339c27684630d52))))) (q (q (q (q (w 0x9f444382c3067a 0x16a40c3886710aa 0x21f4161815b108a 0x33341bc433d8c0a) (w 0x2c9c603835b802a 0x32dc33287650e92 0x1c8e43c82e10a92 0x303c1868beb094d)) (q (w 0x1c8c2d4818711ee 0xcf41d783c707a6 0x219c161857702b6 0xb0c0a6887d110e) (w 0x2f741b8822a829b 0x30045f5430d8b52 0x207c6d38c0f094e 0x2024186885503ee))) (q (q (w 0x13e436489870d96 0xedc3e584af0976 0xb0c2c8863f0cca 0xd2444388670b76) (w 0x21e40a6888310fa 0x7de16e82c2829b 0x5342b78a79029a 0xb763cb814d8586)) (q (w 0xb74048c091030d 0x220c3c14d02b6 0x61c6878c8b07be 0xb0c0a683cd008e) (w 0x301c1c7835a829b 0x1d2427983af0816 0x161433280fd0a3a 0x56c6c2854905c2)))) (q (q (q (w 0x219c0a682c30aee 0x111c393418790f2 0x13e428e851b12ee 0x202216ec54b09aa) (w 0xff4004430d8a82 0x2b1c2788ae30246 0x18b422b881f0aca 0x22243228a471e96)) (q (w 0xc3c36582dd0d56 0x32dc1db87cb0fa2 0x9f444382c3029a 0x21342d4886710aa) (w 0x29e40fb8187830e 0x78c16181870ade 0x4c0d2414d829a 0x30e43c241878386))) (q (q (w 0x61c32f41a587d6 0x1524087810b12b2 0xb1c2d485fd1b0a 0x26f443c857702b6) (w 0x12c427741878f96 0x70e41a8b270e6a 0x19bc6a381c70345 0x66c0e186f91d36)) (q (w 0x66e13e86451772 0x261c0c38855005a 0x1d943e087d1076e 0x221c44088790472) (w 0x68e2bb814d10ce 0x2a9c27180691d7d 0x6940e3c5151392 0x220c2c88b510962)))))) (q (q (q (q (q (w 0x61c42a819b0346 0xb0c26a8577164e 0x220444388670aea 0x1e843b2887910fa) (w 0x1b2411c87d10f82 0xedc4c386650e92 0xea4004419b829a 0x15d40d1c949008e)) (q (w 0x23dc20e8aca834b 0x19cc2578c9b0bfe 0x5342ba82c3017e 0x21f444388670336) (w 0xb0c0cd81a510aa 0x2b6c585419b829a 0x5e20d2c04708da 0xfbc21184f901fa))) (q (q (w 0x11b42578b0b0162 0x2a4400441f7817e 0x25021adcc31067b 0x233405884af0fc2) (w 0x307c29085251546 0x11b45cf835b09f2 0xea605d8154871f 0x190c2e2856513f1)) (q (w 0x7ae0f58bb90bc6 0xe3c2238c3f103d 0x21f4161819b0d52 0x534440886703de) (w 0x76c0ad8d8510f2 0xe062368380871f 0xb0c0cd838f0692 0x56c6c2887910fa)))) (q (q (q (w 0xb0c0cd81a503b6 0x8943d28422871f 0x2ec05c86c087bf 0x2fbc0e3440b87be) (w 0x220c2c88b510962 0x102c0e188890d52 0x135453c85650772 0x1b2442a888110ce)) (q (w 0x2c9c5d2878f0cca 0x66c11c876510f2 0x21f40a688870586 0x66c0fb438f871e) (w 0x66e161838f10fa 0x1aac0cd438f8d62 0x219c0c388808773 0x131c4664187829a))) (q (q (w 0xb92271c5170a32 0xa643b0877512ca 0x2a441ad843515b6 0x2e7c2718ba702f2) (w 0x56c0c386ab08da 0x61e0cd814d0586 0x7bc22388e301f1 0x26f443388810cc2)) (q (w 0x1fac441884d0f96 0x15d40cd83b9071e 0x6940c342e5829a 0xc320c3c2c305ca) (w 0x69608188af098a 0x5ec0be88ef0a85 0x219c0cd81a5103e 0x1994364885510f2))))) (q (q (q (q (w 0x6944114187830e 0x138c5b3892c834b 0xe3c49542e5817e 0xb940a68575030e) (w 0x61e0cd82c3030e 0x1020cdc5f31131 0x124c02042c392d6 0xc3622b861285cb)) (q (w 0x22d40ca82eb0539 0x25ac54b84871ac6 0x1e842588c94853b 0x2c9c25885ea86b7) (w 0xe3e213859116a2 0xee62b982c318ad 0x348221ac0fd1251 0x106c01883af0c42))) (q (q (w 0x1456201823b19d6 0x123425884b70441 0x8e43e884ff089a 0x146658f8e8a8443) (w 0x7b60f685dd0c19 0x864211883105f1 0x170c0b4803f062e 0xaac1db87c7039a)) (q (w 0x3f427986cc85f3 0x62c05a80b28a43 0xfc18b82190846 0x7342e1816905f2) (w 0xfe15583b70f8e 0x17fc30683eb1d51 0x5c20c841d0c7e 0x165c49b857f06e2)))) (q (q (q (w 0x1e8443f88871106 0x21f41db87c70472 0x24a436640b390f2 0x18a438540b581fa) (w 0xf340f2887b0d9a 0x219c2e785d1075e 0x58a0e6c6650eba 0xdc405a8a011dc2)) (q (w 0x36a4306841d0832 0x21e405981cd0bb2 0x165c2b9887d071e 0x1d9443f88871106) (w 0x199436482390f42 0x61c01683b70f8e 0x148205acac50b76 0x207c2938085061a))) (q (q (w 0x219c07e86cd0206 0x2e943c783b7061e 0x213416188548557 0x21e46c28b270e06) (w 0xbe611c876502b6 0x13ec69084b702cd 0x2b0c0f781f30d6a 0x8e43b282d10c42)) (q (w 0x100c64386650eba 0x22040f6886705f2 0x8e43d08ba50f1e 0x24cc2bf801706e2) (w 0xedc3e3887f0b2e 0x12c40e38854802f 0x2d44593884d0586 0x56c43c8d850b22)))))))) (q (q (q (q (q (q (q (w 0x321c168416790ce 0x71c0f7877a838f 0x5c43d8167008e 0x1e3c0f6876510ce) (w 0xdc411c87a1174a 0x165c2bf8195126e 0xedc3e3887f1106 0x220415581630846)) (q (w 0x199436488891266 0x222401680b50f56 0x13c200bc187110e 0x18b422b83150e1e) (w 0xedc187864509ca 0xc545cd40b581fa 0x19142d5868d09f2 0x60442a416781fa))) (q (q (w 0x70c360840b0016 0x59c2ec81cd10f2 0x15cc087810b016a 0x1d9400b888710ce) (w 0xedc18782390fa2 0x49c27740b5830e 0x21541dc86d510f2 0x18b422b808f04fa)) (q (w 0x1d94322886709ca 0x2c41db830f0472 0xdc45ee4127801a 0x3a6c0e288550b02) (w 0x1cbc74588090316 0x19b425784b70976 0x14241a187730cde 0x16ac34689670a1a)))) (q (q (q (w 0x1f443e0864510ce 0x7161db87c70472 0x70c03482810d81 0x7340f288790e16) (w 0x49c0e285d90ba2 0x2d42118163001a 0x219c2b9822110f6 0x221c00b864510fe)) (q (w 0x199436482390eca 0x1f5c30285bb030e 0x213475882f2816b 0x104696800b15ce) (w 0x272439a8e9b10aa 0x304c25884b70bce 0x165c3d08867038a 0x12bc11c87c11be6))) (q (q (w 0x61c43f888309d6 0x49e44380170c8a 0x17942f382f512e9 0x1b34081881f02ce) (w 0xc3c11c87d110ce 0x189c4bd4167876e 0x8e43e8886710f6 0x19943e586cb0eba)) (q (w 0x21e42628540838f 0x2ecc21c8dd0839b 0x38c40481c7039a 0x49c43e81670846) (w 0x2d444184eb1be6 0x1914342887f0ae6 0x8e43e08887002e 0x2d60c386650d92))))) (q (q (q (q (w 0x43c18a8b290a01 0x19b42848772824f 0x108c05886d50ab2 0x1042f0800b024e) (w 0x1f043b2887f038a 0x8e43e886451772 0x1f5c22b886704ee 0x1f040e988810aba)) (q (w 0x139443f83b70f8e 0x191405a83191266 0x219c44380170472 0x176c01f4127830e) (w 0x49c44186611be6 0x1e3c05a89331102 0x219c11c8ba50f82 0x1914342818710fe))) (q (q (w 0x2d4200bc887002e 0x2d6213803f8812 0xb9a093cae70081 0x37402041679a56) (w 0x71e0588d06838b 0x2dd4173828d03ad 0x75a0d8c0dd0362 0xba20e6c1671a56)) (q (w 0x73669581cd051a 0x75e0ff8eff0325 0x2a5c24a84570edd 0x1f1c332875d0362) (w 0x2d2c23041b1876e 0x12bc175854e83ff 0x9de23689b71d1e 0x11c2368a610011)))) (q (q (q (w 0x275442642819882 0x12bc27c84e88587 0x1e6a179cbe916a2 0x2c36042f9883a) (w 0x2132186c0410386 0x140c0ff43159d56 0xed46d88621091e 0x58c006875d00d2)) (q (w 0x7fe21186650d92 0x13fc24684af0f29 0xf1427c868e862f 0x1e745f685710c86) (w 0x26444e2831f04e2 0x7140b343b988da 0x23dc552836e82cf 0xa340d381928873))) (q (q (w 0xee2146c2e305ce 0x1ffa1dcc36b01fa 0x21e41ae86650eba 0x193425b85a288c3) (w 0x88424685390576 0x1cc224ac4ff0eb2 0x13a627f80871ac2 0x1b3443d849510cd)) (q (w 0x23ba24ac6050b76 0x1f5a0d2c855034a 0x5c443802d092a 0x1e5437884fa892b) (w 0x2cc25784b70ada 0x221c00b838f0902 0x16ec366887b10fe 0x8e43d087651106)))))) (q (q (q (q (q (w 0x2ce43e8187092a 0x2d4425b84b10779 0x2cc27f848d161a 0x1b34443887d0a72) (w 0x21ec1ae88830b76 0x1d7411c876510ce 0x692059c4950cca 0x21e46c2884d0362)) (q (w 0xd74366887f02b6 0x219c43d87590162 0x2cc35586650d92 0x220d2c017030e) (w 0x105c1e183d108ce 0x2c40d8ccc3149e 0x1d6405981a5077b 0x2ce43d8867002e))) (q (q (w 0x1a4593808f1581 0x3443c849108c2 0x1d9443d875906ba 0x696332875d0472) (w 0x12dc25885a30575 0x1d6444480e509fe 0x3afa233c87b0a72 0x272442a84570776)) (q (w 0x12dc25881271656 0x1aa44418481095e 0x14e40d284670d0a 0x1b3443f8887002e) (w 0x21ec3ac88810ae2 0x2cc332875d10ce 0x1ec07c4127830e 0x176c26f881f1b52)))) (q (q (q (w 0x165c35588890212 0x49c43e86b11106 0x1e843e8875d0d96 0xd7411c86650f96) (w 0x219c43d80b31102 0x1ee0c3887f110e 0x70c186840b10a9 0x42c35480b39112)) (q (w 0x8e43b28867021e 0x102c0e1888881f3 0x1a40e688550d52 0xb840b180b1109a) (w 0x1d9436480f90846 0x221c43382390cca 0x21e443e8017030e 0x49e12182f281f3))) (q (q (w 0x8e42c8835b0c7d 0x49e0938882834b 0x1ec00b887901f2 0x1d8400440f990fa) (w 0x24a402384b90e7a 0x24f4370892c839b 0xf346e881cd149a 0x5c07c824382b6)) (q (w 0x14741e240f980f6 0xc364338103103e 0xd6e2368aa31ab5 0x5c18684230162) (w 0xc3607c807b030e 0x100c6e881cd156d 0x5c0ad80f9061a 0x149c0bc40f980f6))))) (q (q (q (q (w 0x43c085881f0166 0x1d9443380fd0206 0x120444140b38472 0x1a144db84af0d52) (w 0x21543d6818082b7 0x56c44481c30816 0x108c0b180b100d2 0x21fc44388670166)) (q (w 0x1d942b8801700f6 0x3e433286c90472 0xa0453c40b3830e 0x1ec059887902b7) (w 0x3e40c38571002e 0x13c428e881e8167 0x220a0c0c0fd0206 0x108c05886b104ee))) (q (q (w 0x219c2368a790302 0x2cc43e815b10fe 0x221c03d80f90ae2 0x1a4200bc187002e) (w 0x17aa03dc3a31a7e 0x24da059c36507ca 0x1ab400b40f99266 0x606353801682b7)) (q (w 0x736435844d10ed 0x2b52186c06f0751 0x2b640aa40d581aa 0x1d944f487710dd6) (w 0xd960db8e3286bb 0x12bc27c8d1b0679 0x11b42c88b5105e6 0xd9c08083de867b)))) (q (q (q (w 0x1d5c3ef880e8203 0x34ca1b3c4af09a2 0xea625384ab08c6 0x32121ddca2d0bfd) (w 0x221e2c0bf0986 0xea21efc047165a 0x132c47743a991ee 0x6542ca8a0c87cb)) (q (w 0x119e1238d711226 0x125620d8ce319c1 0x23c157859b1469 0xc7c318862d0612) (w 0x1b2c1db830f0f8e 0x117a18fc0b10f96 0x11ee318862d08f6 0x22e225cc42d18ed))) (q (q (w 0xfba261c89b062e 0x12bc1b381990f9a 0x3afc157831f0d7a 0x159c10c81f30c5a) (w 0x1f1c1f4827d1776 0x2dc05d83b7061e 0x2bb403a41f38846 0x1b043688e8b16a2)) (q (w 0x12c448440758d76 0x8940088a00863f 0xedc3e380bb0342 0x10b4059863e8023) (w 0x17344fe8a968167 0xfbc27c892d124e 0x29e423689b7095e 0x152442b82d486cf))))))) (q (q (q (w 0x13be25b87f487d3 0x234153828502c5 0x2d3c54784230d92 0x11e41f742858cca) (w 0xab42e4845f08ee 0x351c0f381c90316 0x15a40ce835f1222 0x1afc3bc875108f6)) (q (w 0x9f405d815d199a 0x261c085810f0226 0x2892085c3b7061e 0x21341f482d518ae) (w 0x44c1db89870216 0x9f42b9884d0b76 0x2e435c83768217 0x9d451b410f8176))) (w 0x89416a806d04fe 0x89c3b7130e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,517972787932028935),(8,4464621029224144429063),(11,16644522015),(12,14161666199),(13,109962371203209),(15,129208119517298),(19,7305658334849832984711),(20,9150666050926625734753),(21,1013430326843269318),(22,1974396),(23,1135034111435726903),(25,4612122900030191558685),(31,479173073694554327207190252340262643949595),(32,1035928528602734689),(34,37783101309056312618123281),(35,14698537099),(38,1121499123834839191),(39,120410416078894),(40,1058466873409659014),(41,8855419053355559485469),(43,1085496718316495055),(45,9298240006267967332527),(47,121510666289266),(49,100955858448253203230482449),(50,69520835506133846121111594),(53,3800385095994014294027),(58,58488567395540522852730423037080453126),(61,7708172374925484602595248007774234),(62,1058472368484507787),(66,1139531116342124698),(67,37782510941179011878084630),(68,623987672086694262817761796126),(72,614089292400855657995992023155),(75,129208119640178),(76,70730241049186287003713650),(79,1121499123834781831),(82,950359589014364275),(83,842260551828660338),(84,10183021592041931055122),(87,12550791327),(89,7464233779847732975262146209939533),(90,58492806847479776270408966350062215195),(95,15503917263),(97,1035941174261735538),(98,87421510426759),(106,1035941176275001458),(114,138553095626840),(115,936862532618076299),(116,136904701501644),(117,837765749569536138),(118,47152719195987748139262007),(119,113256207974417),(120,1085468127255675049),(121,8855495628299160141870),(122,940939013525543582905609707579),(124,108207716346633456483983430),(125,7416487435122425118868),(127,1841989291971141638),(128,67959215394034979552595482575867469834),(132,940939013525403961419945697309),(133,319903643983539821032945033968022634881051),(135,23576710133417695275835402),(137,2332742040212813377453618920415254),(138,824256600089084042),(141,87421711728779),(147,8855495621697191288911),(150,127008291152019),(152,8855495621701285437579),(156,56221802868094544773177459),(159,69519064483545852848431127),(162,12765583798204147130397),(164,842273747042017394),(165,1085494517682266247),(166,1117021915707818015),(167,1121523314097201198),(168,8855477585310865481842),(169,37782879903088132489469969),(170,157232243326990),(171,856725236946700783730016108570),(173,16174759967),(175,8671005645374336917638),(176,193520556769360),(177,157232243359758),(178,9298167906338033238046),(179,8486331036854888898657),(180,517973337956999210),(188,120960977158258),(192,16980066335),(195,136354945515551),(197,222104838832168),(200,1017933924523991154),(204,13208413748962376736809),(205,70730425570698803507068954),(209,1040455773435060407),(210,307045703918259249557736652879),(214,1058472921126355058),(216,1058469621382955122),(220,136904701649103),(221,1085496716705276043),(222,579425458483194356601214550150),(223,119311240388743),(225,15054128499943426236495),(226,1035928529743585377),(227,120406858940439),(230,9298140900129472380986),(231,15503843351),(232,9187559541825710022831),(233,113652235457531251960594505),(234,1288079526508879883),(235,1058446529827037329),(236,109416273159295822887477290),(237,15503646766),(238,8855446074956880683022),(239,132506654728361),(240,13208765039629923311654),(241,129208120254671),(245,940943844211168035737010921517),(246,111234531356220838533414989),(249,23021148768180422616219246303285949015371695775770),(251,8523382164179311665183),(253,102815948431406),(254,851248505401106459),(255,37783138202541160696897562),(256,70730646661362233630933022),(258,9150643533480057020530),(263,8892389103253648261294),(266,9298240006267967193133),(270,60149737269758787654810196241998233606),(272,37783396497502135961526363),(273,128452353101016640017219596),(274,2080555022),(275,102816619053134),(276,1035927981262946350),(277,360331405596942367),(281,9298240006267967332491),(283,72544220187044316632703090),(284,413),(287,563012083009683516),(289,71032657030106616223907871),(290,1360113478899417102),(291,1360113478899384334),(292,1360112928808026126),(293,856720399398518237010145697818),(294,96768433111086),(295,76171182131347187582714022),(296,11812552750),(297,76169189527141825707958298),(298,15503843417),(303,9150638968851158327395),(305,132503701938349),(308,132503030603822),(309,72846451511323793389117610),(310,2039904),(315,4665496488843523088159126015844455),(316,307043890308155370335036063782),(320,1017933926202007666),(321,17531416866987303042629638),(322,34458333727990773306351642),(323,34456525938062699905761286),(324,1974481),(325,129208119910446),(326,6789226074075735179378),(328,102816485367922),(329,124252666609715),(331,102816619585650),(332,100617327632498),(333,70730646877534465519370282),(334,3992146486540190327807599083623833280566927463),(335,819754100241612915),(336,41210936224587150240700897138117329011),(338,6899870505871676227698),(340,127008425763018),(341,76471420797393502849982491),(344,115461137539186),(345,123709622444230),(346,311),(347,1121513419297931378),(349,50583642456090),(350,9150666051477992169518),(353,1053944579668107310),(354,127558852403335),(357,11142617126028152455182),(359,1396146674501828646),(360,1035891143395065898),(361,1396146674501730326),(362,1396146124410372118),(363,87419563778139),(364,5755866086190589894703),(366,114856254893638867550675059),(368,43433863667738),(370,1035941726030602337),(377,106394143082153009004421199),(378,4464512927989814886425),(379,981868841137872989),(380,1058466873409658961),(386,102815948292142),(387,8634058098081557733406),(388,7505377983706775189520537713655858),(389,1116994424628740273),(390,1288072927828500487),(391,3449203),(394,100617126207534),(395,563003285842419738),(396,1053968764427460658),(397,9298240006267967594703),(398,1414163272303001642),(399,59485407240459688791779573989647155272),(400,71031291813405979613388946),(401,102816753819818),(402,1414162721943142426),(404,8043757789075523821683),(407,8080601746425014075539),(411,995415927863992470),(414,106393552457579877500723279),(415,846779546564911218),(418,108203325485551235583762470),(420,131955220553809),(426,8855477611153214087283),(428,1085496716705521803),(429,71032878418063696914989170),(430,13024374137544222433294),(431,463901001343385614),(432,15090724712026491559950),(433,34155733468823774910734358),(434,127558852468871),(435,4766935775471765457001774433845345),(437,1058466322848104562),(441,67797402372312750923445173886997069834),(444,1837524727892598790),(446,132505044328583),(448,66192894918442902714834958),(455,7464798281412636652810498506235983),(460,14905446625006609326090),(462,9731571736),(463,1058466323519627465),(464,117269752542751101043810383),(465,1558296054712582170),(466,14832771169),(467,127008761307337),(468,1040451924137287830),(469,87421510303878),(470,136355549880457),(472,9298068826046585380957),(473,138548934877277),(475,420),(476,69290776216066026246895038100616478779),(477,113812741824600),(478,1058469621382660119),(479,119857236893723),(482,136904701501640),(484,15100682268),(485,72846414752957380297089193),(487,846779546632380530),(490,127007083249814),(491,30790016974870),(492,8634062630277010899082),(493,851283145722814619),(495,1040451924338589830),(496,53331616178190),(497,9298276008122253205596),(498,1013429216861216791),(499,74962256293718160435232903),(502,8855491060922825105507),(503,6510313560),(504,1058472916696588402),(505,1666456670857748530),(507,34156139364758386114945066),(508,9334894774494520754291),(509,932345738851147890),(510,127008761045127),(511,1139513521673158810),(516,55501069833355360575853292907055538203),(517,15089792469104259751946),(518,6752319075129434095766),(519,12322888955435275247623),(520,68725986951197),(528,1837530776011939919),(529,2080587798),(530,563012082338488349),(535,1747449987371507729),(538,129207314800667),(540,954876934147481750),(541,129204898619527),(542,8855473083357954695207),(543,123709286916303),(545,118761349914771),(546,15100747806),(547,138550948626493),(549,72544035498902454085812246),(550,68725987041360),(551,114907354505307),(552,1080987069898670224),(553,806229552631603247),(557,4612231017211802509372),(558,4243188036147985244189),(560,62263258792884899607207962),(562,14295916658),(563,61151262878699353175269125449089949710),(564,120410819158130),(565,117112149532786),(566,14698569842),(568,14161174642),(569,120410684416114),(570,981901281160478835),(573,111838108831314865574789138),(576,37481165033591828967596120),(577,71031291772857637833588850),(578,14563418204),(579,69521278336081311319507059),(580,563003285842837578),(581,563016481593032760),(582,68725987041368),(583,1558295504352788506),(584,12766200861180406939674),(585,13893034119),(586,8486434630092149088426),(587,15100682264),(588,1062978719843836079),(589,13893157014),(591,66528238829624),(594,136903291773078),(601,424),(602,59489078611643519304379446552884011050),(604,517249969341432040698140380590894528208968),(606,124258908258418),(607,128655343083563),(608,481935743771099215),(609,76170813119836344769830938),(610,1288072926217846801),(611,123709890978009),(614,1121516167875862643),(619,37783396492986988374745143),(621,111829881506892948152139803),(622,1288079523287638030),(623,563012083009781840),(624,517972787932479526),(625,1040455223813562482),(626,63779392733266),(627,4612194984015260409898),(628,62566523287974682772627478),(629,544999334170386520),(631,66528037576777),(634,986399379404070995),(638,68727262249052),(640,563016481593065532),(645,1837521980522823709),(647,1873559573903409231),(650,38884340954569409895577405374303690758),(652,1010270297844469834767580012637),(655,698121168120897578),(660,4612194984014454849553),(661,12987156414964926521435),(662,9335110950026084720754),(663,6936818045460558168178),(664,74962256289213462839754808),(665,409871001766641678),(666,517972787932512298),(667,26391433527334),(669,136901480038553),(671,11437499272096421175318),(674,1040451374582030367),(675,846779544954421395),(676,43433863667734),(678,76171182108771461058199608),(679,544997684231733304),(680,118761349963800),(681,8855085730906832756774),(682,563013732679901276),(683,1080987069696835665),(684,193520556802136),(685,1589869078779486234),(686,8634112154473709068347),(687,66196436765371994835509262),(688,6936818041062712983666),(689,1396198901304148006),(695,129208120270962),(697,15436898419),(698,15705333875),(702,508963937799495697),(705,138546586230899),(708,9297870661063897899023),(710,68725987016733),(712,62128917250127),(718,544997684231667760),(720,37783396483989687744757812),(723,891425031574052344718489616454),(725,563016481593196636),(727,50029859676174),(728,58830449360938),(730,486447589735653418),(732,70730646958599258543751206),(734,157240564899854),(740,63779392602162),(741,3579064711049407315982),(745,132502896558225),(756,990912328102273183),(758,9150666047629634240600),(759,109412029908202684592807978),(760,111829918476949987696984103),(763,1288055334031802385),(764,1058458625931436205),(765,8634112154473641828406),(766,1040432124538380314),(767,6510280784),(768,62129386946608),(773,108207494967663784778072111),(780,6936818045462168944774),(781,15033106512),(783,7708211984171665776226566818062434),(784,50032745373715),(786,1058472920119394418),(787,940939013525403965817992208413),(793,37783101309035419481268255),(794,4612194984015663063088),(795,481935193277063238),(796,9298140883638408863804),(797,134155586912370),(798,1117016964952383602),(799,6510313552),(800,1053956124540297330),(803,15089846496904746188806),(807,2072688),(809,4612231017210728374301),(810,921139219441970303187357958226),(811,9335174021861613166706),(812,4612203994514123972650),(813,136905640812658),(814,139104664330354),(816,9298276037814301646908),(817,55919571453724933393424519),(818,428),(827,563014282167197776),(828,1117019166458962054),(829,409870999954382877),(830,1121524412870746278),(831,136901479784562),(832,981898528287678579),(835,9335110974215608688754),(836,9298240005718076661856),(841,8523377660582100615283),(842,1117016967099867250),(846,827043686533867342118183862342),(847,1085496714557874315),(849,9298276025714439249980),(850,100957333674368742474727496),(858,213856219643910),(859,8043492070650799120522),(862,213308745809960),(863,222652312666118),(864,224851335921670),(865,224853617901608),(866,129204361674891),(867,3481969),(868,3514655),(869,3547451),(870,119859249930267),(871,1058470171944280203),(874,14094090329),(875,3350807),(876,886401642377635721902182293551),(877,6936818041063652671602),(878,3350811),(880,8855446083207043825808),(881,3383583),(882,120410416455815),(884,4612231017211466883163),(885,3547423),(886,9298276032309361516649),(887,220455571390504),(889,3187015),(890,1085496714893582504),(891,71032730812578761746538634),(893,3186987),(895,3350827),(896,896306371617738378730550288463),(897,2454411749915450809180565459427351),(898,127008761110663),(899,4612231017210728636476),(900,264946674421302480245042307086),(902,11437445227251558113302),(904,6288116497256650051988519800659990),(906,15101272268),(908,1117015867454496920),(909,3547447),(910,767586297574696555677307306039),(911,123703447691379),(912,32989308665882),(914,1396198901371297830),(916,136355885244595),(917,3285347),(918,3099395317538511470598),(919,1824026575072108616),(921,1062974317032202355),(922,224306009833544),(923,11585118278274758623261),(924,886458764343973439813024407599),(925,1396207697397170198),(926,1103511116020621519),(928,1121499123901980838),(929,4126059831970073725397927969633190445918314540),(930,986400478849056882),(931,3481935),(932,3514703),(933,113813010260060),(934,3187027),(937,111230030490288337657135151),(938,1067473518478934130),(940,50031738740758),(941,100615985512583),(942,3514715),(943,129205166882862),(945,562982392370012186),(948,981893580485443699),(949,6715326496793754263686),(950,1099002566443196530),(957,1053944578527281198),(958,97318524297328),(959,116562327077014),(960,3481959),(961,118761148956823),(966,111229440473698957228081255),(967,3416427),(968,3481963),(969,13872514559911175979096),(970,972828103154065434),(971,129208120107191),(972,2454411749915450809180565459427354),(974,124259512238194),(975,1116992773346967574),(977,120411020058771),(979,4612167953620597448730),(980,8634062628076712738963),(981,2072672),(983,14026547288),(984,3416435),(985,5111763977948954719381432126767249),(986,70730646931628243549544618),(987,3039585),(990,13892198471),(991,50029859618835),(993,115461137359001),(994,100617461899411),(995,3449191),(996,58830448975883),(997,432),(999,124259646742642),(1001,132503030833198),(1002,8892172917275247042606),(1003,1974368),(1004,129205167005742),(1005,118761350283287),(1006,9150666051479267237934),(1009,10552019549200142417931),(1010,124259109585010),(1011,124255217016946),(1012,1058470170803527726),(1014,355814610286403609),(1016,8080516178031825469574),(1017,8855473096551423549528),(1022,1080959577744859150),(1024,1288059732078313497),(1025,76170591758951444814364702),(1026,74960116147105199498666038),(1027,71031291808897980798419078),(1029,132505043869767),(1030,623994323614077709716646797342),(1032,7139707791294703840158286361124887),(1033,842273745968218226),(1034,106394622792125097779667036),(1035,119857237205085),(1038,17780392067639157665472765989098807306),(1040,129208119345175),(1041,15100747804),(1042,2066283055127776673814),(1046,8892339543313627709486),(1047,1117016414861123641),(1048,16624648679265192862998538),(1050,1585335794821357645),(1064,70729060313450380912541810),(1090,131957033476273),(1114,116010826260627),(1121,8670811988390866919538),(1127,8265123180324087021594),(1129,14832836817),(1134,3473467),(1135,9298212975317508284491),(1136,111227595520068409375907920),(1137,11142342353119804121105),(1139,9150621011627119288416),(1140,9150621011629736509529),(1141,4612194984015730008106),(1142,129206509478033),(1143,83566574952471),(1147,14564294809),(1148,481918149437308975),(1149,68010120971495980710117514),(1150,13872496542763753201752),(1152,1032495794575179479080858001434),(1153,436899197003194397),(1156,886396504000112935318688727112),(1159,132503433502889),(1160,463901001410535438),(1161,12322933991431280402446),(1162,15637799081),(1165,3099395317540793450536),(1167,1771099123350428139534),(1168,1035930730914758803),(1170,15503843478),(1171,1058466873409683663),(1172,129207314800794),(1173,9150666051479267827827),(1174,120960977551474),(1175,10268844060),(1177,128658296430691),(1179,13208949747138566045766),(1181,127008089776263),(1184,1288072927291629590),(1185,129205167055014),(1186,11142297321521979711530),(1187,1058448728514551943),(1189,846779546565165170),(1191,65287528696793287098974222),(1195,12322934001327489499150),(1196,11142315338119512449038),(1197,1044962120431952007),(1198,842271545871089778),(1199,9298167922280885215325),(1200,123708951281809),(1201,12282224794),(1202,1135043461982617785),(1204,4237642543515028428393852329292736487647207468),(1205,837770147750010995),(1207,76171477238698530349047922),(1215,563012631691485213),(1216,6936818041062914310258),(1217,1139513522008596634),(1218,3514721),(1219,3449143),(1224,3416379),(1227,102814874558598),(1228,132506587684998),(1229,13577920662914648899632),(1230,127007553347786),(1231,8486326530506415587462),(1233,3481903),(1235,1135043461982617789),(1236,842273746773524594),(1237,842273747041992818),(1238,1040451924204445810),(1239,120407194820742),(1240,1139534415481421978),(1241,4169428061659701960721),(1243,120411019985010),(1245,1053968764359983142),(1246,3547439),(1247,96768768712843),(1249,139103053766856),(1250,3416445),(1251,1121496924475826326),(1252,213310893555784),(1254,103366643826827),(1256,120409073901718),(1257,842269349062525062),(1259,102815008776326),(1260,9298140911124588765262),(1263,136903090692231),(1266,1139547610090455154),(1267,1062978720179241074),(1269,4169401058206027399182),(1270,3416411),(1272,108203104070562660382826534),(1273,986391134678147211),(1274,1035948324644380819),(1275,1585399025263312984),(1276,134155586650226),(1280,13208413754460270542886),(1281,8633787858466026315806),(1282,932341340536184971),(1283,8634112177563386011744),(1284,102816619421830),(1285,10551947467966604615705),(1287,14295441555),(1288,9150666050929377599622),(1289,9334894775044410531954),(1291,1135030266030686301),(1292,11409866798),(1294,1080987070167130256),(1295,127007553347719),(1296,1098981675721973874),(1297,1053962173464789127),(1299,1139539913039519898),(1300,87421308977286),(1301,10671546506),(1303,102816753819802),(1304,8633918497494601515146),(1305,112163474841735),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,13872496542762679066649),(1309,9298275992726473170974),(1312,100615985488010),(1315,13651153631026661179442),(1318,132505379938511),(1319,1013424829016227954),(1320,13208332681418425950255),(1322,14020088509751603503133),(1323,129207784136843),(1324,129207314800838),(1325,100949253950924861789822993),(1326,111225640025575111036100625),(1327,1013396231512383511),(1328,115462613950599),(1329,129205167063215),(1332,120410080764051),(1333,990912328639144083),(1334,9298240006267967348906),(1335,12685009069),(1336,11745444009),(1337,945869731268804746),(1338,11585118260682304167978),(1339,94909975052706117683920943),(1340,1017933924792713330),(1341,4206235996809310306322),(1342,75262532168530987465097330),(1343,1058466323049865370),(1344,157232243359766),(1345,824257699667894444),(1346,842266599142613106),(1347,9298276030116109803634),(1351,481918149437284378),(1352,1053963273782313099),(1353,14094229639),(1355,1035943376841785478),(1356,10671497240),(1357,120408805466246),(1359,12322906976431257542726),(1365,13577366650333239574576),(1369,113811735699591),(1372,1058469622188712090),(1373,111230030490288337657126959),(1374,581900130816564151434351984796),(1375,120410617782426),(1380,1035930730847658123),(1381,1040451924406165709),(1382,131953543487632),(1383,287),(1384,1040451924539949206),(1385,136351858401432),(1386,1035941174060408946),(1391,1017928977057505394),(1392,8670902070828439232627),(1394,1974392),(1395,118761148833927),(1397,1585320401255915597),(1398,1585329197751697425),(1401,1099007517198532722),(1403,8634067138824709456076),(1404,13490135175),(1405,8080516178031825715357),(1407,13356005721448725102666),(1409,104576031436796394391986205),(1410,134702725243050),(1416,1013413832088191132),(1417,114363102093451),(1418,7748434236364347834515),(1419,120960977428627),(1420,32039412254177976394006534),(1422,1139539913509298381),(1423,13577312604388663763017),(1424,1121516714007257202),(1425,13577312604388730871887),(1426,71031291804385585078034547),(1427,1585333595798102089),(1428,28110587807869520008265734),(1429,8338901214297434013810),(1431,1346604327673872390),(1434,1058448728715944075),(1438,1040451921117364338),(1440,1058473471284396146),(1442,14497235079),(1443,113813010128967),(1448,1585329197751697487),(1449,14093590599),(1450,10671497244),(1451,8486331036855090659496),(1452,127005338452103),(1453,8855491084563197567006),(1454,100617193595030),(1455,8523413677836462268531),(1458,1121520564311597170),(1460,9150666051479267434631),(1461,1135036313881665675),(1462,1098993770350174322),(1465,1080992019110232231),(1466,100617260753031),(1468,1058466873409683661),(1469,8670983144970466771151),(1470,94012271190042),(1471,9298276030116244635762),(1473,101717107900569),(1476,98416425255046),(1479,83571004678233),(1481,100615985512586),(1482,981886983818403975),(1486,120960976576539),(1487,127007687368839),(1488,101716571013289),(1489,1085481321395085451),(1490,416),(1493,9298240006267967471818),(1496,111225787599529900205940815),(1498,10067058771),(1499,12765709898993713274909),(1500,14020088509751536082989),(1501,517946396431958042),(1502,1085494515534741673),(1503,931039717331005828323848421448),(1504,123709152288921),(1505,1058470171138973835),(1507,8855419053355559501905),(1508,109412398870107956041179215),(1509,114852565094406983399596124),(1510,981903480251269235),(1512,136904701657289),(1513,8855364983771751915550),(1514,1085494518957334663),(1517,139103389261938),(1518,118760544854169),(1524,1585329197751664719),(1525,120410684342406),(1526,134154512908402),(1527,1630361895557636173),(1528,1139531115805499549),(1529,117108257243250),(1530,1058466873409265803),(1531,1058466873409495179),(1532,129207314800841),(1535,127008760848519),(1537,1058449279075737739),(1538,6899902032168378056819),(1539,12322780866295170981919),(1542,1058449279075721355),(1543,10268893322),(1544,131951059410991),(1548,118757927313522),(1549,842274297670320242),(1550,139100906021032),(1551,121510733349021),(1552,127008089825415),(1553,118761148637319),(1554,8486322008206566809616),(1556,6863013045421294633075),(1557,1085496717980852429),(1558,16711885004),(1559,127008090022023),(1561,6936818044912748806259),(1562,17531343052985563827470346),(1565,14093967449),(1568,1017933924591100018),(1569,911200040096166688525549699102),(1571,986403230916870298),(1572,846779546565034098),(1573,1121511768487010418),(1574,69520134538887693346340978),(1576,127558852821199),(1578,9335110971468507898056),(1579,8670987648569691291822),(1581,117108257144966),(1582,13960339591),(1583,15503851727),(1584,986399382491603098),(1585,34155733468823776722804767),(1586,129206576603275),(1587,3099404326940413845510),(1588,8486430115495793778730),(1590,13960339531),(1591,36272091640008665385730100),(1592,121510599155912),(1595,7707625170669437038695704552898632),(1596,136904366006386),(1598,8670956105778502721650),(1600,1062978718434410635),(1604,569508639874179046496250413171),(1605,127007486197895),(1609,127007485812883),(1612,1040455770481967273),(1613,136351656902713),(1614,130304812982440),(1615,9298167939323516395550),(1616,113260301246486),(1617,623994323983093688972834766890),(1618,8634112156672665083962),(1619,124259512262770),(1622,8375664079363223412871),(1623,10671571079),(1624,10604437530),(1625,124257364500594),(1626,856730678146176996341057290266),(1627,3383355),(1628,123708346933398),(1629,1058448728716075162),(1631,4685796223563058870448514441199730),(1632,14020088505352482938909),(1633,13892763783),(1634,13892837511),(1636,896319142465953906),(1637,8634062628074497851506),(1639,1824007878944710662),(1640,5866762742107396874299),(1641,1085494518957596849),(1642,102816485294234),(1643,69291121041790809157195973726378098714),(1644,91277847448039477437923375),(1645,1058449279075868826),(1647,1040455772629549230),(1650,124807925784691),(1653,1053962173465280650),(1655,6899902034917157068915),(1656,10671571091),(1657,10994750418568285085706),(1658,1121520564580032626),(1659,7464550728467797728579036809797680),(1660,103366643761299),(1662,1121523865061097589),(1665,118760544723082),(1667,120406859235442),(1668,453139555803097756709925568650),(1671,120410416431258),(1673,842273747646120104),(1674,1053944579131490459),(1676,1053962173465280683),(1677,120411019862130),(1678,134155586986098),(1679,842274297670066290),(1680,23575750664013640577925126),(1682,936862534161784971),(1684,8523413684433464967302),(1686,614090803521065538154591576161),(1687,1135039063399309484),(1690,8523413689381267292294),(1691,1666447868322136114),(1692,8670956105777965752434),(1694,127006882013353),(1696,11437526291494759424041),(1697,9298176929482153582706),(1699,11437499272096421175334),(1700,981898530502271091),(1703,100617461899378),(1704,10067058759),(1705,13651396827605965365330),(1707,74961665912330613857386646),(1708,13893181590),(1710,986375739636015218),(1712,13892198475),(1715,824250001945419890),(1716,123708950929547),(1717,100616522227758),(1724,1085496717980573866),(1725,127005405601927),(1730,113260301246479),(1731,164378196393990),(1732,17531121683048928624328710),(1733,10671571082),(1736,986399381686542483),(1738,96768768680071),(1741,842274846889312426),(1742,96768768532615),(1746,132503232192687),(1747,1058466873409249419),(1748,13577348635934797389872),(1752,12765628834750780792858),(1755,1117024664621359272),(1756,13355929156955920621615),(1757,9298140884736309698590),(1759,1121523315976298665),(1763,193520556802128),(1766,981901830581215370),(1768,129207314809039),(1770,134704335896755),(1772,9150404784419448447030),(1776,9298212923639857995875),(1777,102816485187731),(1779,9298167934925336166493),(1783,65893947393870761792094364),(1784,828762948495466634),(1785,13872496542763753201720),(1789,15100796956),(1792,13356577678601401155626),(1795,9150666051479267508390),(1797,1058472370967634059),(1806,100615985512595),(1807,990912328102273181),(1809,1058466323049701515),(1815,6899911046515666509959),(1823,120410617364555),(1824,101167352135827),(1827,10671595544),(1828,716158660535656537),(1829,13208413754460270772262),(1830,101167352037511),(1832,1139513522210095258),(1838,8265123242997524987979),(1843,93695994235173915207327791),(1850,1135036313881682090),(1852,12987070839973862924305),(1859,14496981139),(1861,1837537373954220104),(1863,8486448143090188738710),(1865,1040455772629491847),(1866,1085494518957334697),(1867,15089702393262884872232),(1868,9150666051479267565734),(1869,1842038771873669164),(1870,123617277286611945135743031),(1872,129207314800711),(1884,1085496717511073962),(1887,1751930493697449994),(1888,299598718729367594470465421318),(1889,117581244339748101895807014),(1892,8195009592078595304595239553302568),(1893,1823983689688825871),(1900,103916399558813),(1901,9298001285247925452954),(1903,11812519982),(1916,102816082665617),(1917,1085496717980688557),(1920,113259361722383),(1928,981871590655615111),(1936,940910601039015841510602686524),(1938,9298212975316300472413),(1944,108203104088588605979025455),(1950,10671595536),(1953,9298240005716868702286),(1955,76171182131336742020923531),(1957,11585118260681968443421),(1962,1058470170803527819),(1963,129206509420683),(1965,120411020255379),(1967,127008157368527),(1970,111225787635561995961163824),(1981,842273747645841542),(1986,13208765039629923311714),(1998,9298240006266692165771),(2002,76171182131347190535807123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b416a828705a5 0xe6201ac035033a 0x244401d82170d7e 0x2e405d815d06be) (w 0x8e43d080b28393 0x58c01e89568167 0x1e0c21c403d80d2 0x1a61b7837b11ee)) (q (w 0x1c6c540803502a9 0x3ae43a240358dd6 0xa1e12a83ee82ab 0x882156cec3085d) (w 0x1e411143778c8a 0x1e64b489590686 0x2b2c1e083f51259 0x11612e80448447))) (q (q (w 0x18fa12ec1e50a3d 0x1c721cccbd3193e 0x115c2b487791d36 0x135c523862d0686) (w 0x1c6c13e85770c8a 0xfa61db830f0f96 0x1a92217c46f0885 0x27221d0c3a10de6)) (q (w 0x13bc24084b10166 0x2bdc27c88148167 0x15c459e89ad0192 0x115221cca7908da) (w 0x11561e6841717f2 0x330223cc4cd0789 0x1042266c5db0a22 0xbe450b44d7886e)))) (q (q (q (w 0x26142ac85ff09f2 0x38fc2d842f98cca 0xedc187863108ae 0x351c2f8866e89f7) (w 0x1ce2281c27d0c8a 0x1f2c1db871b0f8e 0x14761a38c6e8a23 0x21320d3c1a71099)) (q (w 0x824426420b8416 0x6d60da884c8413 0x21320d4c1a91099 0x99c426451f92b6) (w 0x84611d821084cf 0x2132103c2071099 0x6ac42641b38366 0x996132884c8357))) (q (q (w 0x2382130c2611099 0x29bc42645218476 0x149e362884c8a4b 0x313229cca711099) (w 0x32b442645418476 0x152e11d8c888a87 0x21322acc23b133d 0x33bc426456d9a4a)) (q (w 0x168e11d8d288b0b 0x21322d4c23b1a69 0x3ac42645c59b4a 0x17365d0884c81d7) (w 0x21322eec6f71099 0x198c42645e59286 0x17ae5ba884c8bcf 0x21322f8cdf11099))))) (q (q (q (q (w 0x367442645f39746 0x18a648a884c8c27 0x2132326cd951099 0x8ec5ab465f9a72) (w 0x19ce6cd884c8cc7 0x2132347ce951099 0x8ec49046a59df2 0x1aee11d8c568d73)) (q (w 0x2132078c0f11099 0x186442646c59f3a 0x1a7e34f884c8c33 0x21321acc3591099) (w 0x1b3c42646d1921e 0x1bc6403884c8d9f 0x2132379cb6b1099 0x1b6c42646f79302))) (q (q (w 0x1be66df884c8db7 0x2142385c23b1461 0xff4426470f8476 0xb16162884c87fb) (w 0x213208ac1151099 0x2af442646f58dea 0x1c8e66d884c8e3b 0x2132393ccbb1099)) (q (w 0x2f0c42644998932 0x1ce6531884c8e63 0x21323a2c23b0f51 0x2d644264757977a) (w 0x1dbe4f9884c8ec3 0x21323b8ca051099 0x2a0c42643db87b6 0x1dd664c884c8ee7)))) (q (q (q (w 0x337a3bcc8c31099 0x8ec65f47838476 0x1e6e6bd884c8f0b 0x21323d2c7b51099) (w 0x120c42647a99a12 0x1eb6564884c8907 0x213202dc05b1099 0x251c42647b597aa)) (q (w 0x1f7e509884c8f9b 0x2132165c23b0595 0x274c42647e19d32 0x1fd6749884c8fd7) (w 0x2132131c2631099 0x26fc42647b38f66 0x15862b0884c8fff 0x2132017c02f1099))) (q (q (w 0x2bc426407d80fa 0x201e68a884c815f 0x21320a5c14b1099 0x8dc42641d183a2) (w 0x9ae135884c846f 0x21320efc1df1099 0x8ec19742a5854a 0x57e0af884c865f)) (q (w 0x112a1e5c3cb1099 0x8ec107444b8476 0x4c6098884c841f 0x21323fec23b0ff9) (w 0x6f4426440d881a 0x174e2e9884c837b 0x213221dc43b1099 0x93c426477d8efa)))))) (q (q (q (q (q (w 0x59e0b3884c849f 0x2132085c23b0215 0xd9c426423b9a5a 0x75e0eb884c86cf) (w 0x213214ec29d1099 0xa3442645158a2a 0x125624a884c851b 0x249a407c96b1099)) (q (w 0xc721f9c6bb07e6 0xbbc3a181e70686 0x122c38d86cb061e 0x1d0e13e87cb076e) (w 0xd0c0f5827111f1 0x21162158a5a83d7 0x3b7a425c017106d 0x1a6402880810046))) (q (q (w 0x115420b85cf0836 0x15cc58e83cd0d76 0x10640ce81e088ab 0x183c20e825704a2) (w 0x165c2e885d90c1a 0x5b4058879e83c3 0x2eec07e83bf02d6 0x1e843e381e103ca)) (q (w 0x220c13e8cb7076e 0x212c163886710fe 0x78644384550ae6 0x220c1a481a510f1) (w 0x1a142dd887f10fa 0x1aa444381e1034b 0x3064611800883c3 0x21fc03e8481095e)))) (q (q (q (w 0x2cc3e38ec288ab 0x16ec059c597076e 0x220c22a819d0d0a 0xb1c43f888710fa) (w 0x69442581e10d0a 0x1fba0d2c6a9110e 0x39473c84bb1532 0x786444804f10f6)) (q (w 0x1064227c44f10f5 0x6742c0837114b2 0x1e0411c876503c2 0x220c44488dd0b2e) (w 0x212c433887f10fa 0x3a742814455834a 0xc3c745860d05e6 0x1b1c3b287c10e36))) (q (q (w 0x1f2c1db84ef0c7e 0x113446e887b0472 0xd2444488790b2e 0x219c43f887d1106) (w 0x11564438455034a 0xf0c34ccbf300d1 0x107440484171456 0x39422683770976)) (q (w 0x16ec03e804f10f6 0x47c1b543c39112 0x202425d80e505f2 0xb4c10780b10d32) (w 0x8e43e0887d0a06 0xedc18787cb0e36 0xbe60ce88671112 0x15cc1bb86bb10f5))))) (q (q (q (q (w 0x83c34c436b8b76 0xb1c17c8c9b0192 0x212c16383c306d6 0x21f443f84550c0a) (w 0x326a107c1a51112 0x194c281881f02da 0x8e43e0887d10fe 0xedc18787cb0e36)) (q (w 0xb1c43381a51112 0x392409e42f99096 0x2b541b3816b01ca 0xb1c17c807d1456) (w 0x83c0d2887d1096 0xd7c2cf8e96827b 0x1b041ba800d0b02 0xb3c169808d04e6))) (q (q (w 0xedc3e387cb0e36 0x1b02139c06b033a 0xd7c18e807104f6 0x9cc74d81e70686) (w 0x1b2c0e1813d00d6 0x21e411c87cb0eca 0x21fc43e8889041e 0x173a035c1a510ce)) (q (w 0x1c66e883cd0c2a 0x1aac035c06b110d 0x69614982ce827b 0xefc2838b7d00f5) (w 0x1d7411c87d110f6 0x26da03dc81f0cca 0x5c4223807b1456 0x1f042a78503095e)))) (q (q (q (w 0xc3c3e5871b0472 0x20bc4448867076e 0x212c03e806b10fe 0x1ac409e8883058e) (w 0xee41ad41e780d6 0x2c40b8844700f6 0x1f045d2850305a6 0xc3c3e5871b0472)) (q (w 0x222443f8867076e 0xb1c43f819d105e 0x4f40f3884b00d6 0x4f6353806b910e) (w 0x3410c8b2f03f1 0x351c16782d3006e 0x79e0ce8911128a 0x33f2031c42b00c5))) (q (q (w 0x115c2c085c90b2a 0x2c425584a706e2 0x1f1c3e5871b05aa 0x1b345dd420f876e) (w 0x93c00481e51f4a 0x15cc09e8cc30de6 0x14fc0588d47032a 0x2c8a127c7cb0e36)) (q (w 0x93c43c83490cee 0x115c2e486310af2 0x2dc40484d1094e 0x9f46a3853f0162) (w 0x1f2c38d82390f42 0x21fc03583b7061e 0x93e09e88891106 0x1d64211843510f5))))))) (q (q (q (q (q (q (w 0x83c268880884e7 0x9cc16480b70527 0x20dc43f806b04fa 0x102c1b942f985d6) (w 0x2d4401e844d0a12 0xd0e43c8349106a 0x222441b824f05f2 0x16ec43f887d1106)) (q (w 0x1bac11c8765027a 0x219c33287490f96 0xd9e79e881e849f 0x21ec313836b9cf2) (w 0x21f41b9c8831112 0x93c2b9813d0636 0x1b2c11c87d10eca 0x219c332875d0f96))) (q (q (w 0x32bc3d180088773 0x12bc1d9887b023e 0xd242c88b51089a 0x21f4441888910f2) (w 0xee41e1c2390eca 0xb1c127807d027a 0x21fc17c8e66849f 0xbe643387cb0e36)) (q (w 0x20dc43c810b05c1 0x219c43e82f9058e 0x1aec1b9410b849e 0x1d944338573027a) (w 0x1f2c36582390fa2 0x83a17cc6650eba 0x16446a384af05d6 0x21fc4418879033a)))) (q (q (q (w 0xbe43e5871b04fa 0x93c43e88670216 0x18c3f7410b80d6 0x3d2031c4c902fa) (w 0x219c18d887b02e2 0x1abc08540f59112 0x1b3418b410b80d6 0x21f4121817d90f6)) (q (w 0x1bac3a48343106e 0x8e43e586650eca 0x21f44418889106e 0x42c09e85bb10fe) (w 0x90e1cc883c841f 0x1ac357820f10cd 0x4f402783c2841f 0x1f6163820f00fa))) (q (q (w 0x21ec73c897f06cd 0x21f4441824f9112 0x83c085813d10ce 0x1f603e82390eca) (w 0x159443f8ea114a1 0x1f41db87c70d76 0x220c1798878841f 0x8e43b2887d0216)) (q (w 0x181c2c0420f841e 0x10b420c8c7706e2 0x113427f841d0866 0x2224072887b033a) (w 0x8e43e8887f1106 0x21ea179c3b70f8e 0xbe64448349089a 0x1f443e820f05e6))))) (q (q (q (q (w 0x42c035813d0cd2 0x1ee03d888880fb 0x42e43d897f1bf5 0x1f603586af00f9) (w 0x1aa09ece47103d 0x28ca035c07d0d5a 0x303c661407d870a 0x13fc230420f8012)) (q (w 0x20dc43d86cd1112 0x3bc3f7434390fa 0x20da1b9c3b306cf 0x28a449243b9809e) (w 0xe0c7ab8837198a 0x10d603583c3829a 0x1156035814d106d 0x6d416288851dbd))) (q (q (w 0x4b409880091842 0x240c25d813c8263 0xd2443c887b0b22 0x1186443887d1106) (w 0x10d443384550262 0x1aac017413180d6 0x10d6098806b08aa 0x1241058ae10a4d)) (q (w 0x1ac354802e8093 0x772105c455086a 0x12ec78088090192 0x21f40b789f704aa) (w 0xe2401344359106 0x2fd40ee80091e02 0xc3c09689c307e6 0x9e1ea8883076e)))) (q (q (q (w 0x205c48182870691 0x17fa22ac81f10f6 0x2024264c3490976 0xf544e1802707e6) (w 0xf5c6a380b1032a 0xc3c3e5871b04fa 0x207c3298889076e 0x32dc3b2843508aa)) (q (w 0x1752013c06b10fa 0x17d451383c704ba 0x9c64d80c90752 0x207c329888908aa) (w 0x21f465b8765086a 0x82c41b82c7110e 0x9e433806b029a 0x1ac0a68171106d))) (q (q (w 0x2e7443d425d804e 0x3b4523876309f2 0x9f4355888907c6 0xedc1878887004e) (w 0x9e12e881f10ce 0x28e422b84af0aa1 0x22243228a470e86 0x1ac2bb85bb0d52)) (q (w 0x219c65b87c104fa 0x9c10583b7061e 0x1ac0a68837110e 0x308400440ed90fa) (w 0xb740968bf504bb 0xfa43a1887b095e 0x16ec35488890c8a 0x32dc3e8806b0aee)))))) (q (q (q (q (q (w 0x221c013820b10ce 0x3b4035814d106e 0x3b608f8c60804f 0x4b635586a90261) (w 0x7c04b83f10f09 0x20dc09681318ade 0x9c163806b029a 0x1ed41f88008825b)) (q (w 0x1a540d6420b8ade 0x82c3ee86b30012 0x4b4098856f0de6 0xb1c035814d106e) (w 0x1c6c0d24027804e 0x9a096c7cb093e 0xbe443e414d8d4e 0x9c23c806a834b))) (q (q (w 0xb760a681a48417 0x1ac41b81cf04e5 0x1cdc1b5427390ce 0x1b2c444888310f6) (w 0x9f411c87cb0eca 0x53443e827310ce 0xcc091881e86d7 0x22241dc827d1252)) (q (w 0x240a6886710fa 0x11c03583cd1916 0x1edc0b0420b8416 0xaa4257841d07e6) (w 0x9f41e680bf133a 0x82c1b5887d10ce 0x58601386ad00d6 0x1cfc39a83910d39)))) (q (q (q (w 0x1bac01e840a8417 0xaa633287490f96 0xaa441b87a304b9 0x13e42868da70416) (w 0x207c257847d0e92 0x10942c886650c7e 0x222444188790692 0x219c26a85bb10fa)) (q (w 0xb740b0814d00d6 0x1abc01386ad02c2 0x13a443d414d804e 0x21ea0b0c87d1112) (w 0x22241a48087046e 0x2084139886710fa 0x53401386a7106e 0x9cc65082c700d6))) (q (q (w 0x21e035814d1042 0x1ac01386a7005d 0x5340438131010e 0x9c35782c700d6) (w 0x128a013c0270d5a 0xe143728019185a 0x48c27b406b9986 0xcc57f881f075e)) (q (w 0x22241dc88811266 0x1344217403390fa 0x240198882810f 0x219c13e8beb0d4e) (w 0x9c5d2878f00d6 0x212a019c0471096 0x14645a841318d4e 0x20dc44085db0552))))) (q (q (q (q (w 0x21f4444888310f2 0x8e43d0876510fe 0x9c01988670262 0x5366b08afe8067) (w 0x21b43538877039a 0x1e3c652887110e6 0xcc4258027174a 0x1b340f98880839b)) (q (w 0xb1c43f887d1106 0x4c40e68033004e 0x4c41a141cd906e 0xce01981cd10ce) (w 0x14fc06486a71935 0x2eec07e816b0162 0xb1c02787a503ca 0x13e01387cb0e36))) (q (q (w 0x115c2788c3b135d 0x17fc31f863109f2 0xc3c43e83491266 0xe3c45841cd876e) (w 0x229c45d88bf1122 0x7ce11c87a10eca 0x219c13e804f0399 0x11820e6c0270066)) (q (w 0xcc02781cd0d4e 0x47c129404f90ce 0x2c439d41cd81fa 0x9c023816b0ef6) (w 0x18c41d784f48417 0x22044998aff16a2 0x21f4444888310f2 0xedc18782390eca)))) (q (q (q (w 0x82c11bcba50f1e 0x9c3e5871b039a 0x13c433827d0066 0x56456680aa839b) (w 0x10c76f8a1d0dc2 0x654069856d0096 0x2c401082d5037a 0x111c0b5816d02de)) (q (w 0x2eec18e80fd0676 0xb1c3d281e51a32 0x9c3e586cb0e36 0x13c433827d0066) (w 0x13c0e681a5039a 0x22ca019c6ab0043 0x1c7c2ae404387da 0x9c16380331112))) (q (q (w 0x2202010c8670042 0x220c43c887b0e02 0x36e2019c87f1112 0x24cc3058cd90c12) (w 0xb1c43f88831102 0x1f1c3e589bd10ce 0x9c5d2878f076e 0x3240b540218042)) (q (w 0x12ec5b48809135e 0x24ac43c846117d2 0x8e43b2888310fa 0x61c3558837110e) (w 0x9c43380210aea 0xe6c745404f8d4e 0x2fa45a8803d0816 0x21f41e288791646)))))))) (q (q (q (q (q (q (q (w 0x1bac11c87a10eca 0x220c33287490f96 0x6e403188788157 0x3d2c40f8bd10156) (w 0x220441b85db002e 0x842ba88891106 0x1f2c36586eb009e 0x219c13e86650e92)) (q (w 0xbc01040ab804e 0x1d4a010c0ab009e 0x34e44187ef086e 0x8e43d0887d02de) (w 0x1f2c3658a770156 0x2204027888904fa 0x5c4010802710ce 0x843e586cb14ee))) (q (q (w 0x219c13e80ab004e 0x11fc3284021809e 0x2fa027c55507de 0xdb47af40ab9ebe) (w 0x207a074c0e9017e 0x21ec22b816d028a 0x12ec53c8b2b1012 0x21f44438481095e)) (q (w 0xb1c41b868510fe 0x1d742b8802110ce 0x220c01380170cca 0x11540b789f6828b) (w 0x1d9443e83b904aa 0x10e423041598472 0x51443382c702b2 0x8e43b2887d0042)))) (q (q (q (w 0x5664258017004e 0x10e459e80471455 0x84163843508aa 0x2614425814510ce) (w 0x21f401381590cca 0x2fa0a2c6a7110e 0x78441b415989a2 0x21e20c3c87d110e)) (q (w 0x221c0c385971762 0x220443f888910fa 0x8e43b287a11106 0x61e00b8027028a) (w 0x61c0dcc02f106d 0x12d20c3c017028a 0x137c3c685c7075e 0x222444385970bb6))) (q (q (w 0x1f2c4de87a110fe 0x2e943c783b70f8e 0x8e444081ef1106 0x61c4338027028a) (w 0x221c0f58968837b 0x22040de85771112 0x1e843e8878f1106 0x840c38239174a)) (q (w 0x61e013814510ce 0x841638a7902f9 0x5142b8887d1112 0x5bc29541bd804e) (w 0x73641b83b910f6 0x6f40e68a790349 0x1d943e884cd103e 0x8416385710472))))) (q (q (q (q (w 0x9c440888310ce 0x6f643e81451112 0x51443381cf02c1 0x21f401081f7037a) (w 0xe6c39a4161837a 0x2ec441a82a90a12 0x58443c859116a2 0x2224440888310ce)) (q (w 0x8e43d0876510fa 0x5140dc8027028a 0x1eec0274161837a 0x9640c586ef0e5e) (w 0xfdc58f8a7504b6 0x1f2c47587a10d96 0x19a4010887f0472 0x22242ed887d030e))) (q (q (w 0x5840f78883028a 0x6f6013888110ce 0x1cbc43d838d01d9 0xebc3dd804f09fe) (w 0x171c3bb872b103e 0x20dc2b584cd14ea 0x23ac3e886cb0f1e 0x8e43e58ba50c66)) (q (w 0x6f42bb81ef0bb6 0x61c33488670042 0x222401388811106 0x13e0b0887d028a) (w 0x13a076c0170889 0x4246fd41458d56 0x842b88a7910f6 0x2224440804f10ce)))) (q (q (q (w 0x8e43e88017106e 0x19943ae87cb0d96 0x20dc0178027058e 0x13c3578145002e) (w 0x212c357804e8043 0x1d4c6d48078805f 0x176c0f78c110fde 0x1cb203cc88902ee)) (q (w 0xe5c218805d020e 0x9ec28989590c1e 0x1d4c3f78a8f0d22 0x111c53b881f1822) (w 0xbc027817102ee 0x26f411c87d10f42 0x176c43387cb0d96 0x220c44081451112))) (q (q (w 0x2aea010c0270042 0x201c0b5402f82ee 0x1763548020809f 0x13c2083c1730fdd) (w 0x11c4d7800908e6 0x6740964145943e 0x82096c57110fe 0x160c18c41618d62)) (q (w 0x219c13e8187910e 0x1f8a0dec02700ba 0x1663e586eb00b2 0x6f601086ad0379) (w 0x56e010815b106d 0x21ec25d81090279 0xb1c53c888901ca 0x8e43e881bd0ae2)))))) (q (q (q (q (q (w 0x19943ae87cb0d96 0x9c440815b10ce 0x8443e8ae500ba 0x1ab4010410982c2) (w 0x5c0dc8108827b 0xe5c5df415b80ba 0x21e412a85ff0cda 0x2ee4361878b0386)) (q (w 0x181413e86451a82 0x1d9408485770042 0x1c6c11c87d10f82 0x1f2c36581ef14ea) (w 0x58602e888910ce 0x17fc27c841d0289 0x17412a828701ca 0x65c39241458212))) (q (q (w 0x7ac3618e9b167a 0x2e943c7871b0fa2 0x1f2c36581ef14ea 0x6e611c87650386) (w 0x130453d80931b61 0x21ec07284ff0962 0x21e441a8b270372 0x1d940848161028a)) (q (w 0x219c332875d0472 0x221c3eb805d1112 0x844408017106e 0x8609e815b004e) (w 0x2b34206402790aa 0x246b5831501d6 0x1760b5816f0232 0x20cc42382e51079)))) (q (q (q (w 0x2862049c0170042 0x146b583150f52 0x46c02e40eb8006 0x36c0758a1080bb) (w 0x24e010809310aa 0x24c084c1db004d 0x4f60be88888127 0x1a9c2b9831b106e)) (q (w 0x6220a2c87d0126 0x17c418182fd03ae 0x36c353805d0d8a 0x5160498145004e) (w 0x21f20adc6a70125 0x30b41e084170f5e 0x11c0048f5b095e 0x586013809313be))) (q (q (w 0x58409ec13d10f9 0x24cc57f415b82b6 0x220c0b0c8811112 0x56e0ad883682fb) (w 0x126c0ca83711375 0x514027c0db009e 0x20da0a2c02702b6 0x19fc004415b827a)) (q (w 0x277c0a286a70d8a 0x220dcc0270126 0x12e20dec0471882 0x1ffc3b941cd963e) (w 0x2dcc6ea8682839f 0x33c26882e7094e 0x56a067c53b0606 0x277c0dc8571037a))))) (q (q (q (q (w 0x24c0a280270d4e 0x1dc406781888373 0x258c004805d1ab2 0x9c4ef83fb01b6) (w 0x42404981450372 0x212c049c6af00bb 0x516357884a819f 0x33c02e86ab01e9)) (q (w 0x1b2c3ae87d10ae6 0x6c43e586650472 0x17401380cf01b6 0x6c6355805c81eb) (w 0x24c0d884470cc1 0x3d402e80cf02e2 0x2452780e68127 0x24c06783fb01b6))) (q (q (w 0x3d402e80270586 0x212c356805d8212 0x1c6038805c8127 0x15413484490105) (w 0xba400d8ad30312 0x240508a0f0232 0xdec1b7816b0be2 0x1246a480db0936)) (q (w 0x355a00dc0db02d6 0xdec051836d0f86 0x126c004801b0be2 0x15cc038805d1a92) (w 0x24c06d816b0092 0x13c02e86b1004e 0x1743568093004e 0x64c3e981ce8037)))) (q (q (q (w 0x22024c05d0da2 0x11ac15b404f8c82 0xac40d386f480e3 0x242f880a31ace) (w 0x36c1ac816b01d6 0x46c3b88188819f 0x12406d89631a9e 0x33c16186b1009e)) (q (w 0x9c00d809300ba 0x2e5200dc02703b6 0x12606b816b02de 0x21f452e80290fde) (w 0x13e441887f110e 0x258c2ac80a10a95 0x352402ec01b01b6 0x6c01385730d76))) (q (q (w 0x26bc49440939096 0x1aac444810b0143 0x212c014886710fa 0x212c5598093004e) (w 0x10742904093804e 0xebc1b88177082a 0x24cc0f78535126e 0x220c440887f110e)) (q (w 0x8e43d0809310ce 0x21f400d83b70f8e 0x33e01380291096 0xd1408f81950271) (w 0x220443f88871a92 0xedc3e380931106 0x33c01380d702d6 0x114c2ac40cf9096))))))) (q (q (q (q (q (q (w 0x219c42580db12c6 0x9c00d80931102 0xa0447d804e81d7 0xc00280d702d6) (w 0x6c11c87a101d6 0x9c42580930ae2 0x24e0138999019e 0x24e0498493004d)) (q (w 0x9542ff841d18bd 0x24a067c87d0126 0x5dc60840d78786 0x65400d84bf0a6e) (w 0x15d44258b5f1c0e 0x9c06b80cf0126 0x2202049c0cf0d62 0x219c00d888300f2))) (q (q (w 0x1e843e889bd0f1e 0x8e43e58ba50966 0x33c04986ab01ae 0x221c06786b11096) (w 0x1e2049c6a700f3 0x1a9c09e40cf8d5a 0x15cc35d8079106e 0xfd420b40d78036)) (q (w 0x1c453f81230a7a 0x144004829908e6 0x1e44ef8047079a 0x9c06b815b00e3) (w 0x151441b40d78126 0x1d2c43e40eb90ce 0x277c1e6805109f2 0x35a028c079004e)))) (q (q (q (w 0x1e4357805101d6 0x9c4058855880a3 0x264415583250846 0x24cc32c8ba51112) (w 0x21fc41b8881097e 0x220c00d805110ce 0x35e013807913be 0x15c403c89df0379)) (q (w 0x2204366828481eb 0x42e00d802110ce 0x35c028802701ea 0x68c07540d7906e) (w 0x14406b80270aea 0x214475888881af 0x2462084730aca 0x3f40818047103e))) (q (q (w 0x8406b82850216 0x219c03c802713be 0x14425f88811106 0x1e2028c8370036) (w 0x33c02840858d5e 0x1444ef805c80a3 0x93a02ec02700f2 0x215443e86a700e2)) (q (w 0x14401088671106 0x1e4332898500ba 0x13345aa80d280bb 0x219c44188811112) (w 0x1e843e880510036 0x6e049823910fa 0x113c632405d80ba 0x14444480090142))))) (q (q (q (q (w 0x1a9c43e807913be 0x392038c079004e 0x277c05f83df095e 0x1c406880790d4e) (w 0x174028802710fa 0x6e04280cf0036 0x12bc7ad880f0011 0x15cc09e86cf0bfe)) (q (w 0xa2c41b887d0692 0x14601381310036 0x21f400d812710f1 0x6c43e82f900a2) (w 0x2c46a840518262 0x328402ec5910456 0x1c600d8879106e 0x1e6441887d0692))) (q (q (w 0x3a2a028c01b00a2 0x22242ed8b1f0202 0x2fbc23e803d0302 0x18fc36487490f1e) (w 0x19942ff87a1174a 0x76c43f8933196e 0xd2444088791106 0x20dc00b86690036)) (q (w 0x220c43e834900e2 0x6c0288867004e 0x2614620833c80e3 0x21e44418665027a) (w 0x6c028857110fa 0x76c3538071004e 0x5e41b8027002e 0x5e00b801b00f1)))) (q (q (q (w 0x8442a81db0475 0x2fd408f8b9280a3 0x5c35381a50766 0x13e401088550036) (w 0x3f44d7849080e3 0x36c54b816b08ae 0x19943ae801b101e 0x1c4010885503b6)) (q (w 0x6c1a4863f00a2 0x2a6c2434051802e 0x203c06d8c290366 0x14443e40718036) (w 0x3c0425d8a9880a3 0x21e40ee88870b22 0x5c06d801b00a2 0x1a9c1d94079804e))) (q (q (w 0x7745a88f0102de 0x9c00b80db10f2 0x14403c8665130a 0x14643e88830036) (w 0x59c17585e70a61 0x76c4b188870052 0x5c01088550036 0x69408f83b280f3)) (q (w 0xd2400b86a70c7e 0x5c4b180790036 0x173203cc02110aa 0x21656983110426) (w 0x8e413b87a1009d 0x36c00d887f110e 0x1e400b8051004e 0xba42ad8be8809f)))))) (q (q (q (q (q (w 0x2a4c25780fd19a2 0x26dc6838889152e 0x36c26a86a708da 0x24e00d887910ce) (w 0x5c04986a70349 0x13c02880270036 0x21ec0b682d8809f 0x12bc25d89b71012)) (q (w 0x24e06d80971102 0x11b46838b9f135d 0x3c0438440a181b6 0x21ec16c816f1822) (w 0x36c04b88810142 0x219c43c88550692 0x1e400b801b0042 0x21f44418051009e))) (q (q (w 0x6c4fa8070802f 0x221a027c84b004e 0x36c00d887f053a 0x12cc3c0884b004e) (w 0x5c3578883009e 0x1463578016809f 0x212038c145002d 0x3a3c1ad8d5d0562)) (q (w 0x215423680db1782 0x1c400b801b0042 0x8600b86af009e 0x5c4223807b10cd) (w 0xbd203cc0170d56 0x1c842758df30682 0x12f431d82710c86 0x36c440484570a0a)))) (q (q (q (w 0x207c1df80ed0922 0x221c43d888102e2 0x219c441887910fe 0x1d7411c87c10ae2) (w 0x8403c801b0cca 0x14400b804f00e2 0xb2c2bd89128043 0x5c0bb8070809f)) (q (w 0x3c04027857c80e3 0x220c43c887f0fde 0x268c3a380710036 0x76c010c0210966) (w 0x3c04233404f804e 0x5c0bb8c110fde 0x1d2443c80211096 0x12cc4d186c70cca))) (q (q (w 0x144441801b009e 0x212c010c6ad002f 0x21f41d983e2809f 0x13c354816f00a3) (w 0x2e3c2ff4071802e 0x1fbc028842902da 0x1aa400d8879110e 0x21f4038804f002e)) (q (w 0x144358801680a3 0x36c68340518042 0x13c013811f00a2 0x154144808280e3) (w 0x62438c8ad316ba 0xac400e87c30622 0x35747478a97095a 0x5c06d89b708da))))) (q (q (q (q (w 0x14400d804f004e 0x392440b401d80e2 0x1fbc21480ef0bfe 0x221c43e80410092) (w 0x13c013801d10f2 0x7600b86b10036 0x14405040498212 0x1560278027003a)) (q (w 0x221c43e809301c9 0x1aa400d886710f2 0x9c00b801d00a2 0x1ac40248055009e) (w 0xc4c00bc021002e 0x760af80168037 0x864418da9110d 0x1764104825104ae))) (q (q (w 0x21fc00b85730932 0x21fa013c2390f42 0x21f450c81950166 0x16ec3428883110e) (w 0x21fa024c0170412 0x221c50c81951c96 0x12402d85651106 0x9c10484b30f02)) (q (w 0xf3424a4027802e 0x15cc11380170412 0x5c20183cd0fd2 0x9c2b981d08093) (w 0x197c0af404f802e 0x22027c04f002e 0x31f41ed822d013e 0x16c2b9894b1356)))) (q (q (q (w 0x9c02786a71c16 0x17fa013c0170412 0x7b4209841d063e 0x13bc2cb83af06e2) (w 0x21fc49982d1126e 0x2204443888310fa 0x1e443c082390f42 0x9c027c4030966)) (q (w 0xd84285405183ca 0x24dc5938b51080e 0x24cc1688879103e 0x2154441883710fa) (w 0x1bac11c8765110e 0x15625987810f96 0xb4402a83af17e1 0x14400b868503e6))) (q (q (w 0x2862028c1e5004e 0x220c43f8345032a 0x12cc3c088871102 0x87c37f81f480e3) (w 0x2d444cd860d0a16 0x207c01e84ef0b2e 0x21fc43c834900aa 0x221c441883710fa)) (q (w 0x1bac11c87a10eca 0x6c25987470f96 0x144038405583e6 0x19644654051804e) (w 0x1ee4628079916e 0x20e452868902d1 0x207a028c0510d65 0x10944134085884a))))))))) (q (q (q (q (q (q (q (q (w 0x1ee2049c659111e 0x115c21186551d7e 0xebc27984ed01fa 0x159c27c847d0b62) (w 0x22e42c88b51007a 0x8e43b28865112e 0x12cc3a387cb0dd6 0x24c050c3b7061e)) (q (w 0x161405283d88127 0x33e00b8cd50672 0x2122068c6a700a1 0x35e41f80d38cb2) (w 0x1fac53483af02c1 0x5c259879100d6 0x35c42140db9106 0x14401380da81af))) (q (q (w 0x20c45340db81a2 0x3ae14780168107 0x5a076c291002d 0xd2c00b40ef869a) (w 0x406101801681eb 0x5a081c20d002d 0x257400b41098412 0x46609b80168217)) (q (w 0x5a08dc135002d 0x4cc00b411f8252 0x49e09780168247 0x5a094c32d002d) (w 0x47400b4125824a 0x4ae0958016823b 0x5a090c121002d 0xcd400b412f8662)))) (q (q (q (w 0x4ce19980168263 0x5a09ac353002d 0x6c0fc41378672 0x4f600d81f48273) (w 0x5a08bc01b022d 0x7ec00b4145852e 0x57e103801682b7 0x5a0b3c295002d)) (q (w 0xd4400b4181864e 0x68e1a780168313 0x5a0d8c32b002d 0x28bc00b41b393ae) (w 0x6f656f80168373 0x5a0e7c9cd002d 0x2c1400b41d19352 0x7765fb801683af))) (q (q (w 0x5a0f0cc0d002d 0x150c00b41eb8a82 0x7be535801683db 0x5a0faca85002d) (w 0x33e400b41f98cae 0x80e67a801683f7 0x3622103c585002d 0x177400b42098036)) (q (w 0x83651080168417 0x5a109c5e5002d 0xc8c00b421f860a 0x93e68980168477) (w 0x5a129ce23002d 0x1db400b42559c5e 0x9ce6f7801684bb 0x5a13bc01b1869))))) (q (q (q (q (w 0x306c00b427b9296 0xa066c8801684fb 0x5a142cb6d002d 0x382c00b42879896) (w 0xa3e32f80168517 0x5a148ce51002d 0x19cc00b42959a86 0xa666f18016852f)) (q (w 0x5a14ec5f9002d 0x1a9400b42a9983a 0xac64cb80168557 0x5a15bced9002d) (w 0x25bc00b42c38d72 0xb4630c80168597 0x5a16cc6f1002d 0xcfc00b42dd8dee))) (q (q (w 0xbd636d801685cb 0x5a182cedb002d 0x1c3c00b43118e16 0xc5670f80168627) (w 0x5a18ecf55002d 0x30cc00b431f9356 0xc9638e80168647 0x5a193c723002d)) (q (w 0x1c9c00b432b966a 0xcc657d8016865b 0x5a199c5e9002d 0x126400b433594fa) (w 0xcfe39c80168673 0x5a1a0cc49002d 0x1d1400b43438fb2 0xd3659280168697)))) (q (q (q (w 0x5a1a7cc03002d 0x89c00b4351962e 0xd4e3b78016844f 0x5a1acc741002d) (w 0x151c00b404d809a 0xd86409801686b7 0x5a1b5c52f002d 0x257c00b437b980a)) (q (w 0xee677d8016872f 0x5a1dfccc9002d 0x32cc00b43c387f2 0xf563bc8016878b) (w 0x5a1edc687002d 0x1eb400b43df8906 0xfa63f8801687c7 0x5a141c01b0505))) (q (q (w 0x19f400b405b80b6 0xfc63ea801687db 0x5a1f9c7cd002d 0x187c00b43f59412) (w 0xfe631e801687ef 0x5a1fdccd5002d 0x1f7c00b44078a5a 0x103668f80168817)) (q (w 0x33ca209c7eb002d 0x98c00b44158036 0x10a62b0801684c7 0x5a053c0a7002d) (w 0x3cc00b40af815e 0x10be7bd801681e7 0x5a04fc09f002d 0x52400b42a5854a)))))) (q (q (q (q (q (w 0xc8619080168293 0x5a218ca69002d 0x2fc400b443593a2 0x11163af80168873) (w 0x5a1ffc3ff002d 0x6c10e42338466 0xf3e1e78016843b 0x72200bc983002d)) (q (w 0x6c01a41c98036 0xd601388808037 0x2d441d784f90629 0x2842ed829b0b8e) (w 0x1e4411c87650126 0x35c44180938966 0x9c01a80d10106 0x36c0f280510cd2))) (q (q (w 0x28629c8192806b 0x177c10b83490c21 0x18c2068c2390f42 0x2e4046808f0bf6) (w 0x346068820881af 0x1ac11440db806e 0xfec10f80a0862b 0x14401a8314843f)) (q (w 0x111e1d78494862b 0x230441484251121 0x112406d80928893 0x47c353866910fa) (w 0x1f2c3758163001a 0x33c07e842301ae 0x20f2049c3b7061e 0x47c4418093101a)))) (q (q (q (w 0xd43538315019e 0x332a01ac02700a2 0x346a028c79d0252 0x1e745ed810b037e) (w 0xd40138571008e 0x64454380088127 0x9c2b880cf88da 0x24e0498047006a)) (q (w 0x11c3ce806b0215 0xd401385710126 0x21e419e887c80d7 0x220c0c882390eca) (w 0x1ac01a80270ae2 0x199c3e78a90806b 0x329c68e846d019e 0x100c027822680d7))) (q (q (w 0x23a43f9409383ca 0x93c31882ff0ace 0x37422b82e704e2 0x57c0ad83d90bd6) (w 0xedc18780291ad6 0x7cc6a988be819f 0xf6406785eb08ae 0xedc187802902be)) (q (w 0x33c09485ea819f 0x57c2b880510052 0x9c409484fa819f 0x281c2dc8195022a) (w 0x144453815f03ca 0x15c404980cf11ce 0x57c01a8883004e 0x24e6b58a1880a3))))) (q (q (q (q (w 0xd4028887d0052 0xc040d3835880a3 0xa643e28182819f 0x56c04f84130326) (w 0x36e01a8051019e 0x60e02389df07d1 0xd4c08d85eb0011 0x64601a80db026e)) (q (w 0x9c40c183ff046d 0x10ba0c1c0cf049e 0x9c0c181190126 0xd4028819101b6) (w 0x8b46b5824c8307 0x2d941a983570012 0x5140fc8c4104f6 0x33c06d83310306))) (q (q (w 0xd4013857100a2 0x11042d983ca804f 0x11bc1a88abf183e 0x42413180f50326) (w 0x12ec44340358826 0x379c58a83ef1012 0xd418282bf08de 0x9c09984130d52)) (q (w 0x10641d284f0806b 0x1932028c38508c6 0x1441b740db84ce 0xd41be8d0f0782) (w 0x36c0c94035804e 0xf64237800901ea 0x98c099815f0212 0x60e134837280a3)))) (q (q (q (w 0x64644483b30a01 0x17ec4328dd90c55 0xcec0c8888683f3 0x21f401a86a900a2) (w 0x108a01ac0270266 0x17fc0b284af0fb6 0xdbc20c8463083a 0x9c1be86e5070a)) (q (w 0x9c354887d00a3 0x646354802682cb 0x16c40b184050c7d 0x220441b88790766) (w 0x6443e586eb1266 0x46c004816503ca 0x42407e811f02be 0x15c43ce803510fa))) (q (q (w 0x9c40c340358212 0x4240c8c6a902cb 0x22da11bc027006a 0x378445c424d84be) (w 0xbd212fc24d0c8a 0x60411b810b01b6 0x9c0af80350252 0xce430b8250806b)) (q (w 0x36e01a80270ae6 0xd4c08d828f0011 0x17141284237826e 0x36c11b828f81da) (w 0x28206dc035004e 0x2211bc26307f6 0x3f42e280ef00a2 0x94408d8119023e))))))) (q (q (q (q (q (q (w 0x21f40138035046e 0x60c077819280a3 0x47c131887d00a2 0xd411b825104ce) (w 0x6440974051804e 0x36c01a802700a2 0xa3c2b8879c80a3 0x9c01a80db00a2)) (q (w 0x9a435487b2806b 0xd4356802680a3 0xd62498678804f 0x4ba06dc4930011) (w 0x1a6c19c41838676 0x13a0c8c573064e 0xa3e0c8823783ca 0x1c214cc02319d5))) (q (q (w 0x7ca038c191051e 0x1e440c8c68503b2 0xca4681428f8966 0x1476f82bf8046) (w 0x1c4105828e8603 0x79401382070ae6 0x4c409a8054851f 0x81c038820b051e)) (q (w 0x1acc2b980270d0a 0x217432c886480ab 0x12cc3c8803280e3 0xe405c8d208067) (w 0x2bb426e83a30846 0x205c40f801103fa 0x215443d883710fe 0x8e43b287cb0dd6)))) (q (q (q (w 0x1a1409a86650eba 0xe451184288073 0x42444183e30806 0x154013887d110e) (w 0x6240d4819283fb 0xfec09880091432 0x1541f181fd03ea 0x7d640b8b508353)) (q (w 0x8e43b281350072 0x2d457587988073 0x21ec41b887f0902 0x1f2c375885510f2) (w 0x19943a482390eca 0x7f6441868509de 0x1560d48055004e 0x2d45a8881d0845))) (q (q (w 0x17b444a88a1007a 0x154462884710c6 0x7cc37587650e92 0x9c3e582390cca) (w 0x21f408481a90d0a 0xe601c888280ab 0x1540988027110e 0x328a02ac6b310fa)) (q (w 0x8da0d4c1e50212 0x3e1467542078212 0x12cc3c084c30ace 0x22651d8088846f) (w 0x22604483e3046d 0x8de1e28cc30825 0x3f441b84230162 0x42402a828f8ae2))))) (q (q (q (q (w 0x20420c4207840e 0x28640048acd0046 0xe419f81fb0646 0x15cc02d888707c6) (w 0x286414c80088103 0x221c1f1803903f6 0x22040448882860b 0x3f40138081060a)) (q (w 0x206103888700aa 0x1064044c41d1335 0x95c0858a190046 0xe43d0833f025e) (w 0x9c44383e30472 0xc1635982070102 0x4bc08582991431 0xa6401c86b28533))) (q (q (w 0xf8c0138081060a 0xca040c207110e 0x1e440f281090322 0x64604080270966) (w 0xafa103ca570415 0x2c42438a190006 0x7ec41b820b8846 0x35c10e40398072)) (q (w 0x228421180bb007a 0x211c4318895049a 0x1a140f98039118a 0x1d243e586eb01fa) (w 0xc3c25987910cca 0x15cc1038191076e 0xcc01380550102 0x1540138573040e)))) (q (q (q (w 0x7f435940398102 0xe40408027110e 0x156661801c8073 0x164201cc03910f9) (w 0x1f2c3758427007e 0x19943a482390eca 0x2063538038807f 0x196457f81e5088d)) (q (w 0x226c44e88a30ace 0x16c2598791113e 0x86410441918ae6 0x122458c8659047e) (w 0x10b425784a708ae 0x2224226848d09fe 0x100c11280b10176 0x2bb20fec111021a))) (q (q (w 0x3c2d88d2109b2 0x8e43b288c10ace 0x12244f882d4857f 0x105c03a83af0342) (w 0xafc226841d0866 0xdc41c2822903ca 0x100c0fe815d19d6 0x1d943e5871b07c6)) (q (w 0x16c25987810472 0x644088810d0ae6 0x24743813280eb 0x1074257833b18ba) (w 0x113424684ff0d22 0x1f4445888b90bb6 0x358422641a18472 0x217c2fd886515fe)))))) (q (q (q (q (q (w 0x1e441f181a100ea 0x6442b9805b0966 0x6863c385a680eb 0x6820fecebf021e) (w 0x3c67586b506e2 0x12341ca81fd044a 0x10c46388bb089a 0x44403a88b310c2)) (q (w 0xf8c2018669021a 0x15cc02d84b30f02 0xc5c44440758322 0x170a03ac19100ea) (w 0x2d6c501841d18da 0x20fc42488031082 0x15cc02d84b30f22 0x206405184a4821b))) (q (q (w 0x219466180b70012 0x3f454083170162 0x1bac086819100ea 0x20401c80270f96) (w 0x2c402a407587c6 0xfcc158410d8846 0x8c10941918d6e 0x3f408688368047)) (q (w 0x2d12086c109043e 0x8dc0048019037e 0x15c41f18c79078a 0x4ec0d180a08343) (w 0x80c10f82990fce 0x1d408685710342 0xe601c802707c6 0x4f203ac6210439)))) (q (q (q (w 0x2c7c10b89c90df6 0x19642ed86350a12 0x227441a8b51007a 0x1bac445889f1136) (w 0x8e43d087650f96 0xa6a086c6650e92 0x166c484413d9e86 0x864157864b04ee)) (q (w 0x224479084fd0ace 0xfc216888f1e86 0x8e43e8857300b6 0x13fc22684b30f02) (w 0x8c25541a18222 0x20401c81a48047 0x3f42224039804e 0xe443e40819502))) (q (q (w 0x26c1f980088073 0x4241f1821f00aa 0x107c3818080837f 0x1f2c22684b70dd6) (w 0x221c35480e510f2 0x2154354888910f6 0x9c01c81bf106e 0x20601c86ad10fa)) (q (w 0x246a0dfc6a90071 0x12dc25885e30bc2 0x3940b4819904ea 0x220449981871112) (w 0x5a6259878110fe 0x1ba402c85e304ed 0x1fbc0b4819904ea 0x220449981871112))))) (q (q (q (q (w 0x21ec259878110fe 0x20dc443826300a2 0x9c04081bf0072 0xf14107405990aa) (w 0x221c07284bb1012 0x2040df83e30ae2 0xe43568059004e 0x9fc360405990fa)) (q (w 0x61c0e1830d03aa 0x221c42a887910f6 0x1d943e586eb1112 0x9c0df88370472) (w 0x191a0b4c08100b2 0x70c0ff830d03aa 0x215443c887b1102 0x1f2c3758889110e))) (q (q (w 0x5a441b82390eca 0x20402c8027037e 0x159c03a405990fa 0x1e4445c88c111be) (w 0x1f2c37581d50966 0xe435680588103 0x16c1a182a88073 0x327472040598ae6)) (q (w 0x24097805901e2 0xe42498731085e 0x1662b983390212 0x15cc02c82070889) (w 0x37341354059804e 0xb8c14282b912ca 0x1a7c00486b70146 0x100c78882a90d66)))) (q (q (q (w 0xc7c1ea827b0292 0x42402c8227028a 0xe202cc039004e 0x9c41844035806a) (w 0x165c0e285eb095e 0x228444d85910ace 0xc3c25987811116 0x3c60148883076e)) (q (w 0x17bc01e862101a1 0x1f2c3758879076a 0x12cc3c886650e92 0x346014800b1106) (w 0xed45a884270741 0x13bc068888f0fe6 0x220c33287490eca 0xf403a40d18472))) (q (q (w 0x34444a824d076a 0x19943a487cb0dd6 0x2c44184b30f22 0x20dc01ec0f10052) (w 0x2d4203ac68503e6 0xf4068c8911e4a 0x8e43b280750732 0x99c127403d9106)) (q (w 0xfc400185eb0602 0x9c01e88870082 0xf601a80590072 0x87403783750a65) (w 0x3974446862103aa 0x229444c88a7140e 0x1bac3c8803d107a 0x16401a87cb0966)))))))) (q (q (q (q (q (q (w 0x102c4d34035804e 0x17ac06a800905ca 0x51412e84030fca 0x1642b88035044e) (w 0x1ab402d40358072 0x15cc440803d8d4e 0xdc4007851480b3 0x65405884e1044a)) (q (w 0x93c17e835905c6 0x33c03b82ab0326 0x1d942958888801f 0x21ec353800f0472) (w 0x1642b9803d1106 0x5346e3400f90fe 0x20fc5018dbb1092 0x16400787650f22))) (q (q (w 0x220c35382390966 0xd43568573007a 0x3e43e80270072 0x1660ad809f0825) (w 0x682037c10d1145 0x3d0c09e8317163e 0x1d611c87a1112e 0x2f2431b83750101)) (q (w 0x1e442b38075084e 0x1d94068806f0966 0xfc26140758472 0xe640378075111e) (w 0x3c01388830d4e 0xfe01a8573007a 0xed42b3840f0439 0xd4356803e80df)))) (q (q (q (w 0x1e440ea806e807f 0x188425986c90e92 0x229c72e888d0cca 0xfc41e88a51132) (w 0x9c2b9803d001e 0x240443d400f806a 0xcec50b8b510ece 0x524444881f01fa)) (q (w 0x424353832d04f6 0x1ab44418145044e 0x285c66b850e807b 0x9ec0a480fd0676) (w 0x35422b8059063e 0xf42b889e5037a 0x89c2018145004e 0xd400786ad1106))) (q (q (w 0x3e057887d0072 0xf62013ca410869 0xd6084841308de 0x13c201cc6ab00d5) (w 0xf7a01ec51708d2 0x2d145bf857104a6 0x11b40bc89b1098e 0x27e201ec00f007a)) (q (w 0x1ac402d403f934e 0x1be2b986ab00b3 0x220203ac6ab001d 0x34c420407783b2) (w 0xcec3304081907e 0x33e0378133013f 0x1e0468c837101f1 0x794440807b0966))))) (q (q (q (q (w 0x1d40b280ce80f7 0x3c358800f00de 0x346358800e819f 0xfa069c3c50825) (w 0x193417a40d58302 0x34c543846501aa 0x33c084857100ea 0x20ec5ad85b4819f)) (q (w 0x34e42088491072 0x221c43f8f651111 0x220411c87a11106 0x42403a80cf04ae) (w 0x33e10f800f0d62 0x1c642f807110c1 0x132c1c2802b0951 0xae21180b111de))) (q (q (w 0xac040c0811085 0x46c20986ab00e2 0x79406780fd001e 0x42403d40f18212) (w 0x3c35880f100ea 0x1fe432c87f680f7 0x23bc0bf85890ff6 0x1b240b18423098a)) (q (w 0x1c409e80810cca 0x3c35880718d56 0x1ec06781e501fa 0x1d473a407b8212) (w 0x2182040c57304a2 0x65442e885f068a 0x1e041148a190056 0x165c621402b8966)))) (q (q (q (w 0x1e84015883f1086 0x94412b86b10472 0x20407e800f110e 0xae03a80cf00f6) (w 0x217c432845b10c1 0x200405440f190c6 0x86c07881470286 0x1ad410486d30432)) (q (w 0xc8c1518071006e 0x108c06b800d013e 0x1b7c07e800f02c6 0xc3c33286c90472) (w 0x1ec040802b076e 0x33c08f8075103e 0x3600786b1106e 0x1ec3d2806f001d))) (q (q (w 0x28c105402b801a 0x3f421180b1094e 0x215421188ef0996 0x1ec06780fd001e) (w 0x3641b800d0056 0xf8c067819100a9 0x34147402b8092 0x3a01bc02b019e)) (q (w 0xac2b8800d0072 0xae01b802b0f4a 0x23bc41281950425 0x215426588371936) (w 0x3c00e83f30046 0xe200ec0cf01fa 0x3c006801d0ae2 0xde52f84228047)))))) (q (q (q (q (w 0x20e441d8307091d 0x4ec22b8855006e 0x19943ae83c5097a 0x15c4094815f01fa) (w 0xac00e8023001a 0x4ba01bc00f019e 0xc2c1284039807e 0x3c44056838b01f6)) (q (w 0x2fcc01c80ed02f6 0x1aac42a88ef1972 0x3f400784230162 0xac0118037019e) (w 0x3400e8571078a 0x1abc007400d906e 0x3c357800c803b 0x1e9c444400d815e))) (q (q (w 0x220443c887b103e 0x69c2e682de8047 0x4d407786b70326 0x8d402c8109025e) (w 0x1cc421782d9025e 0x12411385730672 0x34007843b0806 0x464004402b8212)) (q (w 0x10ec01fc11b006f 0xa32024c445001a 0xcfc11682971962 0x124103857304f6) (w 0x3f40158109001a 0x1aac330402b888a 0x124c00782d10676 0xac0068403044e)))) (q (q (q (w 0x126068800f0d5e 0x9c4318825f0b91 0x1aac1ec85eb08ae 0xc3c007815f006a) (w 0x156006803d076e 0x4dc13886ab030d 0x124007803d00aa 0x1e4403b403d8056)) (q (w 0xf401580490966 0x1f9406a405583ca 0x3402a81450682 0x15603a802b0ae2) (w 0x15403a8033063d 0x340158049007a 0x3c358800f0d5e 0x17ac72080088067))) (q (w 0x12603c88be807b 0xb6c05186d50a99 0x45401e841305d6 0x4a40af800d0bd6) (w 0x220c0f280490066 0x1ec0750056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(6,15436529710),(7,15436873774),(8,4464621029224144429063),(11,139100167577754),(12,14161666199),(13,130870426294833415283007510),(14,16711991342),(15,129208119517298),(16,13577920662906461806640),(17,9298212975323011842074),(19,120408805466250),(20,9150666050926625734753),(21,129208052596782),(22,1974396),(23,911196412764967734312945967151),(25,126454441656366),(26,66196289452659523588243502),(27,120406926311558),(28,76171477238712273909137522),(30,74962256289184322560090158),(31,14698111110),(32,1035928528602734689),(33,8855491124144945102947),(34,37783101309056312618115089),(35,14698537099),(38,136901480046743),(39,614090803668837671670008143914),(40,72846414640353093813936174),(41,8855419053355559485469),(43,1085496718316495055),(45,1135039063265132590),(46,34155733432794977891770391),(47,121510666289266),(49,827030393626228414561368268831),(50,69520835506133846121111594),(52,116562125750425),(53,76171477274748770261057650),(58,16980426798),(59,109416420787298211269074986),(62,113813144936583),(65,623994323983120713863026966570),(66,702630268930629711),(67,136903895752851),(68,13577920662914649956400),(72,614089292400855657995992023155),(73,100616723554350),(75,129208119640178),(76,70730241049186287003713650),(80,98967590617134),(82,950359589014364275),(83,87421510377586),(85,15503884495),(87,1302574),(89,307045703955184264552217583654),(90,58492806847479776270408966350062215195),(95,15503917263),(97,1035941174261735538),(98,87421510426759),(105,623994323983066660774779109406),(107,916146359717950851494646571027),(109,113811735593098),(114,138553095626840),(115,936862532618076299),(116,16711999695),(117,12148170899),(118,12148170866),(119,16980091061),(121,1080993118688264238),(122,12685058205),(127,1841989291971141638),(128,15772000427),(129,15771984011),(131,10671562768),(132,15771983918),(133,98415552807026),(135,23576710133417695275835402),(137,2332742040212813377453618920415254),(139,10404368996933625331722),(140,14698111115),(141,14698111123),(142,10671595675),(143,14698127515),(144,10537361555),(145,14698143899),(146,10537361547),(147,10671579275),(148,12013887643),(149,10671579283),(150,579425456084811334407837638703),(151,12617924778),(152,12617859226),(153,12617924762),(154,16980091037),(155,11946770586),(156,1342130966025822218),(159,69519064483545852848431127),(162,12282388594),(164,100616723734642),(165,1085494517681938478),(167,1121523314097201198),(168,8855477585310865481842),(169,37782879903088132489469969),(170,72846451587877838416691314),(171,856725236946700783730016108570),(172,136904701501593),(173,11611234350),(175,11476754478),(176,109417084888105854285258826),(177,157232243359758),(179,12282388627),(188,120960977158258),(190,109417084915129658790273098),(192,12685041835),(193,11946770493),(196,16980091053),(197,222104838832168),(204,13208413748962376736809),(205,70730425570698803507068954),(209,12684992669),(210,1135039062526869710),(212,623994323614131779301460934702),(213,127004935774254),(214,1058472921126355058),(216,12684976283),(217,10671579270),(218,127004801294382),(220,12416622746),(221,1085496716705276043),(225,15054128499943426236495),(227,120406858940439),(228,32040334496790677406572567),(230,4237642504136547623886238370229647202535022673),(231,12617924747),(232,100616455241842),(233,113652235457531251960594505),(234,1288079526508879883),(235,16443154602),(237,15503646766),(238,129207382007947),(239,132506654679086),(240,129205234016395),(241,129208120254671),(243,51513710409124042249651836107134205999),(245,8486331036854419079215),(246,1022413883913068590),(247,120960977617043),(250,12987489698379782168655),(251,8523382164179311665183),(252,7505115550092952816780514607906870),(253,12617859219),(256,70730646661362233630933022),(257,136904365744242),(258,9150643533480057020530),(259,8670987648019868114990),(262,134153036259442),(264,1053936882281431087),(265,15771942958),(266,9298240006267967193133),(271,11409768494),(272,37783396497502135961526363),(273,1040451924339040370),(274,2080555022),(275,12281856078),(277,360331405596942367),(281,1135039063265132683),(284,413),(285,12416622762),(287,563012083009683516),(289,76171182081803195715403806),(290,1360113478899417102),(291,1360113478899384334),(292,1360112928808026126),(293,856720399398518237010145697818),(296,11812552750),(297,129207314825355),(298,828762948294205575),(302,134155586691186),(304,97318390079534),(306,97318121644078),(308,132503030603822),(310,2039904),(313,8043694750227223527580),(316,307043890308155370335036063782),(318,101167352037490),(320,120410080772243),(321,1992482575180009390086),(323,136903292002418),(324,1974481),(325,129208053096587),(328,139100369076378),(329,616549754395036687796541898776),(330,1135031363327942770),(332,579421832480525782656261963822),(334,129206375235757),(335,819754100241612915),(336,41210936224587150240700897138117329011),(338,756691059396722734),(340,16980091048),(341,11611021358),(342,59485265268544525803150469104295788561),(344,10537361542),(345,123709622444230),(346,311),(347,12684951709),(349,50583642456090),(350,9150666051477992169518),(353,126456119320623),(354,127558852075566),(357,9298276030114297864306),(359,1396146674501828646),(361,1396146674501730326),(362,1396146124410372118),(363,87419563778139),(366,846763050601955374),(368,43433863667738),(377,41875550215048038563308134632469749807),(378,846769099258085422),(379,981868841137872989),(380,1135039062124118113),(391,3449203),(392,1053940179675463727),(393,8633769856713981050927),(395,563003285842419738),(396,1053968764427460658),(397,9298240006267967594703),(398,129207784521867),(399,100616723710066),(400,8670798477591716356242),(402,71032730812568864195575854),(405,129204562944139),(406,129204562903086),(407,8080601746423671840815),(409,120960977551519),(410,9187293785461324038258),(411,995415927863992470),(415,15772024878),(417,15771967534),(418,108203325485551235583762470),(420,131955220553809),(421,1053962723153567791),(422,8670789457197181001843),(423,129205234032779),(424,14765744275),(425,120408469757998),(426,8855477611153214087283),(428,136901547188390),(429,103364764582035),(430,13024374137544222433294),(431,463901001343385614),(432,100615649935474),(433,34155733468823774910734358),(434,127558852468871),(435,113259362132060),(437,846777345394131058),(443,37783396492998536334155867),(444,1837524727892598790),(445,819748601005752435),(448,66192894918442902714834958),(455,7464798281412636652810498506235983),(459,1135030261802688605),(462,9731571736),(463,1058466323519627465),(467,127008761307337),(468,1040451924137287830),(469,87421510303878),(470,136355549880457),(472,9298068826046585380957),(473,138548934877277),(475,420),(476,132506923581613),(477,113812741824600),(478,1058469621382660119),(479,109413688991858),(481,1139510772894089331),(482,15167807602),(484,15100682268),(487,103366442541170),(491,30790016974870),(492,8634062630277010899082),(493,1139539913844285554),(496,53331616178190),(498,1013429216861216791),(499,74962256293718160435232903),(502,136904835522726),(503,6510313560),(506,12282224774),(507,940943845723931660218104897634),(508,136354609651826),(509,12148097178),(510,127008760717358),(515,1139539910623338610),(516,55501069833355360575853292907055538203),(518,101167351783538),(520,68725986951197),(521,94018043166766),(522,1342132619454013450),(528,1837530776011939919),(529,2080587798),(530,563012082338488349),(535,100617327558790),(536,14698496147),(540,139102919409821),(542,8855473083357954695207),(543,123709286916303),(545,118761349914771),(549,72544035498868365467181078),(550,68725987041360),(552,1080987069898670224),(558,4243188036147985244189),(564,120410819158130),(566,14698569842),(568,14161174642),(570,981901281160478835),(573,111838108831314865574789138),(576,37481165033591828967596120),(578,14563418204),(579,69521278336081311319507059),(581,563016481593032760),(582,68725987041368),(585,13893034119),(587,15100682264),(591,66528238829624),(601,424),(606,124258908258418),(608,481935743771099215),(612,1080977168387547161),(619,563012082338078737),(621,111829881506892948152139803),(624,517972787932479526),(625,1040455223813562482),(626,63779392733266),(627,4612194984015260409898),(629,544999334170386520),(631,66528037576777),(640,563016481593065532),(648,4464621029224211734575),(654,2535598341431173753980246311804957),(655,1044962120431624238),(658,12684992558),(660,4612194984014454849553),(667,26391433527334),(676,43433863667734),(679,544997684231733304),(681,8855085730906832756774),(682,563013732679901276),(683,1080987069696835665),(684,8486326530504804843567),(687,66196436765371994835509262),(689,1396198901304148006),(695,129208120270962),(697,15436898419),(698,15705333875),(710,68725987016733),(712,62128917250127),(718,544997684231667760),(720,37783396483989687744757812),(721,8523413684433464639535),(724,8523413689381266964527),(725,563016481593196636),(727,50029859676174),(734,157240564899854),(740,63779392602162),(741,3579064711049407315982),(745,132502292406318),(761,1085481320052777006),(763,1288055334031802385),(765,8634112154473641828406),(766,1040432124538380314),(768,62129386946608),(773,108207494967663784778072111),(777,96767157788718),(781,15033106512),(784,50032745373715),(786,1058472920119394418),(788,15637749806),(796,9298140883638408863804),(799,6510313552),(807,2072688),(812,4612203994514123972650),(813,136905640812658),(814,139104664330354),(816,9298276037814301646908),(817,8486331036855090610223),(818,428),(828,1117019166458962054),(829,409870999954382877),(832,981898528287678579),(839,1085494518957285422),(841,8523377660582100615283),(844,932357283320610930),(847,1085496713215565870),(849,9298276025714439249980),(862,213308745809960),(863,222652312666118),(864,224851335921670),(867,3481969),(868,3514655),(874,14094090329),(875,3350807),(876,886401642377635721902182293551),(878,3350811),(881,3383583),(885,3547423),(886,9298276032309361516649),(892,1121523315976249390),(896,896306371617738378730550288463),(898,127008761110663),(899,4612231017210728636476),(902,11437445227251558113302),(904,6288116497256650051988519800659990),(906,15101272268),(909,3547447),(916,136355885244595),(921,1062974317032202355),(926,1103511116020621519),(931,3481935),(932,3514703),(934,3187027),(938,1067473518478934130),(939,1085494515199189038),(941,100615985512583),(942,3514715),(944,127005002620974),(948,981893580485443699),(949,6715326496793754263686),(954,1040455770146414638),(958,97316510761006),(959,116562327077014),(960,3481959),(961,1040455772629549103),(967,3416427),(968,3481963),(969,13872514559911175979096),(970,972828103154065434),(971,129208120107191),(973,127005405274158),(974,124259512238194),(981,2072672),(984,3416435),(986,1085494518957006894),(990,13892198471),(991,50029859618835),(995,3449191),(996,58830448975883),(997,432),(1001,132503030833198),(1003,1974368),(1006,9150666051479267237934),(1008,9150666051479267491886),(1010,124259109585010),(1011,124255217016946),(1014,355814610286403609),(1018,1040455772629164078),(1022,1080943080708104206),(1026,74960116147105199498666038),(1029,132505043869767),(1032,7139707791294703840158286361124887),(1034,106394622792125097779667036),(1035,119857237205085),(1041,15100747804),(1046,8892339543313627709486),(1048,16624648679265192862998538),(1058,100949475383917387656323089),(1114,116010826260627),(1127,8265123180324087021594),(1129,14832836817),(1137,11142342353119804121105),(1140,9150621011629736509529),(1142,129206509478033),(1147,14564294809),(1150,13872496542763753201752),(1167,1771099123350428139534),(1172,129207314800794),(1173,9150666051479267827827),(1175,10268844060),(1177,128658296430691),(1181,127008089776263),(1184,1288072927291629590),(1186,11142297321521979711530),(1191,65287528696793287098974222),(1195,12322934001327489499150),(1200,123708951281809),(1201,12282224794),(1218,3514721),(1219,3449143),(1228,132506587684998),(1233,3481903),(1240,1139534415481421978),(1241,4169428061659701960721),(1243,120411019985010),(1245,1053968764359983142),(1246,3547439),(1250,3416445),(1251,1121496924475826326),(1252,213310893555784),(1260,9298140911124588765262),(1263,136903090692231),(1267,1062978720179241074),(1269,4169401058206027399182),(1270,3416411),(1275,1585399025263312984),(1276,134155586650226),(1280,13208413754460270542886),(1285,10551947467966604615705),(1287,14295441555),(1291,1135030266030686301),(1292,11409866798),(1295,127007553347719),(1299,1139539913039519898),(1301,10671546506),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1309,9298275992726473170974),(1312,100615985488010),(1315,13651153631026661179442),(1318,132505379938511),(1320,13208332681418425950255),(1322,14020088509751603503133),(1323,129207784136843),(1328,115462613950599),(1334,9298240006267967348906),(1337,945869731268804746),(1355,1035943376841785478),(1359,12322906976431257542726),(1365,13577366650333239574576),(1372,1058469622188712090),(1373,111230030490288337657126959),(1375,120410617782426),(1382,131953543487632),(1383,287),(1384,1040451924539949206),(1395,118761148833927),(1401,1099007517198532722),(1404,13490135175),(1409,104576031436796394391986205),(1416,1013413832088191132),(1417,114363102093451),(1422,1139539913509298381),(1424,1121516714007257202),(1428,28110587807869520008265734),(1438,1040451921117364338),(1440,1058473471284396146),(1442,14497235079),(1443,113813010128967),(1448,1585329197751697487),(1449,14093590599),(1450,10671497244),(1468,1058466873409683661),(1469,8670983144970466771151),(1473,101717107900569),(1476,98416425255046),(1490,416),(1493,9298240006267967471818),(1498,10067058771),(1499,12765709898993713274909),(1507,8855419053355559501905),(1509,114852565094406983399596124),(1510,981903480251269235),(1518,118760544854169),(1526,134154512908402),(1529,117108257243250),(1535,127008760848519),(1539,12322780866295170981919),(1543,10268893322),(1544,131951059410991),(1548,118757927313522),(1552,127008089825415),(1554,8486322008206566809616),(1557,1085496717980852429),(1559,127008090022023),(1571,986403230916870298),(1576,127558852821199),(1578,9335110971468507898056),(1581,117108257144966),(1583,15503851727),(1584,986399382491603098),(1585,34155733468823776722804767),(1586,129206576603275),(1587,3099404326940413845510),(1588,8486430115495793778730),(1592,121510599155912),(1600,1062978718434410635),(1609,127007485812883),(1613,136351656902713),(1616,113260301246486),(1623,10671571079),(1626,856730678146176996341057290266),(1634,13892837511),(1639,1824007878944710662),(1641,1085494518957596849),(1650,124807925784691),(1656,10671571091),(1659,7464550728467797728579036809797680),(1667,120406859235442),(1676,1053962173465280683),(1677,120411019862130),(1687,1135039063399309484),(1691,1666447868322136114),(1694,127006882013353),(1700,981898530502271091),(1716,123708950929547),(1724,1085496717980573866),(1730,113260301246479),(1731,164378196393990),(1733,10671571082),(1755,1117024664621359272),(1763,193520556802128),(1768,129207314809039),(1772,9150404784419448447030),(1785,13872496542763753201720),(1792,13356577678601401155626),(1806,100615985512595),(1828,716158660535656537),(1830,101167352037511),(1850,1135036313881682090),(1859,14496981139),(1861,1837537373954220104),(1887,1751930493697449994),(1888,299598718729367594470465421318),(1892,8195009592078595304595239553302568),(1893,1823983689688825871),(1903,11812519982),(1920,113259361722383),(1928,981871590655615111),(1944,108203104088588605979025455),(1955,76171182131336742020923531),(1965,120411020255379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf416587e70011 0xac2b8800d00ea 0x3c358803302be 0x240448b12807b) (w 0x34249825104ae 0x1d40c186608093 0xca02ac03d0056 0x8e43d0803d0092)) (q (w 0x126006805502ce 0x121a02cca3b0401 0x2c4049842f0232 0x59c01e80fd0846) (w 0x9c402c80490066 0x34015807500aa 0x5143f280388067 0x15c400680750066))) (q (q (w 0x3c358803d0056 0x3e29487ee801b 0x36057801d0019 0x220200ec5751256) (w 0x12cc3c8802b9c02 0x64c0d587e08067 0x56c00682910073 0xcec330832d0aea)) (q (w 0x21ea01ec133065a 0x220443c888909ce 0xe24314851e8093 0x1a5c5f684710826) (w 0x1acc14881930266 0x156006815b007a 0x220c3ee85650065 0xfe42b2802a8067)))) (q (q (q (w 0x1e4444180330826 0x1aac19681e50966 0x4dc01e8055001a 0xf63ee84128067) (w 0x1560848575001a 0x3402a80eb0071 0xcc084857502b6 0xe2469e86128073)) (q (w 0xe408582f502a2 0xcc006815f0302 0xe6082887a8067 0x2222019c033043d) (w 0x22044418879001e 0x10c46388350801f 0x1fd420980bf074e 0x15600681090aea))) (q (q (w 0x16608483831a31 0x104a02ac00d00aa 0x15d4006806f87fa 0x57c1ec846f0212) (w 0x1a8a02ac10900aa 0x4cc19d805501ea 0x15d4354868f0326 0x56c00680330212)) (q (w 0x21f4383887a80ab 0xe401140719112 0x104a01cc837103e 0x64c07580758f6a) (w 0x3401985750d1e 0x156084805502b6 0x21ec43c815310f9 0x1e644088890fde))))) (q (q (q (q (w 0x61202ac055043d 0x1ac40ef807b854a 0x1540ad810900a2 0x1ea028c033001a) (w 0x77c0da85d30d62 0xcc00680990826 0x154084805102be 0x3d40ef819280f7)) (q (w 0x1aa4099807b0072 0x56c0848033001a 0x77c17a405180a2 0x154028800d0302) (w 0x68c41640518066 0x1d5c09883fb0326 0x3401986b100a2 0x146084801c8067))) (q (q (w 0x15d4006811b0079 0x108a01ec1090066 0x1eac06981a907ca 0x129c257885500a6) (w 0x26c09080a3103e 0x3f400683fd0826 0x1442ba803303ca 0x1d201ec03d0212)) (q (w 0x4242ba80330236 0xf2028c00d007a 0x16400640558d52 0x12140cd405980a2) (w 0x4840518a17094e 0x1ac41fe84130136 0x15d401980fd001a 0x164028803d0212)))) (q (q (q (w 0x324c209403d80aa 0x3401982bd00a3 0x1540a5805080ab 0x36da028c00d0066) (w 0x104c68d82c50c52 0x3401980558236 0x2c40124059807a 0xe241d688370846)) (q (w 0x1eaa03ac1b5058a 0x207c25384af00a6 0x104c16e809b0146 0xcc0d880fd00ea) (w 0x16401e800d00a2 0x12402a800c80b3 0x42401981e51106 0x15602c803d00a2))) (q (q (w 0x1ed4162861d03d9 0xcc08d841300b3 0xb7203ac00d00aa 0x15401981b100b2) (w 0x3f4011800d007a 0x1aa402881090066 0x106a01ec07500aa 0xc941398a1919ca)) (q (w 0xf0c07780a080a3 0x1d8401f82b100a2 0x15601e8033001a 0x944004822d1e8d) (w 0x9ba02cc00d0ec2 0x339419f852512c2 0x29b43598a190356 0xfc158805100aa)))))) (q (q (q (q (q (w 0xf4019800d0ec2 0x1d601f803280ab 0x1d4006803d0ec1 0x1ec469b84ac80eb) (w 0x20dc2118ba50162 0x4bc138821319ca 0x159407e82a900f7 0x1541a18075040e)) (q (w 0x12b2040c033007a 0x1daa044c09b0146 0x11d45e684ad0996 0x8b4399860306da) (w 0x339404482510276 0x15410386b31432 0x1d4019803d0562 0xf407e807b0102))) (q (q (w 0x15403a82070aca 0xf400687610066 0x4643ee800880ab 0x15d4019800d0236) (w 0x15400e407b80aa 0x21f4581887a803b 0x207c332875d10f2 0x22040fd8009024a)) (q (w 0x1aac3ba819301de 0xf0c006857507fa 0x1ec01e8033106e 0x8a040c055003a) (w 0xac40114093856e 0x3f4006802387fa 0x7403d85750066 0x2200ec08100aa)))) (q (q (q (w 0x1d840068c930d3e 0x3401e801d0066 0x2246728a1880ab 0x81c158869f0276) (w 0x74019805500ea 0x3401e8761007a 0x1ee01e825080ab 0x15d4006801d19a6)) (q (w 0x1aa400e408180aa 0x15d404080750046 0xcc07e800d00aa 0x162c4b086b2803b) (w 0x75c09789f901de 0xaac50c80a101da 0xac435581848047 0x7401e87610046))) (q (q (w 0x1aca02ac033001a 0x8b458840759ad2 0x1ec56680750532 0x8c01f80550d66) (w 0xf401987610562 0x8e006801d01e6 0x3b409780ef0125 0x1ec13282610326)) (q (w 0x3f401f8023007a 0x3400e80f30066 0xdfc26784a280ab 0x19743bf836f0ed6) (w 0x17c20086a10e52 0x8c411786ab08a2 0x64c2928273025e 0x1ec5668a190356))))) (q (q (q (q (w 0xfc158802300aa 0xf400e8033001a 0xcc158803f0072 0x74011800d01e6) (w 0x8e006803d0ec2 0x342b78e7504a1 0x17cc649800880ab 0xf400680230ec2)) (q (w 0xd4c03c405f8066 0x20dc5f680a30012 0x1f4c0c980ed03ae 0x1ac43ab807b04d2) (w 0x3401186a900aa 0x17c019803d003a 0x743b0800c803b 0x7600681db007a))) (q (q (w 0x2f1c25781050f29 0x34c0d4863f00a6 0x72011c10903ca 0x155a019c00d01d2) (w 0x224c44f8a9f0efa 0x1d243d08cf71176 0x95c33282390352 0x124441403d8212)) (q (w 0x3ac1488033006a 0x64c0af81e50826 0x7408485750df2 0x32019c15b001a) (w 0xcc084857507fa 0x15d408d806e8067 0xd600680330212 0x164c2ca83710079)))) (q (q (q (w 0x6d43fa879b0b1e 0xf608485750d4e 0x207c50b8c930045 0xd401e84130562) (w 0x3401986af0d4e 0xce10f8023803a 0x324c349835501bd 0x1446498058806b)) (q (w 0x8c006801d0d4e 0xf6019803f0562 0xfc01e85750069 0x55a01ac033001a) (w 0x212441d881b0a0e 0x33940448768807b 0x3f421180b10426 0x1a9c357805b0486))) (q (q (w 0x18fc18b8bc68093 0x1d7450b8cb50336 0xf407e86af0cca 0x12407e86650eba) (w 0xcc01a803f0562 0x282019c01d0d4e 0x1d8401940358556 0x3b7a011c00d0046)) (q (w 0xe0c0a7403384ca 0x20da01ec00d003a 0x1abc353803300f2 0x264006801d0356) (w 0x8c0798413007a 0x340ad819302be 0x56c0c9814f0712 0xce10f800d003a))))))) (q (q (q (q (q (q (w 0x28c1068675094d 0x740d884130136 0x64c0a783890046 0xcc006801d02b6) (w 0x6140d182dc8067 0x1abc3b080350142 0xcc0068023003a 0x9403f8acc8067)) (q (w 0xe1c76f8a1f0032 0xac4414025836a 0x79407984b30f22 0x159400686a707f6) (w 0x8c00e80330406 0x1a0c25788ce806b 0xe5c11d8a190b0e 0x1a9c19a8413007e))) (q (q (w 0x196c101800d0d5e 0xa1c05180fd08ae 0x1abc08f81a4807b 0xd401e80250d4e) (w 0x3400e8033050e 0x11b409d40258046 0x28c01e8003004a 0x740198287006a)) (q (w 0x76c00e86ad0046 0x3cc2001c0af001a 0x219445c88c10dda 0xb3c09f83d6801b) (w 0x31a200ec3b7130e 0x794011c0031252 0x1174505839c804b 0x20dc42a887b103e)))) (q (q (q (w 0xc33286c9026a 0x23dc64d801c8067 0x3a1c54b8855163a 0x27413885730006) (w 0x4cc14f80a5000a 0x31a200ec0250066 0x7940c48211008e 0x7bc55f8336804b)) (q (w 0xa7c052809d0502 0x1da012c0250266 0x1e3c01286ab009e 0x794001801d174a) (w 0x30944718836803b 0x12cc29b89a3087a 0x79400e80031822 0x43c3df8a34803b))) (q (q (w 0x13ac6f9839105de 0x440338a0104b2 0xd7c0ce89450c8a 0x221c42a888910f6) (w 0x268c11c87c110fe 0x100c44184b30f02 0x46011883718d2 0xc08081930382)) (q (w 0x196443f402583ca 0x1e044408883001a 0x79400180250966 0x7240b1400d803a) (w 0x16043de860c803b 0x221c42a8597033a 0x1e0411c87a110fe 0x17442ec88830966))))) (q (q (q (q (w 0x74112402598d2 0x17442ec8020803b 0x21fc42a801d047a 0x199436488370b76) (w 0x15cc01282390f42 0x2202006c00d0006 0x21fc44388550db2 0x220c25987810043)) (q (w 0x1a9c006c003001a 0xbac1768292804b 0x9640c58275059e 0xedc4c3853704b6) (w 0x85409c4033833a 0x3b2c37e803303ca 0x21ec5d583af0c42 0x3614033831b11da))) (q (q (w 0x21fc4d9801d0fde 0x199436485bb0ae6 0xd641b88550067 0x1c0413a875108f5) (w 0x2ec0878a370d82 0x166c0f8811301ae 0x67432c84e10b32 0x2224440860b1266)) (q (w 0xf6259878110fe 0x2e943d8878f10aa 0x944418035106e 0xc62006c00d0006) (w 0x2ec51b82750c92 0x138413c811301ae 0x2204305819d0b3e 0x20dc43f888710aa)))) (q (q (q (w 0xedc18784b30f02 0xd6354800c804b 0x7633286c90039 0x1ac443d831710f9) (w 0x6ec004403f82ba 0x1fbc03e8069141e 0xfc16940499936 0x18461589290092)) (q (w 0x261c0ce85bb003a 0x346c28003076e 0x7401a88890ae6 0x20dc43f80030b76) (w 0xbbc167403f90aa 0x6640c5404984ea 0x7c40f485670d7e 0xd7c00e80d70176))) (q (q (w 0xc3c2598781044a 0xedc4c3819d0092 0x1d34667845e809f 0xe6c2d287870f12) (w 0x122c33785c908ee 0x1f040cb82c9059a 0x14605d86450472 0x28dc17881cb0cdd)) (q (w 0x14402482470492 0x1fbc40589ba8093 0x67402780611b0a 0xc43f804f910e) (w 0xfac5944053906e 0xa0c15385010d1a 0x542704055812a 0x58c3e48055033e)))))) (q (q (q (q (q (w 0x1f4433286c9044a 0x74c1db830f0c5a 0x8e43e084b30f02 0xa9c745850080ab) (w 0x1ac414186c110b6 0x25402a806d00ce 0x376442f862d03a6 0x7e443285fb10c6)) (q (w 0xc3c029885d1066 0x12cc1db87c10f02 0x34001803f0472 0x115c2724035806a) (w 0x343568034807f 0x2c7403e8c9a801b 0x3ac6348009059e 0xa440f2810304e2))) (q (q (w 0x261c006857307f6 0x21fc001819d076e 0x96c44140358d4e 0xa02cc1970a6e) (w 0x341fd81e50022 0x4401988828023 0xd41fd81e500b2 0x215441b8003001a)) (q (w 0xce1c9810e8023 0x9634286a70049 0xedc18787910079 0x20dc01288830966) (w 0x46001801110aa 0x912012c19d0a6d 0x4e201ac4b31346 0x4201dc03b1b0e)))) (q (q (q (w 0x188476040598d5a 0x1a3443d821903ce 0x221c6c286451252 0x12cc4d182390fa2) (w 0x19c03683b7130e 0x942dd8889003a 0x175c2ec83af0006 0xc01281e50ba2)) (q (w 0x1ac41bb887c804b 0x1814443802310f6 0x164012823d1112 0x15cc00682a30022) (w 0xc2dd887f003a 0x215400886a9106e 0x7c40cb8830801b 0xd4123822503d2))) (q (q (w 0x14a011c4b31346 0x215400680110d5a 0x1f462d8068801b 0x463f7880911da) (w 0x108c05b85f714ae 0xc07e86650d92 0x3f42b981631b0a 0xc33286c9001a)) (q (w 0x43a012c855106e 0x14e79884e10b32 0x10c52880330afd 0xce0ce84b30f02) (w 0x9443f86ad009d 0xf401940438006 0x58c033887f0086 0x3407e82e10846))))) (q (q (q (q (w 0x12cc3c886650d92 0xc01283b7061e 0x674029403d906e 0x21fc35480331102) (w 0x108c170816300ce 0x1f1c3e586eb01fa 0xf441b8003076e 0x3642a8025001a)) (q (w 0x15d4012c0e91255 0x1cc43c4033801a 0x1aa40018033007b 0x9d42e0847a8067) (w 0x28dc4ab8591016a 0x220c0bf825b10fa 0x1d2411c87651012 0x2dc1db830f0cca))) (q (q (w 0x1d3c60886eb02c6 0x1f2c05c81f10002 0x21e411280bb0006 0x1f2c4de8249048e) (w 0x2ed433840018006 0x1a9c44386490c5e 0x2c411c87c10046 0x8e11283b7061e)) (q (w 0xebc27c84f310f5 0x255c5a88591016a 0x8c608817f10fa 0x1d9443c88091106) (w 0x2dc33287490472 0x1bac0b180fd0006 0x416682c90f96 0x22042ba8025044a)))) (q (q (q (w 0x20dc00680330d52 0x40c2ea400190aa 0x289c1d4402387a6 0x3b2413a86bc804b) (w 0x1082019c25b04b2 0xb34308863108b2 0xcc01a8247082a 0x1b043bb86fd0ad2)) (q (w 0x21ec0ea8ccf1d7e 0xc3c07e8809004a 0x1bac05880b90176 0xb843f687a1137a) (w 0x8e43e58225076e 0x20dc2dd85770006 0x221c354888310f2 0x20dc01e800d0002))) (q (q (w 0x242019c6a70006 0x3400081e30d4e 0x152400140018066 0x600088548067) (w 0x13cc69781031901 0x21c1e3829d0012 0x3f4268893b0752 0x2c405b82e11012)) (q (w 0x10e001822510f2 0x6942d78063103d 0x1d2443c888310f6 0x10c3e586650dd6) (w 0x3184042887c8087 0xea41b483c71572 0x222443c88831012 0x2c405b816301fa)))))))) (q (q (q (q (q (q (q (w 0x43e582250dd6 0x15a401f404f801a 0x333c2658777094e 0x202443d81a50c8a) (w 0x2ec0b18889110e 0x89437580b1016e 0x16ec2bb804f0f96 0x20dc00680010086)) (q (w 0x92410b803a807f 0x2ec02889bd048e 0xb8465087cb0116 0xc443888910f2) (w 0x1ab430285bb0aee 0x20dc0068001007e 0xee41b8003007a 0xdc4115842704d9))) (q (q (w 0x220c40484d10956 0x89405880b70006 0xfe0018d8510f2 0x19845e58141125d) (w 0x220444188091576 0x1f443d08889110e 0x58c11280b70472 0x21e400186650d92)) (q (w 0xec000803f007a 0x1914024403f8006 0x1f0438d88871102 0x2e43e589bd0472) (w 0x12bc4a740438176 0x15dc02188888093 0xc0b186ad0c0a 0xf433286c9044a)))) (q (q (q (w 0xc000800d007e 0x242000c8370076 0x3400081e301d2 0xec2ba87828077) (w 0x2154001800d0002 0x2d4427c81dc8003 0x109c617835d0012 0xde2006c55f08de)) (q (w 0x207c26980ff071a 0xebc07e8439004a 0x27ac63185cb002a 0x34257849d06c6) (w 0xc213855f08c6 0xd92006c6a70aee 0x6dc06e8c2f0542 0x32012c167085e))) (q (q (w 0x21e443e800300e6 0x21ea006c0011106 0x18fc36487490812 0x109c33285fd0b22) (w 0x34000887d10f2 0x5c0f080248077 0x17f441580fd026a 0xec449889f0cf6)) (q (w 0x3400086a70006 0x109c02e8548801b 0x4c411a8d2e802f 0x77408c81030046) (w 0x6dc1f683648047 0x2408d832e8077 0x1acc01180030076 0x340d28001001a))))) (q (q (q (q (w 0x6bc0808192801b 0xb8c17481370372 0x18b42b282328077 0xc3c01d8271004a) (w 0x19141db80b101fa 0x21e44438ca10bfa 0x1abc35580031112 0x3641b8001001a)) (q (w 0x220c43c801710f9 0xf635580258006 0x23f46f980e3092d 0x221c65086450ffa) (w 0x220c44488791b0a 0xf411c87c110fe 0x3400180250d5e 0xfe12a82e6801b))) (q (q (w 0x92006c00d106d 0x5041e440438d5e 0xf444486611796 0xb843fe82390fa2) (w 0x21e46c28881110e 0x10c012800d0006 0x9602a84e4801b 0x3641b800d1105)) (q (w 0x115c568403d8d5a 0x21ec01d8271148e 0xddc18780b101fa 0x22241db854905c2) (w 0x18142dd887d110e 0x12201dc0030d52 0x21ec07283b509fe 0x16fc12440439112)))) (q (q (q (w 0x540098a55180e 0x2401886c1022e 0x1c1402184d50696 0x8e43e886650e92) (w 0x1524170808b0162 0x220403987cb137a 0x70c32286dd1112 0x15d443e88871112)) (q (w 0xf401d8665130a 0xc000800d0d52 0x1722009c00d0d62 0x21e200ac08d011e) (w 0x12ec05e40138026 0x70c17586d7093e 0x266443e800b007e 0x15cc16383b90d62))) (q (q (w 0x2c44438645002a 0x19944c288790a92 0x220449980248017 0x221c01686450016) (w 0x41638d8510fe 0xf40098003001a 0xb0c004400b906e 0x3a42b98233001b)) (q (w 0x277c35386ad0006 0x21ea009c0010016 0x15641fb827109b6 0x8940b180b101fa) (w 0x8e43e886650d92 0x2e943c783b7061e 0x26ec5a38aaa802b 0x196400a8241047a)))))) (q (q (q (q (q (w 0x5f443f8933075e 0x277c001888301d2 0x2e943c782390f42 0x4c35688811112) (w 0x4e35380010016 0x9600587970001 0x2c01285751255 0xf4418e40258026)) (q (w 0xb40068002805b 0x315418d400d8ae6 0x2b9c6a48463073e 0x362b9800d14c2) (w 0x58401582410029 0x21f41a286ab1112 0x220443f88831266 0x1e3c1db87c7110e))) (q (q (w 0x340018029174a 0x40058013004a 0x6541758e4c802b 0x21fc44183450a9e) (w 0x2b9c25788871102 0xedc3e3800d002a 0x4c000800b004a 0xddc02b887a801b)) (q (w 0x1814443888910fa 0x5635886a90b76 0x165444387931111 0x1aa405f8c51095e) (w 0x8e43e080150aea 0x56005800d0026 0x96161804701b5 0x946a486b10cf1)))) (q (q (q (w 0x4c00a800d0006 0x641b80010016 0x21f2005c30306b1 0xd2006c87903ea) (w 0x30441bd81e51e02 0x565c4816a8027 0x961bd81e500c9 0x21f2006c00d1105)) (q (w 0x2d5443c8889084a 0xa635380011106 0xae000834d0755 0xac61084af0c35) (w 0xb601485570002 0x400180150621 0xc400380128063 0xb601680290006))) (q (q (w 0xa401680050025 0xd346c540138006 0x18fa016c0010053 0x12c04183b10692) (w 0x241bd816f03ca 0xb4353800119e2 0xb60008caf0026 0xdec09b80070029)) (q (w 0x4c000806503ca 0x1e001802d1822 0x1c0028c110049 0x160018013005a) (w 0x14003c1230349 0x44b186a70002 0x1600086a7000e 0x2d4c072400781d2))))) (q (q (q (q (w 0xd3402389bb0032 0x2154004819d02d6 0x4001887d10fe 0x33c43538007000a) (w 0x1e0008caf0002 0x14009c0d90d01 0x400381b30246 0x564b18000800f)) (q (w 0x1c4ef81b3000e 0x21f2002c001000a 0x13e40648985102a 0x12c199816b0cca) (w 0x14000800906f6 0x221c7248590800f 0x21e4441887d001a 0x19944c280010033))) (q (q (w 0x46788005000e 0x82003c001195e 0xa4010c5750b52 0x400183b70f8e) (w 0x32bc4418007000a 0x261400640058002 0x4c0d940078cca 0x48c08e8007001b)) (q (w 0x2002c001000a 0x43ad800507ea 0x4740034013800a 0x352400080130246) (w 0x49c091812b0012 0x1600080050026 0x1c3447440078d5a 0x1c6c05883ef100a)))) (q (q (q (w 0x1c4442d40138f96 0x326c38d85a30026 0x13e405880c90f96 0xccc0b585750942) (w 0x24025834d09ee 0x4e000800306f6 0x96000834d0011 0x73c19d8071110d)) (q (w 0x32464d83d704e2 0x1aa442a816b0162 0x1c00980010012 0x1e0008cf1000a) (w 0x1c009ccaf0001 0xddc4444007802a 0x1aa443e888710f6 0x1c09186050d5a))) (q (q (w 0x162dd8001000a 0x21e443d824b1101 0x14332875d10fa 0x1c091811d01fa) (w 0x6cc00340058002 0x140008cc50002 0xd440ee8008800b 0x1ac40118008800f)) (q (w 0x1c28d802b1eb6 0x1e0028ab90e2a 0x8e00081770009 0x1a8a014c6ab0009) (w 0xcec01480050d5e 0x1c000802506b6 0x5ac02686a2804b 0x24195834f0676))))))) (q (q (q (q (q (q (w 0x9470e80010052 0x40b88001000e 0x1abc0024007800a 0x5dc608800e804b) (w 0x1400380290d62 0x112a015c0030002 0x9464d86b10042 0xedc3e3816b0162)) (q (w 0x1c2ba80030f06 0x5400080050056 0x1400081750026 0x180422c85a0800f) (w 0x10ac15d85ab068e 0x1fbc44182d70c72 0x21e443d8889110e 0x48c07e881f1822))) (q (q (w 0x9401486b1023a 0x1c00280030046 0x48c00640058002 0x60028001000e) (w 0xfe40048bff07cd 0x4354856f07b6 0x2c407e8360800b 0x89c001894102c6)) (q (w 0x89c00180730002 0x3656780078002 0x2dc009c01b0f95 0x29b46bc8192802b) (w 0xf3c19081af0582 0x97414a88b504fa 0x40a2856f0c4a 0x8600688368037)))) (q (q (q (w 0xd5c12481e50291 0xf3c0c7818d032a 0xc00081eb04fa 0x20dc05b80328047) (w 0x84404887910aa 0x341c1298a2a804b 0x5e2014c12308da 0x48c31f802b89f2)) (q (w 0x4353834905f2 0x341c1388562805b 0xb2018c1230f3a 0x132444340338d5a) (w 0xaa01ac80910fa 0x407283ef0246 0x12ec01a86a90057 0x20240128033110e))) (q (q (w 0x1e84017403390fa 0xca01ac8890472 0x5dc2a9403b8d5e 0x6b443f819d0b2e) (w 0x220c00080030052 0xcc42a8879004a 0xcc358803b110e 0x48c23689b08077)) (q (w 0x19943a48844807b 0x5dc3f7803d10f6 0xd444080010006 0x9444188810006) (w 0x1ac401d803310f2 0x6542a940358066 0x165c52081d102ee 0x220c01381ad10fe))))) (q (q (q (q (w 0x21e400186b10656 0x1abc4438001028a 0xee3558032804f 0x21e401d802f1111) (w 0x9c11c87a11102 0xc01a80250066 0x5e2012c0330d62 0x21f2013c00109c6)) (q (w 0x2fc25783830776 0x5443f402f804a 0xc41b880910aa 0x40128403044e) (w 0xce0e48316802b 0x2fc1c182b3005d 0x5600a802f804a 0xbcc01ac1231251))) (q (q (w 0xee000800310fa 0x1a9c35686af10aa 0x540128403044e 0xf60008669005e) (w 0x89c42a80310029 0xfe00080250806 0xc35782f310f9 0x100c11388550cd2)) (q (w 0x73422640438002 0x1e8400080e509fe 0x176c43d82390fa2 0x10a024c8891102) (w 0xad401f40438d4e 0x215443f8043033a 0x15c40018403044e 0x94356802f007a)))) (q (q (q (w 0x1444441403d8002 0x100c11388551936 0xf44438001004a 0xfe001802f10fe) (w 0xcac0d980a70011 0x1c6c1678271198a 0x89c42a819d0f96 0x10e00180010806)) (q (w 0xfc09684bb0fad 0x2154443887f0086 0x326c00a80031012 0x100c113802f007a) (w 0x157a00ac001004a 0xf84408402580e6 0x40098002805f 0x7c129810a8027))) (q (q (w 0x42b7846d0f3a 0x21c1298008807b 0x400a8b2108da 0x5460789b6807f) (w 0x10e000846d04a6 0x10c47b852316f1 0x1acc00a800108da 0x361448f403f807e)) (q (w 0x63c2db862304ae 0x2de45f688d30cce 0x23dc07e81e50252 0x341c5f9875502aa) (w 0x240668b4515f2 0x54000846d0186 0xc14586ad0d52 0x10e41b803f007a)))))) (q (q (q (q (q (w 0x1cf42ea812917d9 0x293430a8c4708d2 0x10c1e684170882 0x4201fc001007e) (w 0x113420e843718ca 0xbe4441888910f6 0xfc00a80e110fa 0x5c00140118d4e)) (q (w 0x220c3c1883710f2 0x42b7800310fa 0x21fc0ce80b28087 0x442a887d110e) (w 0x4402180030b76 0xcc00940118d0a 0x21f443f887b1112 0x20dc019c00310aa))) (q (q (w 0x16ec02188830022 0xe3c43f4011807e 0x4113887d110e 0x1b8c3b286e70d8e) (w 0x10340204043800e 0x446288a91706 0x10c41b4041802a 0x101c35380050082)) (q (w 0x400885bb0d0a 0x6340a48356800b 0xdac3318321031e 0xc0c00580c10196) (w 0x51400a8003138e 0x14359801b0002 0x361400e40058022 0x4635480048017)))) (q (q (q (w 0x2e42a800b10fd 0x1a2a00ec6ad0009 0x301c446889713b2 0x1c5c3898747138a) (w 0x16b45a0819505aa 0x190c0c982710bb2 0x81425e89e7075e 0x1284081831d15e6)) (q (w 0x2c42d1800906e2 0xc04b801f078a 0xfc000856f0772 0x215400e8011000a) (w 0x4001856f0f06 0xfc2dd8032803b 0x4641b801d0022 0xc7c0a48f110cf1))) (q (q (w 0xbfc17d81930202 0x1cc37389a30046 0xfc00a8003000e 0x1aa400d86ad044e) (w 0x20dc00880050002 0x2c1de8012800b 0x16ec001885510fe 0x2e3578004800f)) (q (w 0x220c2cb817f0aa5 0x215443f819d002a 0x1443c86b10006 0x2e01e800b110e) (w 0x374421f846916f5 0x2e00280010016 0x400581ad000d 0x11c42214005800a))))) (q (q (q (q (w 0x20da003c001002a 0x21e2002c021000a 0x41a48d850702 0x1ab400a81590006) (w 0x11fc28e400b90fa 0x155411f8395085a 0x22241d9858d0822 0x19a400088830d4e)) (q (w 0x1ab440f80051102 0x47c0e380128023 0x21f4005887f0022 0x94001400b8002) (w 0x2e00588548023 0x361443c835d1b8d 0x5426881590692 0x21ec44484ff0006))) (q (q (w 0x1ab4353800b10fa 0x220c024887e8037 0x6c33486a710fa 0x20dc35680050016) (w 0x7dc00b88788017 0x21f444180010006 0xfbc17b89f68037 0x5c43c80bf095e)) (q (w 0x1d94441887d002a 0x5e00d80030472 0x361443c802f1941 0x5a00dc2390eca) (w 0x16f40e340178d52 0x1b240008ca11b0a 0x23da00ec0030cca 0x400e80bf0446)))) (q (q (q (w 0x6c43d401d802a 0xc00fc87d110e 0x21f2010c01d0016 0x2fc257802381ca) (w 0x215400b801d0042 0x11b4008864e802f 0x303c53940118002 0x21f40088879008e)) (q (w 0xf14000846d002a 0x5c00285710002 0x142b8800100d6 0x319a008c00b002e) (w 0x12042778a010962 0x1aa434c888307ba 0x100c3e380b10176 0x67400d83b70026))) (q (q (w 0x21f4443887f10f6 0x5c00180150002 0x215434280110016 0x44475f89c88037) (w 0x2c434c831707ba 0x7c00984b1096e 0x222443f887b0046 0x54000887d110e)) (q (w 0x6c00580170006 0x3441b88550022 0x46355800b906e 0x9a00bc6af0015) (w 0x132c49d8007006e 0xe2003c00b002a 0x5426580bf02f6 0x1c00880050016))))))))) (q (q (q (q (q (w 0x44000806a800f 0x1c00b80050ae2 0x115c5db8822800b 0x4c05884cb094e) (w 0x215443f888910f6 0x2e944f68005002a 0x20dc0058011000e 0x25a002c837001a)) (q (w 0x1400a80010192 0x40648b3c800f 0x135c3f7400b802a 0x207c43e88831112) (w 0x54353817302da 0x314189400d800a 0x1140834011808e 0x2204441888910f6))) (q (q (w 0x1400a800310fa 0x5e00580048027 0x32400c8bf30155 0x1d9400280150002) (w 0x3600b800d0472 0x5e00281730029 0x317c22b84c110f1 0xac50b887b0daa)) (q (w 0x54064816d0016 0x2204144887d0d52 0x1e0068005000e 0x400181230021) (w 0x10dc2ce400b802a 0x21fc44388830fde 0x1a9c00b8c1110fa 0xb2006c0070006)))) (q (q (q (w 0x1442a887d0076 0x1acc003800d0cd2 0x340094011801a 0x2c00740138022) (w 0x4400b8c110026 0x360028003001a 0x285c007c36710f9 0x400a816d0052)) (q (w 0x3400b86a9000a 0x67401888168023 0x215443e887f001e 0x15c41db8987002e) (w 0xc00080050022 0x1aa4006400f800e 0x540b6800e8023 0x1f1c156400f800a))) (q (q (w 0x1234226866b08fe 0x21ec0ce8221076e 0x1fbc01a88871112 0xc42a887d10fe) (w 0x4400780170c0a 0x1400086ad0b76 0x22001c007001a 0x10740648cc501ce)) (q (w 0x21ec257844d1832 0x5443e88890046 0x3c001800b0022 0x540ba8001000a) (w 0x3dc5ee4003800a 0x49c0958009077e 0x514063836105c6 0x5400080050006))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h80 h95 h96 h107 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3918,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1057,Z1955,(R Z2804 u114 114)⟩,⟨⟨(R u80 Z399 80),(R (R Z4074 u32 32) u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1254,(R u34 Z2134 34),Z3117⟩,⟨Z620,Z1429,Z2333,Z3531⟩,⟨(R (R u80 Z824 80) u96 96),(R u107 Z1781 107),(R (R Z2619 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2014,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1286 u81 81),(R u107 Z2211 107),(R Z3228 u125 125)⟩,⟨Z650,(R Z1471 u61 61),Z2362,Z3591⟩,⟨Z937,(R u98 Z1828 98),Z2664,Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,Z2043,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,(R u82 Z1332 82),(R u107 Z2250 107),Z3327⟩,⟨Z681,Z1508,(R u63 Z2390 63),Z3680⟩,⟨Z970,Z1880,Z2719,Z3858⟩⟩,⟨⟨⟨Z308,Z4046,Z308,Z308⟩,Z1211,(R (R Z2088 u33 33) u43 43),Z3001⟩,⟨Z565,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3456⟩,⟨(R Z747 u16 16),(R u63 Z1572 63),(R u128 (R u80 Z2480 80) 128),Z3745⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2761,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3925 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1064,(R Z1979 u55 55),Z2872⟩,⟨⟨(R u1 Z411 1),(R (R Z4078 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,(R u98 Z2148 98),Z3195⟩,⟨Z628,(R Z1441 u96 96),Z2341,Z3542⟩,⟨(R (R u80 Z829 80) u96 96),(R u107 Z1792 107),Z2630,Z3799⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,(R u82 Z1108 82),Z2020,Z2932⟩,⟨⟨(R Z483 u2 2),Z4137,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1297 18),(R (R u107 Z2220 107) u123 123),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z654,Z1479,Z2368,Z3613⟩,⟨Z949,(R u98 Z1839 98),Z2678,Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1155 u55 55),Z2047,Z2969⟩,⟨⟨(R u107 Z545 107),Z4165,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1349,(R u107 Z2255 107),Z3337⟩,⟨(R u80 Z700 80),Z1520,(R u63 Z2402 63),Z3686⟩,⟨(R u18 Z981 18),Z1887,(R (R Z2726 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨Z315,Z4053,Z315,Z315⟩,Z1218,Z2096,Z3071⟩,⟨(R u80 Z592 80),(R (R Z1393 u95 95) u123 123),Z2311,Z3465⟩,⟨(R u80 Z751 80),(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3760⟩,⟨Z1027,(R u34 Z1918 34),(R Z2776 u50 50),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3934,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1072 u81 81),Z1985,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z633,(R Z1446 u96 96),Z2345,Z3572⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,(R u82 Z1115 82),Z2027,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u82 Z1316 82),Z2235,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z659,(R (R Z1495 u95 95) u125 125),Z2375,Z3635⟩,⟨Z960,Z1854,Z2682,Z3835⟩⟩,⟨⟨⟨Z282,Z4033,Z282,Z282⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2061,(R Z2989 u50 50)⟩,⟨Z550,(R Z1364 u59 59),(R u107 Z2259 107),Z3385⟩,⟨(R u80 Z709 80),Z1535,(R (R Z2458 u16 16) u64 64),Z3706⟩,⟨(R u82 Z998 82),Z1894,(R (R Z2748 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z319,Z4060,Z319,Z319⟩,Z1235,(R u107 Z2106 107),(R (R Z3094 u59 59) u64 64)⟩,⟨Z607,Z1403,(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨(R u80 Z807 80),Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3764⟩,⟨Z1039,(R u98 Z1937 98),Z2782,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2901⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,(R u98 Z2163 98),(R u128 Z3217 128)⟩,⟨Z645,Z1458,Z2357,Z3578⟩,⟨Z926,(R u34 Z1812 34),Z2653,Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3969,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,Z2039,Z2958⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,(R u82 Z1325 82),Z2241,Z3319⟩,⟨Z665,(R (R Z1499 u95 95) u125 125),Z2379,Z3644⟩,⟨(R Z964 u81 81),Z1868,(R Z2699 u114 114),Z3842⟩⟩,⟨⟨⟨Z302,Z4040,Z302,Z302⟩,Z1186,Z2070,Z2994⟩,⟨(R u107 Z556 107),Z1370,Z2285,Z3439⟩,⟨Z722,(R u63 Z1566 63),(R u128 Z2473 128),Z3737⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),Z2753,Z3880⟩⟩,⟨⟨⟨Z357,(R (R Z4067 u32 32) u96 96),Z357,Z357⟩,Z1245,(R u34 Z2122 34),Z3113⟩,⟨Z611,(R Z1415 u32 32),Z2329,Z3506⟩,⟨(R u80 Z814 80),(R (R Z1770 u33 33) u43 43),Z2598,Z3774⟩,⟨(R Z1048 u17 17),(R u98 Z1944 98),Z2789,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3919,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,Z1958,(R Z2805 u114 114)⟩,⟨⟨(R Z402 u71 71),(R (R Z4075 u32 32) u96 96),(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1256 u17 17),(R u34 Z2135 34),(R Z3121 u123 123)⟩,⟨Z621,Z1430,Z2335,Z3536⟩,⟨(R (R u80 Z826 80) u96 96),(R u107 Z1789 107),(R (R Z2620 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1100,Z2016,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R (R (R u107 Z2217 107) u111 111) u123 123),(R u63 Z3246 63)⟩,⟨Z651,(R Z1472 u61 61),Z2363,Z3593⟩,⟨(R Z940 u17 17),(R u98 Z1829 98),Z2665,Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3977,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1151 u55 55),Z2044,Z2965⟩,⟨⟨(R u107 Z542 107),Z4162,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1334 82),(R u107 Z2252 107),Z3328⟩,⟨(R Z692 u16 16),Z1509,(R u63 Z2392 63),Z3682⟩,⟨(R u18 Z971 18),Z1881,(R (R Z2721 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z309,Z4048,Z309,Z309⟩,Z1212,(R u107 Z2091 107),(R Z3015 u114 114)⟩,⟨Z575,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3460⟩,⟨(R Z748 u16 16),(R u63 Z1573 63),(R u128 (R u80 Z2481 80) 128),Z3756⟩,⟨Z1021,(R u34 Z1911 34),Z2762,Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z1065,(R Z1982 u55 55),Z2878⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1264,(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z630,(R Z1442 u96 96),Z2342,Z3543⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),Z2636,Z3800⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3957,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z2021,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1299 18),(R (R (R u107 Z2221 107) u111 111) u123 123),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z656,Z1481,Z2370,Z3620⟩,⟨Z950,(R u98 Z1840 98),Z2679,Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4017,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,Z2053,Z2971⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,Z1352,(R u107 Z2256 107),Z3339⟩,⟨(R u80 Z701 80),Z1532,Z2435,Z3688⟩,⟨(R u18 Z983 18),Z1888,Z2736,Z3864⟩⟩,⟨⟨⟨Z316,Z4055,Z316,Z316⟩,(R Z1232 u96 96),Z2100,Z3085⟩,⟨(R u80 Z597 80),Z1394,Z2320,Z3467⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3761⟩,⟨Z1032,(R u34 Z1922 34),(R Z2778 u50 50),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1074 u81 81),(R (R Z2005 u111 111) u119 119),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,(R u98 Z2158 98),(R u128 Z3214 128)⟩,⟨Z634,Z1447,Z2348,Z3574⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3964,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),Z2028,Z2946⟩,⟨⟨Z513,Z4154,Z513,Z513⟩,(R u82 Z1319 82),Z2236,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z660,(R (R Z1496 u95 95) u125 125),Z2376,Z3639⟩,⟨Z961,Z1860,Z2692,Z3837⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4034,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2062,(R Z2990 u50 50)⟩,⟨(R u107 Z551 107),(R Z1366 u59 59),Z2275,Z3412⟩,⟨(R u80 Z712 80),Z1536,(R (R Z2459 u16 16) u64 64),Z3726⟩,⟨(R u82 Z999 82),Z1898,(R Z2749 u119 119),Z3874⟩⟩,⟨⟨⟨Z320,Z4061,Z320,Z320⟩,Z1236,Z2109,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u80 Z608 80),Z1404,(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R u80 Z808 80),Z1752,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨Z1043,(R u98 Z1938 98),Z2783,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1082 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 Z2902 128)⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,(R u107 Z2198 107),(R u128 Z3218 128)⟩,⟨Z646,Z1464,Z2358,Z3579⟩,⟨Z934,(R u34 Z1813 34),Z2654,Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3971,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2040,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,(R u82 Z1328 82),Z2242,Z3321⟩,⟨Z666,Z1500,Z2380,Z3651⟩,⟨(R Z966 u81 81),Z1872,Z2700,Z3847⟩⟩,⟨⟨⟨Z305,Z4041,Z305,Z305⟩,Z1189,Z2074,Z2995⟩,⟨(R u107 Z557 107),Z1375,Z2294,Z3445⟩,⟨Z724,(R u63 Z1568 63),(R u80 Z2474 80),Z3738⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),Z2755,Z3881⟩⟩,⟨⟨⟨Z363,(R (R Z4069 u32 32) u96 96),Z363,Z363⟩,Z1247,(R u34 Z2125 34),(R u128 Z3114 128)⟩,⟨Z615,Z1423,Z2330,Z3517⟩,⟨(R u80 Z816 80),(R u107 Z1777 107),Z2604,Z3784⟩,⟨Z1051,(R u98 Z1948 98),Z2794,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,Z1962,Z2859⟩,⟨⟨Z406,(R (R Z4076 u32 32) u96 96),Z406,Z406⟩,(R Z1259 u17 17),(R u34 Z2137 34),Z3177⟩,⟨Z622,Z1436,Z2338,Z3539⟩,⟨(R (R u80 Z827 80) u96 96),(R u107 Z1790 107),Z2623,Z3792⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3952,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1103 82),Z2017,Z2912⟩,⟨⟨(R u65 Z452 65),Z4135,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R (R u107 Z2218 107) u111 111),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z652,(R Z1473 u61 61),Z2364,Z3595⟩,⟨(R Z941 u17 17),(R u98 Z1836 98),(R Z2670 u50 50),Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1153 u55 55),Z2045,Z2966⟩,⟨⟨Z543,Z4163,Z543,Z543⟩,Z1337,(R u107 Z2253 107),Z3333⟩,⟨(R Z694 u16 16),Z1510,(R u63 Z2396 63),Z3683⟩,⟨(R u18 Z972 18),Z1882,(R (R Z2722 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z310,Z4049,Z310,Z310⟩,Z1214,(R u107 Z2093 107),(R Z3016 u114 114)⟩,⟨(R Z588 u16 16),(R Z1391 u123 123),Z2307,Z3462⟩,⟨(R Z749 u16 16),(R u34 Z1719 34),Z2488,Z3758⟩,⟨Z1023,(R u34 Z1916 34),Z2767,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3930,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R Z1983 u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4105,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z631,(R Z1443 u96 96),Z2343,Z3559⟩,⟨(R u82 Z906 82),Z1799,(R (R Z2641 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3958,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),Z2025,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),(R (R (R u107 Z2222 107) u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z657,Z1490,Z2371,Z3632⟩,⟨Z951,(R u98 Z1841 98),Z2680,Z3832⟩⟩,⟨⟨⟨(R Z244 u71 71),(R (R Z4019 u32 32) u96 96),(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R Z1176 u71 71) u95 95),Z2056,Z2977⟩,⟨(R u107 Z547 107),Z1355,(R u107 Z2257 107),Z3341⟩,⟨Z704,Z1533,Z2446,Z3697⟩,⟨(R u18 Z985 18),Z1892,Z2745,Z3866⟩⟩,⟨⟨⟨Z317,Z4056,Z317,Z317⟩,(R Z1233 u96 96),(R u107 Z2102 107),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u80 Z598 80),Z1397,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨(R u80 Z804 80),(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3762⟩,⟨Z1037,(R u98 Z1932 98),(R Z2779 u50 50),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R (R Z2006 u71 71) u111 111),(R u128 Z2899 128)⟩,⟨⟨(R u1 Z426 1),Z4112,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,(R u98 Z2160 98),(R u128 Z3215 128)⟩,⟨Z639,Z1453,Z2354,Z3575⟩,⟨Z917,(R u34 Z1810 34),Z2647,Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3965,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),Z2029,Z2947⟩,⟨⟨Z517,Z4155,Z517,Z517⟩,(R u82 Z1322 82),Z2239,Z3317⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),Z2377,Z3641⟩,⟨Z962,Z1866,(R Z2696 u114 114),Z3839⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4035 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2063,(R Z2991 u50 50)⟩,⟨(R u107 Z554 107),(R Z1367 u59 59),Z2276,Z3427⟩,⟨(R u80 Z713 80),(R Z1549 u96 96),(R (R Z2460 u16 16) u64 64),Z3733⟩,⟨(R u82 Z1000 82),(R Z1899 u97 97),(R (R Z2750 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z323,Z4063,Z323,Z323⟩,Z1239,(R Z2115 u97 97),(R u128 Z3109 128)⟩,⟨(R u80 Z609 80),Z1410,(R Z2327 u125 125),Z3496⟩,⟨(R u80 Z810 80),Z1765,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3771⟩,⟨(R Z1044 u17 17),(R u98 Z1942 98),Z2787,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),Z2011,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1282 u81 81),(R u107 Z2200 107),(R u128 Z3219 128)⟩,⟨Z647,(R Z1469 u61 61),Z2359,Z3582⟩,⟨Z935,(R u98 Z1826 98),Z2655,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3972,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,Z2041,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z536 u43 43),Z4159,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1329 82),Z2243,Z3323⟩,⟨Z669,Z1506,Z2381,Z3661⟩,⟨(R Z967 u81 81),(R Z1875 u33 33),Z2706,Z3848⟩⟩,⟨⟨⟨Z306,Z4044,Z306,Z306⟩,Z1192,Z2083,Z2997⟩,⟨(R u107 Z558 107),Z1381,(R Z2297 u61 61),Z3449⟩,⟨Z735,(R u63 Z1569 63),(R u128 (R u80 Z2477 80) 128),Z3739⟩,⟨(R u82 Z1010 82),Z1905,Z2756,Z3882⟩⟩,⟨⟨⟨(R u80 Z396 80),(R (R Z4070 u32 32) u96 96),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1248,(R u34 Z2128 34),(R u128 Z3115 128)⟩,⟨Z618,Z1424,Z2331,Z3524⟩,⟨(R u80 Z818 80),Z1779,(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z1052,(R u98 Z1949 98),Z2795,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,Z1971,Z2871⟩,⟨⟨(R u1 Z408 1),(R (R Z4077 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1260 u17 17),(R u98 Z2145 98),Z3194⟩,⟨Z626,Z1440,Z2339,Z3540⟩,⟨(R (R u80 Z828 80) u96 96),Z1791,Z2624,Z3793⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,(R u82 Z1107 82),Z2019,Z2922⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,(R u18 Z1293 18),(R (R (R u107 Z2219 107) u111 111) u123 123),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z653,Z1478,Z2365,Z3596⟩,⟨Z948,(R u98 Z1837 98),(R Z2673 u50 50),Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3979,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1154 u55 55),Z2046,Z2968⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,Z1341,(R u107 Z2254 107),Z3335⟩,⟨(R Z695 u16 16),Z1519,(R u63 Z2398 63),Z3684⟩,⟨(R u18 Z974 18),Z1886,(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z314,(R (R Z4050 u32 32) u96 96),Z314,Z314⟩,Z1215,(R u107 Z2094 107),(R Z3017 u114 114)⟩,⟨(R Z590 u16 16),(R (R Z1392 u95 95) u123 123),Z2309,Z3464⟩,⟨Z750,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3759⟩,⟨Z1025,(R u34 Z1917 34),Z2768,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3931,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1070 u81 81),(R Z1984 u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z632,(R Z1445 u96 96),Z2344,Z3560⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R (R Z2642 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3959,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1114 82),Z2026,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z511 u66 66),Z4140,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1306 18),Z2223,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z658,(R Z1494 u95 95),Z2374,Z3633⟩,⟨Z952,Z1852,Z2681,Z3833⟩⟩,⟨⟨⟨Z275,Z4025,Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),Z2059,Z2978⟩,⟨(R u107 Z548 107),(R Z1363 u59 59),(R u107 Z2258 107),Z3382⟩,⟨Z707,Z1534,(R Z2456 u64 64),Z3703⟩,⟨(R u82 Z997 82),Z1893,(R (R Z2747 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z318,Z4059,Z318,Z318⟩,(R Z1234 u96 96),(R u107 Z2103 107),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u80 Z604 80),Z1398,(R Z2324 u111 111),Z3489⟩,⟨(R u80 Z805 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3763⟩,⟨Z1038,(R u98 Z1936 98),Z2781,(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 Z2900 128)⟩,⟨⟨(R u65 Z440 65),Z4113,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R u98 Z2161 98),(R u128 Z3216 128)⟩,⟨Z643,Z1455,Z2356,Z3577⟩,⟨Z922,(R u34 Z1811 34),Z2652,Z3810⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3966 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),Z2031,Z2948⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,(R u82 Z1323 82),Z2240,Z3318⟩,⟨Z664,(R Z1498 u125 125),Z2378,Z3642⟩,⟨Z963,Z1867,(R Z2697 u114 114),Z3840⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4038,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1182,Z2064,Z2992⟩,⟨Z555,Z1369,Z2283,Z3430⟩,⟨Z716,(R Z1552 u96 96),(R (R Z2461 u16 16) u64 64),Z3735⟩,⟨(R u82 Z1007 82),(R Z1900 u97 97),(R (R Z2752 u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨Z353,Z4064,Z353,Z353⟩,Z1242,(R u34 Z2119 34),(R u128 Z3110 128)⟩,⟨(R u80 Z610 80),Z1414,(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R u80 Z812 80),(R (R Z1768 u33 33) u43 43),Z2594,Z3773⟩,⟨(R Z1046 u17 17),(R u98 Z1943 98),Z2788,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z3946 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2013,Z2904⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1285 u81 81),(R u107 Z2205 107),Z3222⟩,⟨Z648,(R Z1470 u61 61),Z2361,Z3589⟩,⟨Z936,(R u98 Z1827 98),Z2656,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3975,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1135,Z2042,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z539,Z4160,Z539,Z539⟩,(R u82 Z1331 82),(R Z2247 u43 43),Z3325⟩,⟨Z671,Z1507,(R u63 Z2385 63),Z3670⟩,⟨(R Z969 u81 81),(R Z1877 u33 33),Z2710,Z3854⟩⟩,⟨⟨⟨Z307,Z4045,Z307,Z307⟩,Z1201,(R (R Z2086 u33 33) u43 43),Z2998⟩,⟨Z559,(R Z1388 u95 95),(R Z2299 u61 61),Z3451⟩,⟨(R Z746 u16 16),(R u63 Z1571 63),(R u80 Z2479 80),Z3741⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),Z2757,Z3883⟩⟩,⟨⟨⟨Z398,(R (R Z4073 u32 32) u96 96),Z398,Z398⟩,Z1251,(R u34 Z2131 34),(R u128 Z3116 128)⟩,⟨Z619,Z1428,Z2332,Z3525⟩,⟨(R u80 Z821 80),(R u107 Z1780 107),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z1053,(R u98 Z1950 98),(R Z2802 u114 114),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
