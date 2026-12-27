import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2457481 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 123157785346106) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 96768768688294) (lf 1540278906820018198) (lf 3285391)) (node (node (lf 14295441557) (lf 16242221170) (lf 14295441557) (lf 14295441557)) (lf 1515577) (lf 68725718605901) (lf 3547567)) (node (lf 51129237069845) (lf 11806208974138999439392) (lf 127558852821190) (lf 3375481)) (node (lf 434221) (lf 14027415751) (lf 134706483716275) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 15704342592) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 66526426882121) (lf 3293461)) (node (node (lf 12282175639) (lf 16912449648) (lf 12282175639) (lf 12282175639)) (lf 136901614297257) (lf 139103053766813) (lf 3211601)) (node (lf 1302559) (lf 14430052551) (lf 7315742795) (lf 85771570872336)) (node (lf 100067236446375) (lf 14027432081) (lf 139104933028083) (lf 133051511095326))) (node (node (node (lf 11745239183) (lf 14362124374) (lf 11745239183) (lf 11745239183)) (lf 16308986035) (lf 119311441666201) (lf 3227941)) (node (lf 119307817394327) (lf 103366643826858) (lf 15101305049) (lf 3244381)) (node (lf 35736342749209) (lf 15638077641) (lf 68726792478797) (lf 138548129792016)) (node (lf 1400875) (lf 14698586323) (lf 1693419988130267192) (lf 12483674170))) (node (node (node (lf 7674638256168252833928) (lf 138553095848026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154581) (lf 1558296054712582170) (lf 3424567)) (node (lf 50029859659787) (lf 103916399665309) (lf 893029) (lf 3244397)) (node (lf 88521357631633) (lf 5167996941) (lf 7584194609) (lf 136349643374616)) (node (lf 4094009357) (lf 14564368595) (lf 1711436585126035516) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 118761685926086) (lf 3350935)) (node (node (lf 1237015) (lf 16913309820) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 68725987057741) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 811075) (lf 127558852591782) (lf 3506553)) (node (lf 1876137) (lf 13960298638) (lf 134156727763122) (lf 100066161770526))) (node (node (node (lf 1155085) (lf 16912449600) (lf 1155085) (lf 1155085)) (lf 63225878470707) (lf 53332287332377) (lf 3522841)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 123709890863261) (lf 3359063)) (node (lf 1288046537603203086) (lf 126458200129735) (lf 7181262891) (lf 102264245534736)) (node (lf 3825606697) (lf 123709085556881) (lf 139104664576181) (lf 12214255651))) (node (node (node (lf 44533509398537) (lf 14362214486) (lf 44533509398537) (lf 44533509398537)) (lf 4094107701) (lf 123709622395033) (lf 3162407)) (node (lf 119309428007049) (lf 1548349) (lf 15101272225) (lf 3408225)) (node (lf 53330676293663) (lf 15638012041) (lf 110016382146554406048989228) (lf 100065759117336)) (node (lf 129205167038635) (lf 16309215443) (lf 16712114393) (lf 14631157850))) (node (node (node (lf 1728661) (lf 128657893703776) (lf 1728661) (lf 1728661)) (lf 1396146674501828646) (lf 120960977617098) (lf 3391803)) (node (lf 102815008792731) (lf 139100906021021) (lf 1941733) (lf 3244399)) (node (lf 123705863954577) (lf 7315496973) (lf 62129722695729) (lf 100066027552796)) (node (lf 11611234445) (lf 14832836821) (lf 16980484285) (lf 12214640694)))) (node (node (node (node (lf 110511187435657) (lf 138550948364346) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 118211594469526) (lf 3547567)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 123709890978005) (lf 3211591)) (node (lf 121506572181645) (lf 1745097) (lf 66527500755017) (lf 3375485)) (node (lf 125356406571176) (lf 62128917192781) (lf 66528306159701) (lf 117658348077086))) (node (node (node (lf 112161729937549) (lf 15435874371) (lf 112161729937549) (lf 112161729937549)) (lf 12282405043) (lf 103971162662587912732344344) (lf 3522845)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 3539287)) (node (lf 87971601760398) (lf 5973352521) (lf 129207851638955) (lf 119856431841296)) (node (lf 11342766217) (lf 50033618231379) (lf 9298276040563618513076) (lf 14630469667))) (node (node (node (lf 114908697043081) (lf 123159932829786) (lf 114908697043081) (lf 114908697043081)) (lf 12416622771) (lf 8265118743802991411352) (lf 3309867)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 35736342732817) (lf 14698520779) (lf 130307900154029) (lf 117657945423896)) (node (lf 128655344107691) (lf 5973385299) (lf 16711884985) (lf 15436464230))) (node (node (node (lf 1466523) (lf 138553498501216) (lf 1466523) (lf 1466523)) (lf 101717107957927) (lf 990912328639266970) (lf 3326269)) (node (lf 120409073885339) (lf 1135011022429913244) (lf 7047274535) (lf 3391859)) (node (lf 123705863905425) (lf 13758980237) (lf 64329148555315) (lf 117658213859356)) (node (lf 15906250925) (lf 14832803989) (lf 2072825) (lf 12214730806)))) (node (node (node (node (lf 2885787659) (lf 15033172032) (lf 2885787659) (lf 2885787659)) (lf 97318524526737) (lf 48934106603545) (lf 3457297)) (node (node (lf 47832446984199) (lf 136355146301546) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023577) (lf 139103053766869) (lf 3195211)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 136904835915977) (lf 3506557)) (node (lf 100617059377319) (lf 62128917192721) (lf 68727597867061) (lf 15369224222))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 16308936883) (lf 119311441764505) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 103916399648939) (lf 1585320401323098192) (lf 3391835)) (node (lf 18144022470673) (lf 14564270279) (lf 129758144315562) (lf 128652524994576)) (node (lf 15637815465) (lf 12470512451469814947906) (lf 2039929) (lf 16241279011))) (node (node (node (lf 7674566190327676371080) (lf 128657491050586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622741) (lf 51133398278171) (lf 3277107)) (node (lf 32437673631771) (lf 68723839311925) (lf 133056343867619) (lf 3260771)) (node (lf 53328528744465) (lf 128657491853515) (lf 876647) (lf 126454038577176)) (node (lf 3020251149) (lf 7852466261) (lf 68727329366109) (lf 16644423800))) (node (node (node (lf 1243039680132481045) (lf 15705350250) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 101167352135846) (lf 53332555817037) (lf 3440961)) (node (lf 14698373275) (lf 1441187618913452080) (lf 128108608643271) (lf 3277173)) (node (lf 352291) (lf 15906611405) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 97318524510375) (lf 48934106587159) (lf 3162371) (lf 12482773050))))) (node (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 119311441748167) (lf 3293443)) (node (node (lf 12147990677) (lf 16643981413) (lf 12147990677) (lf 12147990677)) (lf 35737953558581) (lf 51133398229021) (lf 3178821)) (node (lf 51131384569883) (lf 581699) (lf 127558852821158) (lf 3408249)) (node (lf 10773348927599370633250) (lf 14027415695) (lf 134706483585203) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 917568) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 48934106505241) (lf 3277079)) (node (node (lf 14429659287) (lf 136355683172466) (lf 14429659287) (lf 14429659287)) (lf 136901614297241) (lf 139103322218709) (lf 3244369)) (node (lf 1288047087694594070) (lf 15503794375) (lf 7315742763) (lf 86871082516496)) (node (lf 126455515512999) (lf 15101206729) (lf 136905641320661) (lf 136350046027806))) (node (node (node (lf 11745353871) (lf 15369683030) (lf 11745353871) (lf 11745353871)) (lf 1482805) (lf 136903762043033) (lf 3260709)) (node (lf 101715094462601) (lf 103366643826842) (lf 15101305041) (lf 3277149)) (node (lf 53328528793625) (lf 14027399305) (lf 68726792478765) (lf 85772107743256)) (node (lf 10994736873683535806474) (lf 16309199059) (lf 1693419988130136120) (lf 1425472))) (node (node (node (lf 1237141) (lf 15033213024) (lf 1237141) (lf 1237141)) (lf 9002857885867424759956) (lf 1558295504352788506) (lf 3506487)) (node (lf 50031738740763) (lf 139100906021045) (lf 958565) (lf 3309933)) (node (lf 123705863954589) (lf 7315529805) (lf 7584161873) (lf 138548666662936)) (node (lf 7315365933) (lf 14832804051) (lf 16980549869) (lf 117659958689846)))) (node (node (node (node (lf 4765048839) (lf 12483166266) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 972895731106496662) (lf 3449251)) (node (node (lf 17044108140551) (lf 128658296356966) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023607) (lf 68725987057693) (lf 3293509)) (node (lf 103914386186389) (lf 630857) (lf 127008761233574) (lf 3539321)) (node (lf 1482925) (lf 13960265870) (lf 133605831098546) (lf 102265185058846))) (node (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (lf 11289668611578937106466) (lf 66526963769417) (lf 3375389)) (node (lf 12282224791) (lf 1116994424494424216) (lf 139103322218653) (lf 3408215)) (node (lf 720663361889681550) (lf 1646665) (lf 130307900334283) (lf 9664200720)) (node (lf 7046897705) (lf 123709085524113) (lf 134706483601589) (lf 12482723875))) (node (node (node (lf 82209907429036952849072140) (lf 133055269191766) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825639445) (lf 136904298930329) (lf 3309863)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 15101206689) (lf 3440993)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 102264782405656)) (node (lf 129205167055019) (lf 16309248211) (lf 16712114361) (lf 15033811040))) (node (node (node (lf 1269911) (lf 15033303136) (lf 1269911) (lf 1269911)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3440955)) (node (lf 120407194837147) (lf 139100905971869) (lf 2007269) (lf 3285391)) (node (lf 88521223381137) (lf 14027432139) (lf 62129722499121) (lf 102265050841116)) (node (lf 15906218155) (lf 16443449557) (lf 16980353213) (lf 15369420854)))) (node (node (node (node (lf 109962438246537) (lf 548928) (lf 109962438246537) (lf 109962438246537)) (lf 62126769446953) (lf 1777753) (lf 3383707)) (node (node (lf 30238650327047) (lf 138553901154406) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023605) (lf 123709890977997) (lf 3260743)) (node (lf 121508719730829) (lf 1876169) (lf 66527500754985) (lf 3391869)) (node (lf 1368103) (lf 53331750395921) (lf 66528306159669) (lf 119857371365406))) (node (node (node (lf 112161730035853) (lf 15704342595) (lf 112161730035853) (lf 112161730035853)) (lf 133602945179827) (lf 103972048106303450790821912) (lf 3359007)) (node (lf 1253401) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3211609)) (node (lf 87421510402190) (lf 7047094345) (lf 129758144512202) (lf 123154966773776)) (node (lf 15637749927) (lf 63228026200147) (lf 9150688575524852891828) (lf 15435874339))) (node (node (node (lf 114910844559501) (lf 14630559834) (lf 114910844559501) (lf 114910844559501)) (lf 12685058227) (lf 9150593986187843141784) (lf 3326251)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 53328528777233) (lf 15772262603) (lf 1135037413527748780) (lf 119856968712216)) (node (lf 1417261) (lf 6241820755) (lf 136904835801273) (lf 15704899690))) (node (node (node (lf 1728667) (lf 15435874405) (lf 1728667) (lf 1728667)) (lf 101717107957911) (lf 120410617757850) (lf 3350935)) (node (lf 12550660251) (lf 1135011022429847708) (lf 6913024071) (lf 3424627)) (node (lf 1008894837821505680) (lf 14832771277) (lf 64329148424243) (lf 119857237147676)) (node (lf 12684992653) (lf 16443416725) (lf 2072801) (lf 133053121708086)))) (node (node (node (node (lf 5033271307) (lf 827456) (lf 5033271307) (lf 5033271307)) (lf 97318524493969) (lf 53332287348809) (lf 3522833)) (node (node (lf 10256632915856673923078) (lf 138554169589866) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 101717107974297) (lf 121510733455517) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1630279) (lf 136904835915945) (lf 3539325)) (node (lf 127005338443943) (lf 12396716473473078755400) (lf 112434528969722038816768052) (lf 126454441230366))) (node (node (node (lf 1215980696489771014) (lf 16912449603) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 12550856883) (lf 123709622509769) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 103916399648923) (lf 1585320401323098144) (lf 3440987)) (node (lf 35736342749213) (lf 15638012103) (lf 129207784521898) (lf 9664593936)) (node (lf 12416524425) (lf 133605092925651) (lf 66528306077785) (lf 16643981347))) (node (node (node (lf 7674638247921714299016) (lf 14630649946) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443187381) (lf 1558296054712647754) (lf 3326259)) (node (lf 50029859676187) (lf 68723839311917) (lf 133056612303075) (lf 3309923)) (node (lf 53330676293657) (lf 1679437) (lf 201218144944230) (lf 128653061865496)) (node (lf 7315234859) (lf 5973385237) (lf 1711436585663037532) (lf 16912859260))) (node (node (node (lf 1243039680132513813) (lf 917605) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 101167352135830) (lf 68725987057755) (lf 3473729)) (node (lf 981886983952629915) (lf 1441187618913452064) (lf 128108608643239) (lf 3309941)) (node (lf 417827) (lf 14832738445) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 97318524510351) (lf 1540279456911474758) (lf 3187075) (lf 12482797626))))) (node (node (node (node (node (lf 2617368583) (lf 15369453626) (lf 2617368583) (lf 2617368583)) (lf 96768768688270) (lf 119311441649815) (lf 3318163)) (node (node (lf 99516339658901) (lf 16644874360) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 68725718605853) (lf 3195205)) (node (lf 51131384569877) (lf 614467) (lf 1044962122311188646) (lf 3424633)) (node (lf 1417385) (lf 13624729743) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 16241279040) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 66526426882073) (lf 3326231)) (node (node (lf 100615985504407) (lf 138554706460786) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280857) (lf 123709890928797) (lf 3162451)) (node (lf 1288047087694594062) (lf 127008023060679) (lf 59930564976683) (lf 11678122000)) (node (lf 126456052383911) (lf 14027399313) (lf 136905641320629) (lf 138549069316126))) (node (node (node (lf 95668115996815) (lf 126458199326806) (lf 95668115996815) (lf 95668115996815)) (lf 3825639475) (lf 123709622493337) (lf 3309861)) (node (lf 119307280507017) (lf 103366643761306) (lf 15101304993) (lf 3318163)) (node (lf 35736342749201) (lf 15638143177) (lf 68727060930637) (lf 86871619387416)) (node (lf 102816082665643) (lf 133605361377491) (lf 1693419987324829752) (lf 1425475))) (node (node (node (lf 1269909) (lf 15369764960) (lf 1269909) (lf 1269909)) (lf 1499191) (lf 121510733439179) (lf 3522871)) (node (lf 50031738707979) (lf 103916399599773) (lf 1876195) (lf 3342701)) (node (lf 88521357598865) (lf 5436448781) (lf 7584161841) (lf 86871887822876)) (node (lf 11879686315) (lf 16443416787) (lf 16980549853) (lf 119858981978166)))) (node (node (node (node (lf 9740205152083120300038) (lf 133053390143546) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737416605713) (lf 118761685926038) (lf 3482023)) (node (node (lf 30238650343447) (lf 15435956326) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 1908841) (lf 3187075)) (node (lf 1876141) (lf 13557612686) (lf 2007157) (lf 10603724830))) (node (node (node (lf 95118293082253) (lf 14630469699) (lf 95118293082253) (lf 95118293082253)) (lf 11289920813158069854242) (lf 53332287234073) (lf 3391773)) (node (lf 14429708439) (lf 1531963) (lf 139103053717661) (lf 3424599)) (node (lf 87971601793174) (lf 5436416071) (lf 130307900334251) (lf 9664225296)) (node (lf 11879653543) (lf 1008921229187940496) (lf 139104664330421) (lf 524323))) (node (node (node (lf 114908697059469) (lf 136353804124246) (lf 114908697059469) (lf 114908697059469)) (lf 7852204085) (lf 136903761928345) (lf 3326247)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 1013430876934635680) (lf 3473761)) (node (lf 35736342732825) (lf 1663051) (lf 139104127639757) (lf 10201071640)) (node (lf 102266259734699) (lf 1089990970954121427) (lf 16712016089) (lf 1425509))) (node (node (node (lf 1466519) (lf 133055940280416) (lf 1466519) (lf 1466519)) (lf 1396146674501730326) (lf 120960977617050) (lf 3506491)) (node (lf 12550643867) (lf 139100905906333) (lf 1892455) (lf 3457393)) (node (lf 123705863938201) (lf 14832738507) (lf 13577312604388730732592) (lf 10469507100)) (node (lf 12685025453) (lf 14564368533) (lf 139104664395965) (lf 126456051843126)))) (node (node (node (node (lf 109962438312073) (lf 14362001472) (lf 109962438312073) (lf 109962438312073)) (lf 62126769446929) (lf 53332287348821) (lf 3211529)) (node (node (lf 47830836371463) (lf 15704391786) (lf 47830836371463) (lf 47830836371463)) (lf 35737953443865) (lf 139103322218715) (lf 3342663)) (node (lf 6936696433977169445004) (lf 1745101) (lf 66528037642313) (lf 3416479)) (node (lf 56628540153895) (lf 62128917192777) (lf 68727329415253) (lf 123155906297886))) (node (node (node (lf 1171471) (lf 917571) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 123709622509781) (lf 3408159)) (node (lf 48930482233367) (lf 1414163272302936090) (lf 1843297) (lf 3342681)) (node (lf 1318945) (lf 7047159881) (lf 129758144512170) (lf 15369109520)) (node (lf 12416589993) (lf 63228026216531) (lf 9298262528114529304756) (lf 15704342563))) (node (node (node (lf 114910844559497) (lf 15369715802) (lf 114910844559497) (lf 114910844559497)) (lf 16443154611) (lf 9150593986187708924056) (lf 3211569)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 133606435250403) (lf 3162467)) (node (lf 53330676293661) (lf 129207314784459) (lf 925803) (lf 123155503644696)) (node (lf 3288703019) (lf 7852433491) (lf 1121530463204868280) (lf 1425520))) (node (node (node (lf 1728691) (lf 15436914790) (lf 1728691) (lf 1728691)) (lf 101717107859607) (lf 1810525) (lf 3375425)) (node (lf 14698143899) (lf 1135011022027194524) (lf 6912794663) (lf 3506547)) (node (lf 1008894837687255184) (lf 15906513101) (lf 63228563054643) (lf 123155772080156)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 2040033) (lf 136351656640566)))) (node (node (node (node (lf 1812062219) (lf 1876032) (lf 1812062219) (lf 1812062219)) (lf 97318457409704) (lf 66526963769431) (lf 3178773)) (node (node (lf 10256777031044749778950) (lf 16241279088) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 136901614297269) (lf 139103053766861) (lf 3260747)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1117020815994978472) (lf 3383707)) (node (lf 127005875314855) (lf 12396716465226405969936) (lf 112434676543674628493180980) (lf 128653464518686))) (node (node (node (lf 96217938927759) (lf 119861129461846) (lf 96217938927759) (lf 96217938927759)) (lf 133603213631667) (lf 123709622509721) (lf 3178789)) (node (lf 84628054252200188107194376) (lf 103916399583387) (lf 1585320401323032608) (lf 3490139)) (node (lf 53328528793629) (lf 13490512009) (lf 1941613) (lf 133050571571216)) (node (lf 15637881001) (lf 14430150867) (lf 66528305946681) (lf 16912449571))) (node (node (node (lf 7674638256168252850316) (lf 133055537627226) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058197) (lf 12765561280206010400794) (lf 3359031)) (node (lf 50031738724379) (lf 68723839311901) (lf 827491) (lf 3342691)) (node (lf 53330676293649) (lf 5436448843) (lf 7584194665) (lf 10201464856)) (node (lf 3288702989) (lf 7852499029) (lf 1711436585663037500) (lf 102266795671606))) (node (node (node (lf 10537345173) (lf 1876080) (lf 10537345173) (lf 10537345173)) (lf 101167352037526) (lf 53332555816989) (lf 3506497)) (node (lf 1286173) (lf 1441187618913386528) (lf 128108608413863) (lf 3342709)) (node (lf 811043) (lf 15906480269) (lf 1666395090623021106) (lf 10469900316)) (node (lf 97318524477583) (lf 1540279456911474710) (lf 3195139) (lf 117660227125306))))) (node (node (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 118211661586583) (lf 3326211)) (node (node (lf 117108525703317) (lf 16912449637) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558569) (lf 68725987057749) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 680003) (lf 1044962122311188646) (lf 3449251)) (node (lf 1482921) (lf 13960298694) (lf 134156727894194) (lf 11678236702))) (node (node (node (lf 5033517067) (lf 16643981376) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 66526963769429) (lf 3490073)) (node (node (lf 118208171548823) (lf 138555109113976) (lf 118208171548823) (lf 118208171548823)) (lf 136901614182553) (lf 139103322218701) (lf 3342675)) (node (lf 1288047087694561294) (lf 15503909063) (lf 7181459531) (lf 100065222246416)) (node (lf 1384489) (lf 15101206673) (lf 139104664576213) (lf 1425443))) (node (node (node (lf 1187857) (lf 128657222615126) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 136903762026649) (lf 3326245)) (node (lf 119307280490633) (lf 102816283967642) (lf 15101272273) (lf 3375457)) (node (lf 53328528793617) (lf 14564270217) (lf 68727060930605) (lf 11678187544)) (node (lf 129204361732267) (lf 14698602707) (lf 16712114409) (lf 14362722390))) (node (node (node (lf 1466517) (lf 126458870415456) (lf 1466517) (lf 1466517)) (lf 31339772796951) (lf 121510733373595) (lf 3359035)) (node (lf 10671595675) (lf 139100906021037) (lf 1908965) (lf 3211631)) (node (lf 123705863954585) (lf 7315628109) (lf 7583965233) (lf 11678220316)) (node (lf 12684992683) (lf 14295916693) (lf 16980549821) (lf 123157516910646)))) (node (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 118761685827734) (lf 3514795)) (node (node (lf 47830836387863) (lf 133056342933606) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 105181121531399715324264476) (lf 3162439)) (node (lf 121508719763613) (lf 1679561) (lf 66528037642343) (lf 3219847)) (node (lf 1876149) (lf 1712209) (lf 68727597867123) (lf 10603749406))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 66526963769369) (lf 3490077)) (node (lf 14429905047) (lf 33539064487963) (lf 139103053652125) (lf 3490135)) (node (lf 87971601793166) (lf 7047028807) (lf 130307900137643) (lf 117657408552976)) (node (lf 12416524455) (lf 1728595) (lf 9298276040563618513108) (lf 14362001443))) (node (node (node (lf 114908697059465) (lf 138552827412566) (lf 114908697059465) (lf 114908697059465)) (lf 7852236853) (lf 9150593986187843240136) (lf 3244331)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 1859683) (lf 3490145)) (node (lf 53328528777241) (lf 12175328511995280900106) (lf 139104127639725) (lf 10201096216)) (node (lf 128654538801323) (lf 1744981) (lf 16712016057) (lf 1876142))) (node (node (node (lf 1728663) (lf 136354475212896) (lf 1728663) (lf 1728663)) (lf 1396146124410372118) (lf 120960977551514) (lf 3522875)) (node (lf 14698127515) (lf 1135011022429913260) (lf 7047274567) (lf 3359091)) (node (lf 123705863938193) (lf 15906480331) (lf 1990771) (lf 10469531676)) (node (lf 11879686285) (lf 16443482325) (lf 1139544861982818492) (lf 128655075131446)))) (node (node (node (node (lf 1006739467) (lf 14630469696) (lf 1006739467) (lf 1006739467)) (lf 11216124826914660876304) (lf 66526426882133) (lf 3244303)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023593) (lf 123709890977949) (lf 3162443)) (node (lf 8117288054694580748428) (lf 1876173) (lf 66528037642281) (lf 3441021)) (node (lf 10847144904496058220550) (lf 53331750363153) (lf 68727597867093) (lf 10604027934))) (node (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 133603213615283) (lf 136903762043093) (lf 3440927)) (node (lf 48932092846101) (lf 1414162721943142426) (lf 53332555800657) (lf 3359067)) (node (lf 18144022470681) (lf 14027399367) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 11879653513) (lf 12470404365078758056002) (lf 9298276040562678857908) (lf 917539))) (node (node (node (lf 114910844690577) (lf 126458467762266) (lf 114910844690577) (lf 114910844690577)) (lf 12685090997) (lf 1794139) (lf 3162419)) (node (lf 1269787) (lf 68723570860061) (lf 128658297356515) (lf 3228003)) (node (lf 35736342700049) (lf 15772377291) (lf 925799) (lf 15369175064)) (node (lf 4094009387) (lf 6241853525) (lf 2072701) (lf 16241770610))) (node (node (node (lf 945853788618670228) (lf 15704342629) (lf 945853788618670228) (lf 945853788618670228)) (lf 828762948696850582) (lf 53332555817045) (lf 3408193)) (node (lf 120409073901723) (lf 35738222010417) (lf 13208337187768711561254) (lf 3539315)) (node (lf 319523) (lf 14027432077) (lf 1666395641519816786) (lf 15369207836)) (node (lf 15906218125) (lf 1761367) (lf 16913465568) (lf 138550679928886)))) (node (node (node (node (lf 2885804043) (lf 15435874368) (lf 2885804043) (lf 2885804043)) (lf 97318323159184) (lf 53332287348761) (lf 3277077)) (node (node (lf 10671562903) (lf 16643981424) (lf 10671562903) (lf 10671562903)) (lf 101717107875993) (lf 121510733389981) (lf 3342667)) (node (lf 8117414157133615890572) (lf 12027736542807803314182) (lf 1925227) (lf 83572547584016)) (node (lf 127005875364007) (lf 15101206733) (lf 112434676557187076642734132) (lf 10604118046))) (node (node (node (lf 10671497359) (lf 123159664394326) (lf 10671497359) (lf 10671497359)) (lf 16308953267) (lf 136903762043081) (lf 3195173)) (node (lf 101715094462613) (lf 102816351084699) (lf 1585320401054597152) (lf 3539291)) (node (lf 18144022437905) (lf 14564335817) (lf 68727060930667) (lf 136349106503696)) (node (lf 15637749897) (lf 133605361361107) (lf 1693419988130267224) (lf 12215238710))) (node (node (node (lf 7674638256168252850312) (lf 136354072559706) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443220149) (lf 1558296054712647706) (lf 3408183)) (node (lf 32437673615371) (lf 95509714816837451367415836) (lf 860261) (lf 3359079)) (node (lf 88521357631641) (lf 6241755211) (lf 7584194641) (lf 133051108442136)) (node (lf 7315267629) (lf 7852433429) (lf 1711436585662906428) (lf 12214337590))) (node (node (node (lf 12147957909) (lf 16241279077) (lf 12147957909) (lf 12147957909)) (lf 100617260679318) (lf 68725718605909) (lf 3522881)) (node (lf 51129505521691) (lf 1441187618644951072) (lf 127008828350631) (lf 3252619)) (node (lf 368681) (lf 8707854109071898132620) (lf 134706483716307) (lf 133051376877596)) (node (lf 96218744414351) (lf 1540279456911376406) (lf 3227907) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a454c3c50811 0x8543e1454b89c2 0x10439b48ab8e4a 0x22be2ab88ad8fa2) (w 0xd4c458c33f0631 0xe22459c38d0716 0x102245ac38d066e 0x22e619088b78792)) (q (w 0x1f5245dc3530632 0x22fe3e888bd8aae 0x18ca36fc71d0dbd 0x230e33a88c18e3a) (w 0x28c20648c58246 0xd4c299857f118f 0x13ac2d383210632 0x1d62464c4130bc6))) (q (q (w 0x1c7433a48cb885e 0x21ac217875c919b 0x38c09148cf913e 0x234e1d0838891a3) (w 0x184433f48d58082 0x219a46bc2ff0cff 0x19f2465c8911196 0x236631c82ff0c1e)) (q (w 0x236e46785571195 0x17cc2f883271192 0x237638387049193 0x232445b48df8cf2) (w 0x38c40048b78826 0xb0c0a081231193 0x2144056806b0f2a 0x1152470c08906ae)))) (q (q (q (w 0x15fc20488e3867e 0x17cc2f88533070e 0x1c2a472c5a70bc6 0x238431d85c30c22) (w 0x238614c858d00da 0x1042473c4d50a01 0x1d542f388e10792 0x17c42f9886f116e)) (q (w 0x28c20848e191ca 0x23a6220831891cb 0x15fc29983531176 0x169c2f184eb11ca) (w 0x49c46087009177 0x1c1c36548e58b86 0x12fc476c70511d7 0x524478c5c311df))) (q (q (w 0x23d60a484be91e7 0x16fa47bc5570f35 0x38c40348f98a1e 0x1b42c548fb90ae) (w 0x23fe1e4841111fb 0x49c480c8c10d8d 0xa2c2e1490391ea 0x1c042ab889f0fe2)) (q (w 0x52409386330c26 0x24142ab879e920b 0x56c14c88e4920b 0x241444887590f36) (w 0x22401a80ad015e 0x15fc20484111166 0x22ec47088ff09aa 0x169c2f8858d09d6))))) (q (q (q (q (w 0x1c7436348b3916e 0x23862ab889e9177 0x1b1c472c71d0ccd 0x22341cc873691ff) (w 0x1e7c1cc8722920b 0x1a2c3628644920f 0x242e18689098306 0xe5c23b820d0596)) (q (w 0x12fc25d82ff05f6 0x64439d81a702ba 0x1b2c45f81c711aa 0x170c382860b0cf2) (w 0x216c3f8880b0516 0x1edc41a887b113e 0xd6c2c684eb0aae 0x57425f490d86a6))) (q (q (w 0x22fc46a8737120a 0x170c382860b0d96 0x243444887ed0516 0x14e419385f10b1a) (w 0xd4c2f284690bc6 0x243627583210632 0xbfa487c7070cf1 0x22fa488c5c311be)) (q (w 0x14e4193890d0396 0x13ac190831906a6 0x6bc13d490d8bc6 0x6440e381a29227) (w 0x245613f827b035e 0x24523e8c5570fa1 0x14e4193890d015e 0xc8418c83530bc6)))) (q (q (q (w 0x155c433490d89d6 0x1604486891790d6 0xc641a985330afe 0x22dc45983270642) (w 0x169c2f185f309d6 0x8fc0d048b38b52 0x6cc0c881c7116f 0x2436191850b0a02)) (q (w 0x6cc0c881c70f8d 0x13ac191850b0a02 0x246e2ab88449233 0x14d442485a91232) (w 0x13ac2d383530632 0x24662f188b30a66 0x246a48ec35708d1 0x22cc424891909aa))) (q (q (w 0x2466140827a9167 0x222a48fc1b30a39 0xf1423449218aae 0x24961b588b09247) (w 0x1b420849278716 0x24a419389209253 0x22cc42388950b16 0x248645988470792)) (q (w 0x1154236830f06b1 0x104420480a300d6 0x1e740ae89029253 0x11541d080a70e72) (w 0xd41c7833f0632 0x224494838d070e 0xc9c20484110826 0x211c49084d70afe)))))) (q (q (q (q (q (w 0x17c427588b310d2 0x240e2d385e50be6 0x1fbc284819f0fa5 0x16fc445828b0a1a) (w 0x182c38288f90b86 0x24860ae84bf0d96 0x24a61d083a50631 0xe1c1c789210e72)) (q (w 0x60a495c58d09d6 0x674322819103a6 0x1fbc345827d0c0a 0xa2c1498515061a) (w 0x22444581ab0502 0x23e42e185bf0762 0x1aa438283fb07fe 0x1b1c36586130c16))) (q (q (w 0xe8439c815d097e 0xe3c19b831906b6 0x20cc3da858d09d6 0x6ae18d841d10ee) (w 0xa4191837f0631 0x186447c804b1116 0x1b34305860d0e0a 0x57410a84bf0d96)) (q (w 0x1f4a014c58d09d6 0xa4302c7390082 0x9ea014c035083a 0x1b360508619847e) (w 0xa4496c3990c09 0x216449581ab0712 0x169c2f285e308d2 0x226420e88950b52)))) (q (q (q (w 0x240c2f988690be2 0xdc403e811e8053 0xc8c3ad816b0632 0x222c14c87390ef6) (w 0x23e42e1839908fa 0x1b1c38084bf0976 0x1fba0d5c58d09d6 0x1866140828b0c32)) (q (w 0x162c497c4ff04fd 0x159c17f4931847e 0x170c382860b0cf2 0x170a499c58d0c32) (w 0x1b2c30587050c32 0xffc0448933097e 0x16340d586130d52 0x22542d385e70bca))) (q (q (w 0x21a42f88899083a 0xc6c01489030be6 0x135c038858a8357 0x11b41a883190646) (w 0x24d6073812e9267 0x5240aa879d0ef6 0x24cc42c81ab026a 0x169c2f284eb070a)) (q (w 0x6ae01485f310d2 0x1ac3ce861911e5 0xdac1ac846d01ea 0x248430248f3871e) (w 0x1d6c05087ee9243 0x186614c828b0c32 0x23cc1c5892d1241 0x17942c680290356))))) (q (q (q (q (w 0x17c444c841d112a 0xa648185f310d2 0x142c0cd830f0a39 0x222c3e983590a02) (w 0xfec18d85571256 0x170c38086130d52 0x163427583cb0c32 0x226420e88950b4e)) (q (w 0x240c2f988690be2 0xa6014857f075e 0xca20d5c60f0e11 0x224230cc38d116a) (w 0x248644f88f38aae 0x49431dc6110c75 0x72c104492b81c6 0x11a42bf8532925b))) (q (q (w 0x24ce2f285e306ae 0x49417d81030ecd 0x1a4c30086230136 0x12ec1818009063e) (w 0x26e20e83fb07fa 0x40e42d847d0ef9 0x19e4365809b0f95 0x184c30586330d52)) (q (w 0x1f642e087010e0a 0xaac05980cd026a 0x474132827b0502 0x71c0f480350342) (w 0x1a403981910716 0xd241a283af00de 0x162c28681b30682 0xc8c48685010a16)))) (q (q (q (w 0x14cc1a983190656 0x163427584ed09aa 0x179c2f285f30be2 0x26e2f185a90b4e) (w 0x5543cd89350ef1 0x12fa300c1350292 0x1802311c2ff0ace 0x1b2c311815d115e)) (q (w 0x170c382860b0cf2 0x28411f89148c03 0xa2c3ac87ed0d27 0x219c20e86010532) (w 0x1634275888d1122 0x26c2d485f30be2 0x24de0e587be921b 0x155c3f886930eb9))) (q (q (w 0x16a427582990516 0x17c4470890d0136 0xc6c1c64693921a 0x24ee2f888e09273) (w 0x234245ec1cb1179 0x24fe0a4893d812e 0xad44a0c2cf0ef9 0xffa4a1c0d701ce)) (q (w 0x4cc044826d09ea 0x24fc3cf80431286 0x1e7c0ad88d089eb 0x22405080ab0eba) (w 0x13d43f8823f122a 0x70442d880b117e 0x4c4035812e89eb 0x22f42ab84f4922b))))))) (q (q (q (q (q (q (w 0x18cc32e86670d52 0x10742e187010c26 0x163427586931276 0x243404d89330b52) (w 0x13d62ab886a8137 0x26e48685f30136 0x199e3c381cb0f15 0x1a4e40385571015)) (q (w 0x1d643f6809f04f5 0x180414082990516 0x69245ec41d0aae 0x24361028209035a) (w 0x22f4479493b8086 0x19e417f48bd8b1a 0x82c30581351287 0x10c1028705122a))) (q (q (w 0x6bc14081a30b86 0x2516055827f04f6 0x10744a2893b117d 0x245c2c688bd113e) (w 0x9ea45ec5f30be2 0x1d643f6893b8142 0x170c14082990516 0x22413d48f991f2)) (q (w 0x48c3f68281128b 0x524071893f0c02 0x184c31988570f36 0x155c20e88f90e02) (w 0x82c4a1460191e6 0x68c38282050c16 0x9ec14081af0b86 0x1fc4044803504fe)))) (q (q (q (w 0x107449f8123024a 0x1fc247cc0e30292 0xa64145875d1276 0x184c38085c30502) (w 0x1e7c20e88f90c66 0x245c300889f10b6 0x22f434985f30be2 0x14d426a85810582)) (q (w 0x240c2f3858d0136 0xa601489330bc6 0x208c04dc557103d 0x1f0a300c0290b03) (w 0x142c0d98191038e 0x16a430083230a02 0x14cc1a983190a6a 0x169c01488210bc6))) (q (q (w 0x56425f460189d6 0x135404d48bd8732 0xa441088230c02 0x15542ac888c8053) (w 0x180607a846c8137 0x52447cc0e30249 0x249e493838c9207 0x1cca499c1bd04f1)) (q (w 0xe2a49dc149028a 0x5a40984943874e 0x195e3868656928f 0x25260c1822d0c7a) (w 0xbe24a5c28b04d1 0x96c2db494d85a2 0x166416985dc929f 0xcdc19f840e92a3))))) (q (q (q (q (w 0x50c046812692a7 0x255e472867492ab 0x52416882fb0562 0x256e0b6881892b3) (w 0x25763b983570ef5 0x140a4afc3e11249 0x16842c44961833e 0xbf4461812692c7)) (q (w 0x1c4c38a86c892cb 0x25a617482c292cf 0x4b24b5c0a70261 0x25b63c387c7014e) (w 0x1e524b7c043025d 0x10c3df497182da 0x25d6309871092e7 0x19f44bbc6d10d9d))) (q (q (w 0x19824bdc4bd12f3 0x25d4319460b8c16 0x25f648084bc8c67 0x25fe38987150ced) (w 0x1c7435b498185fa 0x19b24c2c6c71307 0x1c5433449878c1e 0x1af24c5c6351313)) (q (w 0x260c3884987930e 0x263e2508870931b 0x190a4c8c97b05f9 0x1e40c1861f0dd6) (w 0x264e1d183188c87 0x264a4cac327070d 0x128c18c49938926 0xd4423744a7894e)))) (q (q (q (w 0x10e44744997893a 0x26661cf831891d3 0x170a4cdc71d0cb9 0x237c2e141ab8356) (w 0x267e4cd8674933b 0x88415949a184da 0x269630786629347 0x1ab24d3c63904da)) (q (w 0x26ae31b89a98e0e 0x1c7435449ad87fe 0x18da4d8c701135f 0x269413749b38c16) (w 0x6ac35749b58c72 0x1f8c145884c8357 0x67c13f49b7902a 0x127624e83189373))) (q (q (w 0x1f9c3f1841d0fe9 0x26f64d786c69377 0x18e24dfc7150e25 0x233435449c18c1e) (w 0x2064145886e8d53 0x1b3c25e49c38fce 0x17cc3fb460f8c1e 0x271e0218204938b)) (q (w 0xc324e4c8430321 0x22240c849cb8d06 0x60c3048646939b 0xc3412589088c13) (w 0xb1403882c08c8f 0x4b24e7c1c51213 0x274e07989d1813e 0xbf24eac4eb0b0d)))))) (q (q (q (q (q (w 0xf1c20649d792f2 0x276e0e5853893b3 0x197a4eec0430265 0x9bc15989df9312) (w 0x278e26a853493c3 0x1ae24f2c49508d9 0x27a635589e78e2a 0x13542c549eb88be)) (q (w 0x27be022838a93db 0x1e724f8c9ad024d 0x27d63cf89f38aaa 0x8224fbc19f0a11) (w 0xed442b49f9833e 0xb3c3c149fb911e 0xb3c3bc49fd85a2 0xb3c40649ff900e))) (q (q (w 0xb743ed4a018efe 0xb7444d4a038ece 0x23640934a058ef6 0x1dd406d8850940f) (w 0x139427585849413 0x71c2a885369417 0xef4206453786a6 0x155c44a4a0d8872)) (q (w 0x3643bc4a0f8ab2 0x9ea508c8070f36 0x28560508a138476 0x1f4a306c60d0dd9) (w 0x1f62376c7d50aaa 0x214250bc7c7083a 0x28663ba8871090a 0x286e0f381f50a71)))) (q (q (q (w 0x287618883150759 0x19ac379c7070de5 0x28861b58358943f 0x19d4511c71d0ddd) (w 0x6140c582a8944b 0x177c4bf82fa944f 0x197a515c2dd1453 0x1bba516c6f10e2a)) (q (w 0x39c09646ef92ea 0x28be1c7838a92eb 0x28c612882570585 0xaca381c9bf0e05) (w 0x17e2519c2fb12ae 0x431e8a358e1a 0x163c3d14a378306 0x1bc638a86f09473))) (q (q (w 0x1e921a3c3470025 0x17e40004a399472 0x163c2bd45f98bf6 0xac44ef826e8bf7) (w 0x28f60f281d09477 0x28fe144828b0ec1 0xbec520c9570569 0x1efc14587c29487)) (q (w 0x1846308866e948b 0x1c4226cc4e509b1 0xd5c1c6466f91ca 0x64c0e08208948f) (w 0x292e0e582049493 0x1e32526c9df04d1 0x8a42be4a4f8516 0x127624c849c94a3))))) (q (q (q (q (w 0xf1c2394a5388d2 0x1bc0964a5581f2 0x23a4051840a94af 0x296607c846c8817) (w 0x296e0f381ed0409 0xaca52ec1ad0409 0x243c17d4a5f8452 0x1c3435246618cc2)) (q (w 0x1c3434b46a58d06 0x243e24889928d2f 0x9b24c9c8ab0fa9 0x14fc2f04a618326) (w 0x2996147882694c7 0x103419084350631 0xc842074a678822 0xaaa535c43b14d3))) (q (q (w 0xf142394a6d84b6 0x244e48981a294df 0xc62538c3270719 0x124c2344a738926) (w 0x29de16b876c94eb 0xe2253cc3e90631 0xce42064a7b8086 0x29fe1b6846c94fb)) (q (w 0x103a540c18b043d 0x10ec18c495f92be 0x6141554a83886a 0x2a1e1f18318950b) (w 0x1aaa544c49114e5 0x170a334c6690e2a 0x8841634a8b884a 0x2a3e262812e951b)))) (q (q (q (w 0x1702548c5f51031 0x6842814a938b1a 0xe8e1d18998952b 0x68a4ccc0430719) (w 0x244c13f4a97835e 0x2a6e38885e09533 0x28d434146138c26 0x16da341c30d0002)) (q (w 0x9fa51ac5ed04be 0x8f41634a9d847a 0x1efc1448746953f 0x135e27284d69543) (w 0x12fa4ebc9d70975 0xf142064aa38732 0x2a9e1f78584954b 0x274a554c3bf08da))) (q (q (w 0xd5c1c34aab82ce 0x29f653e8410955b 0x48c557c9010975 0x29fe53f84729563) (w 0x162a559c08f0245 0x13fc26c4ab5847a 0x2ae6118827a956f 0x49255dc7150c69)) (q (w 0x262c15a4abd9316 0x9ac4d98126957f 0x2b0e16e82fa9583 0x160e12a85830b65) (w 0xb0a2d9c99d05f5 0x184c35b499d81ee 0xcf400a461388b6 0xffc4de84be958b)))))))) (q (q (q (q (q (q (q (w 0x2aee55d86b8958f 0x2b26071846111a2 0x1ae42bb852708c5 0x18d436887150dea) (w 0x111418c4acb8c72 0x97c1604acd8892 0x240425f4acf84aa 0x48a569c12515a3)) (q (w 0x23bc2e24ad581b2 0x2452287c50f085e 0x107c4d648ef82c2 0x18256bcab3011e) (w 0xc9c2084015802a 0x2b6e23d846095b3 0x82256ec0290b11 0x17cc17a4a5d94ba))) (q (q (w 0x117c4c284ba95bf 0x7ac07681cc95c3 0x1214299853b0ece 0x118c22f84cf069a) (w 0x1f4c37a86b90aee 0x18d456586d10e2a 0x18e63ed80d70c72 0xa0417f85650b81)) (q (w 0x1bd42bd822104f6 0x1c7436886750e02 0x4a35cc6b70d7a 0x21c06680cf0376) (w 0xe8c26383a70996 0x12141c488b50ece 0x1ae4231845f069a 0x1d1c04480970f7e)))) (q (q (q (w 0x4945598123006a 0x1f6c3ec858f0c72 0x1f2c2f985f50faa 0x18e606b83b50f9e) (w 0xd3c30386730d3d 0x153429946b98002 0x4c2571c3531597 0x2b9e01f8ae582ca)) (q (w 0x161a574c35111a5 0x93417d4aeb847a 0x2bb616c85dd05b2 0xfc0b080e9025d) (w 0x2bc62d1851c95df 0x1f024d2c9a50d5d 0x26cc1354af38586 0x1ab447584ba95eb))) (q (q (w 0xff44d581268d5b 0x2b46568812291d7 0x25c4d6c9ad0245 0x2be60a1874695ef) (w 0x1f6c57dc2e90ecd 0xc3257ec47b08fa 0x33c3a3468d8d1a 0x2c06057840c95ff)) (q (w 0x1032581c0a90e8d 0x22ec32e4b0580da 0x22ee4bf85e08cbb 0x1f2a4b3c9670bb5) (w 0x1b443574b078bea 0x1b4c33f8ac28d5f 0x199634086649613 0x2c2e18d838f070d))))) (q (q (q (q (w 0x1332586c2810b81 0x1c642f04b0f82e2 0xaca367c6cf0da2 0x1c1c35d4b1185ae) (w 0x22dc28147058e0a 0x154c26a818515e2 0x169c2c587cf062a 0x1c1e45f84d50b0a)) (q (w 0x22de392803f0f0d 0x492578c329070d 0x9040e64b139202 0x22fc26a858b0a76) (w 0x1c1c18c836f0aa2 0x261425e47078f9e 0x2c5e0a48786962b 0x48a58cc3c30631))) (q (q (w 0x5c43a34b1b812e 0x1a2c36286fa963b 0x9f258fc30d0b3a 0x26a41fe4b21836a) (w 0x1bc13d4b238d96 0xc642a88190964b 0x14ea593c3e50b4a 0xc641b78551039a)) (q (w 0x2cae0ce85029653 0x8ce2d282330b0d 0xe6409a80610e49 0x1c5436484b90976) (w 0x1c4e23d85db0e26 0x1c4c596c3cb0f91 0xdf428181b1035a 0xc643ed851b06ea)))) (q (q (q (w 0x16341f285a1164e 0x1354383853d0f9e 0x1d42c345a1917e 0x22fc26a85a10e27) (w 0x168658387d50e0e 0x1054343c6870619 0x1a6c3e386ff0836 0x117c012834f064e)) (q (w 0x140438e86b708b6 0xc6428d871106b6 0x16341f28b270bb6 0x14f428f87cd0f8a) (w 0x11ec45f84d5075e 0x1f3c38385f10fb6 0x161c03a87068e3b 0x168445f84d50e3a))) (q (q (w 0x16863838b2d160e 0x1c76280891f0a15 0x161c2db825f0585 0x2ca42a6807300ea) (w 0x1f3c26a87070632 0x1c1c1e185a1117e 0x28c57c87868b43 0x35c2304707815a)) (q (w 0x29d61aa8a74923f 0x118257cc58d0bbd 0x1a2c1864b0781c6 0x162c12a85b68d17) (w 0x53417d4b278b0a 0xd545294b298532 0x5240ae88b6965b 0x2cbe0518746916f)))))) (q (q (q (q (q (w 0x25b43c380e70ecd 0xfdc09a814902aa 0x36c57d87c09663 0x1a941864afb81c6) (w 0x1af636886bc8d4b 0x9aa35bc8cd0d6d 0x21c1fa48cd812e 0x2cd647f82b29667)) (q (w 0xac2584cb090975 0xa645814b3785a2 0xbea581c7c3148a 0x124448e4b3991be) (w 0x2cf6298838c9677 0x8fc0c2851d1529 0x2cfe3e78241039a 0x10225a0c38f097d))) (q (q (w 0x168c59f4b43864e 0x13542c2858b13c6 0x177a59fc8bf0b42 0xd4c18c4b458cde) (w 0x14cc3e78b3f168f 0x2cfe2d088bf09aa 0x16d22d7c4eb0b5d 0x13ac2d845b589d6)) (q (w 0x253e275894e8b63 0x14722dbc4eb0b6d 0x13a42a9451d89ce 0x160e27585828aa7) (w 0x70a51ac3ef1469 0x138c2ce41c382f2 0xd3e182834e8b3b 0x166a2cfc4e30b3d)))) (q (q (q (w 0x5ec116459b89c6 0x8ae0bd822a845b 0xeda2a4c4e10a91 0xc1c1dc43b7860e) (w 0x65e0bb81968773 0x134218fc303063d 0x5f426944d182fa 0x28360518a0c89a7)) (q (w 0x1ae24a4c17b1291 0x180c00046b9860a 0x181e30380008c07 0x22fec5fd0001) (w 0x18f40c140018bfe 0x18f631f81828bff 0x60a31fc6410305 0x1a1418641838c8a))) (q (q (w 0xc36344830c8c83 0x156a322c6e90ab5 0x1c54316455b8dce 0x189e36886268c5b) (w 0x186a317c6d10c5d 0x1a04314461b8d02 0x18c634086308c53 0x1a3a340c70d0da9)) (q (w 0x1c3432446858e1a 0x1a2638786988c93 0x18f22fec70f0bf9 0x1c3c320463d8e1e) (w 0x1a3e37f86d68c83 0x18fa000c6ff0001 0x1bfc343463f8dfe 0x1a6637586d88d0f))))) (q (q (q (q (w 0xc3234ec6eb0d39 0x1b14310430d8dd6 0x180e36286028c43 0x1892345c6c50d15) (w 0x19cc32646258ce6 0x194e33986528c9b 0x19c232dc6730cb5 0x19cc30346718ce6)) (q (w 0x134618484d08c0f 0x1342269c30909a5 0x137426944d189ba 0x136e27284da89a7) (w 0x28d22c1c3e50b05 0x50c56b467389d6 0x108420b868a8d8b 0xc6c1c346d187f6))) (q (q (w 0x73403982c28dab 0x161c2db818b04be 0xc542f985f500ea 0x278c59f87cf1632) (w 0x1b5e45f85a109aa 0x2aca36cc0dd1621 0x58c3a3878701c6 0xbea373c13502da)) (q (w 0xa6456146e9859e 0x1bfe14c82fe8dd7 0x1c3628885131215 0xb1c16181e7039d) (w 0xbf238ac0730e1f 0x26c41fe4a358cfe 0x3a408c49b18b86 0x2c4646e85c495af)))) (q (q (q (w 0x2a9a5a4c0db1635 0xf942c54aa787c6 0x4943c34b4b8b0e 0x2d3e1ac8386969b) (w 0x181a5a8cabb08c5 0x18225a9c127012a 0x280c17e4b5585b6 0x1b5c3764b579156)) (q (w 0x17844c684608daf 0x2d6616b848501ba 0xbf25adc32713dd 0x237c2e24b5d9176) (w 0xebc2c448df85fe 0x14340c9850896bf 0x118a5b1c31b16c3 0x82c51a4b6581ae))) (q (q (w 0x8fc055827a96cf 0x2466110891896d3 0x2dae16880f10f81 0x2db656182fb0ece) (w 0x2dbe2bb86ef0bb5 0x117a052c0a5019d 0x27a41fe4b71931a 0xed4212808f08be)) (q (w 0x2dd62ae85c096e7 0x4b418d80890801 0x36c26787870e3a 0xed422f857701ae) (w 0x2d0c3e34b778f9e 0x26bc4c18a2316ee 0x1f0c50185df0e22 0x163c3b38475098a))))))) (q (q (q (q (q (q (w 0x1f6c36b87d70fb2 0x1f2425283e307d2 0x1f3c18c84a30922 0x2444d844a3917e) (w 0x128e2fa84a2898b 0xb5c06e8b710bbd 0x260c5118b769363 0xbea5b8c711135e)) (q (w 0x1aa417f4b779186 0x109414c808f07fa 0x22ac3e187470f0e 0x4d40b7816d02c6) (w 0x1b6c18d86d08d53 0x1b4626784d10e3a 0x1e1c3a380db16e5 0x177a5bcc16902e2))) (q (q (w 0x163c24282dd16e2 0x1f0c3ea87d10fb2 0x2dc618d84008fa3 0x21c08c4b7b871a) (w 0xbf414c82c90e8e 0x14f42994b7d85fe 0x15dc2ed834d099e 0x260c51189bf08b6)) (q (w 0x2df25bfc6750cee 0x1f0231cc1450c72 0xbf45be82d101d2 0xa040528a4496fb) (w 0x21c55587c1129a 0x1e1c5be81570e8e 0x1f6c3e184b50c72 0x13341d387250be6)))) (q (q (q (w 0x155c36888be814b 0x26bc51184810aee 0x1d9c052867516fe 0x13341d388ab0fa2) (w 0x1f3c18c87c50f9a 0xed428f87d50946 0x1f5c2f987db0b1e 0xbf2052c7d90dae)) (q (w 0x12145bc8b7f1156 0x4d435487671406 0x1f0c3ed858f014a 0x1f5c3ec83b50be6) (w 0x177a052c7d50dae 0x121416e86399302 0x1f460a886d18b1e 0x14ec4c0c1eb0aa5))) (q (q (w 0x13645bec53316f3 0x2dfe2048b430702 0xa04581829915fd 0x2b5c3c34aff8f86) (w 0x25340a282c90f82 0x1c7256bc2ff05f2 0x15dc45f84cf064e 0x2bfc56b86751446)) (q (w 0x1d9c5bf83af07ce 0xe9c39288ab0fa2 0x128c3e78319099a 0x1f0c05287c70faa) (w 0x1f5c2f987db0b1e 0x1d1a1f3c7d90dae 0x1c6c0b8867f0dd6 0xb7436885df1156))))) (q (q (q (q (w 0x4d42c787c3090a 0x58c5ad88be8dd7 0x132c375876702de 0x1f1c2f987db07ce) (w 0x1b5c3eb87d9014a 0xff2052c6ed0faa 0x8844a243e78122 0x9fc38e8a968997)) (q (w 0x88426787bf04f6 0x15dc04480910636 0x288c1fe83fb0af6 0x163c2e18701135e) (w 0x17cc3e187db0532 0x11143a384130fb2 0x29421a87c7076a 0x1b5c3eb87cf0632))) (q (q (w 0x131614784c4814b 0x1094047813f11d5 0x152434586e2928b 0x11ba56bc1e3152f) (w 0x24743764aff86ae 0x128c3e783190782 0x2aca052c0a50f92 0x12144d844a3827e)) (q (w 0x151c2a2890a9363 0x2d6e4df85dc9217 0x10325bec35716f9 0x17d40524b7f875e) (w 0x36c242845e814b 0x22ac37f87469703 0x5bc09a816d0f86 0x2e0e37986ba8dff)))) (q (q (q (w 0x2e1636d847f0d15 0x275a5c3c7cf0321 0x1a941dc4b8982aa 0x88413d8a448d4b) (w 0x8a43df4b8b8502 0x29c2064b8d8f82 0x12b42578318971f 0x12be267857c895b)) (q (w 0xebc22d4b918a66 0x2e560ad82fa9727 0x1022598cb310e8d 0x2e662078b9780de) (w 0x2cc2370c6e10a91 0x13442bc4b3182b6 0x2e7626d85009737 0x2c9a5cfcb310f85))) (q (q (w 0x13542994ba189aa 0x2e96192840e9747 0x2e9e2d383bb0b09 0x8aa5d4c5a90b0d) (w 0x3bc236426784ce 0x295e52b846c9757 0x13425d6c1550f85 0x1d42c24baf8db6)) (q (w 0x2ece2c68bb18b0e 0xbec5dac9790975 0x2e841888b3e976f 0xd142044bb98f9e) (w 0x102659f832511ce 0x154a5ddc64b032d 0x14ec2d081eb061e 0x140a2d0c4d51746)))))) (q (q (q (q (q (w 0xb0a5dec50b0676 0x12ea5dfc5890bda 0xb3c5c44b239646 0x2f0612f85b69713) (w 0xb1a5e1c97d0245 0xa3c1354bc58482 0x2f1e110823d0f7e 0x2f262d482370b0d)) (q (w 0x9ea5e5c07308dd 0xa5c4a64bcd80e2 0x15a42e04bcf8426 0x2ee41a68b9297a3) (w 0x1d438a4b938b42 0x2d5e5ab87c28e2b 0x2ca63b38a031651 0x2d5a5dcc2c90bbd))) (q (q (w 0x1c943b387c302a2 0x2d5c5948b1c96af 0x84c17c4b1d8f86 0x16642cb890b052e) (w 0x2c722cbc5e10bbe 0x11945d04b1d8dfe 0x15da594c7cf0b42 0xcdc5cc4bd3899e)) (q (w 0x2f5e1928b9897ab 0x3525ecc23d04f1 0xbea5edc0d300c6 0x126c18c4bdd8502) (w 0xde44c04bdf893e 0x70a4c0c5330a76 0x295a5f0c63f0c9e 0x12f252bc0eb02c2)))) (q (q (q (w 0x122c16b86cf8d9e 0x1f1c20f874697c7 0x2f9609680ad013e 0x2dae17e8b6b1405) (w 0x2f9e21f84370631 0xc625f4c5190a01 0x22c25f5c44d088e 0x11a2458c3e906e6)) (q (w 0xb4417d4bed9796 0x2fc61e38baa97df 0x2b2a5f9c2d105f9 0x23c5634acb86aa) (w 0x22ac5f94bf58286 0x8ec13f4bf78f86 0x2fee12f85b497f3 0x2925fec00f01a5))) (q (q (w 0x2bca5ffc311062a 0x9f2600c2c9055e 0x8bc5c34c0389f6 0x2bc13e827b033a) (w 0xb342ff4c058392 0x174e2e98c02980f 0x11a2601c3cb0b15 0xc62234c37906de)) (q (w 0x8f41614c0986e6 0x169411b85889817 0x1e1c0758be4981b 0x1f0c0aa81490ece) (w 0x286c1624be5826a 0x1f0c5c38b6d0392 0x2f9414082a5054e 0x17fa5f2c7db0baa))))) (q (q (q (q (w 0x1b52607c4d30d02 0x58409746d5869a 0x1e1c3b38c11807e 0x304e06b80e301ba) (w 0x260c1fd86d508b5 0x26045f646d5935e 0x2bc41c384f9182b 0x22c45f64c1786ae)) (q (w 0x306e19385009833 0x1c9401f87070261 0x4d40a181590f0e 0x3ac01f812e8e0f) (w 0x1e1c3b38725183b 0x4d40a1814f02b2 0x30861f0891c983f 0x2a82611c35117d9))) (q (q (w 0x14e417f87c1180a 0xe841ba88ab17ee 0xc9c1a9867f070e 0x12ec45f86ed0da6) (w 0x1f3c5f384431662 0x2a863e187d50826 0xe242268447168d 0x12ec0ad88b70e8e)) (q (w 0x104c3e786d50d8e 0x1a54185831e968f 0x94185c6070d72 0xfec22d845f0012) (w 0x26bc4c18c0587fa 0x2d1c1c784b90d8e 0xed42aa85570dda 0x1e9c3e28aa10f8e)))) (q (q (q (w 0x1f5c3e187d50826 0xe845f88b569543 0x22fc33f89951162 0x2cc41a884bb0da6) (w 0x17c420987cf17ce 0x295a598c7c30faa 0x1e1c392844d17be 0x5240ae87470ece)) (q (w 0x11363e78c1f02aa 0x11cc06b80f51699 0xc6c01a83fb075e 0x30645a3c3870712) (w 0x1bb431d89af06ae 0x113425d86d30d8e 0x2a843e48b310f8e 0x17c42e887db0f86))) (q (q (w 0x11363e587cf0826 0x1e1a550c1eb0399 0x18f432a4b31815a 0xc9c5cc4217842e) (w 0x195634b834e8c7b 0x91c2cf4b4d9396 0x2dba5abc5770afa 0x157c1ca86870b2a)) (q (w 0x1a24347855b09a2 0xd74012834f0d36 0x1f143e6845b08be 0x1b6c2688b568ab7) (w 0x1656186868b0df2 0xfec1fe80090615 0xf9448e430b804a 0x107c1f343e587de))))))))) (q (q (q (q (q (q (q (q (w 0x113431e88be87cf 0x1a3e0128b4c8d13 0x116c22f841b082a 0x98a34dc9830daa) (w 0x17841648a030106 0xd6c11a869b0e22 0x7ac0e68553170e 0x13e4299853b0a7a)) (q (w 0x1f6c3e287cd070e 0x28543df4b578a3e 0xb6c30487c1050e 0x2bb434682ff17e6) (w 0xe442b387470c26 0x12f420d841f0abe 0x1e9c3e287cd0976 0x279c36486bf0cfe))) (q (q (w 0xed422d89830e22 0x1e1c477872495db 0x5540a4815d0ece 0x2bb45c3c8b716df) (w 0xd341a98319079e 0x146c2e385cf16ae 0xed43e187cf0a32 0x2bb63ea85f10fb6)) (q (w 0x2d5e17f82810ba9 0x2fc62ed85670b1a 0x19d43638711097a 0x7ac2a9835b0d36) (w 0x147c299853b0a7a 0x35c1108c009833 0x117c2be85450bc2 0x260c511869b137e)))) (q (q (q (w 0x1f143e686c70d92 0x924133469b876a 0x2fcc17e84010afa 0x19fc4d486f305fe) (w 0x272c35f86bb0cae 0x10542ad83910ace 0x1a6c25d84bd0836 0xc6c45b8c19099e)) (q (w 0x1f143e683870712 0x1f543ed851f076a 0x12f42af8bf084cf 0x260c33f86c90e22) (w 0x116c5c386bf13ce 0x1f545768267069a 0xed42f887db0f86 0x2e42133c6ed09da))) (q (q (w 0xb0c0e482210aa6 0xb2416887c1058a 0x2d341ad85450bc2 0xc2c012841b082a) (w 0x26fc22d845f01ae 0x1b244d789831446 0x1f345c384bd0d8e 0x1f6c3ea87a70f8a)) (q (w 0x9628f84ed076a 0x279c3648b6f0979 0x941a6838308b6 0x99c376838f076a) (w 0x1f1c45f85f10f86 0x11343e587c90d12 0xf1c5a140258fae 0x3d43c34267917e))))) (q (q (q (q (w 0xebc1fc8473024e 0x15161ab8c148617 0x8845f2827f1719 0x2242bb857d0b1a) (w 0x107c3a3830b0802 0x18ec4d78a23168e 0xc6c36986c70cfe 0xd5c1c48035070e)) (q (w 0x2f7c5018b5c8617 0x12f42af856717da 0x151426784ff0616 0xe1c5c38323182e) (w 0x1f0c3ea87cf06ae 0x1f1c3eb85f10fb6 0x2dac3ed426784ce 0x158417b85e08617))) (q (q (w 0xc2e3ed8b6d0616 0xe9428c88ab16ad 0xdcc2bb83190b1a 0x11cc23783af07c6) (w 0x19fc51189bf0616 0x12f436986c70d92 0x13645c38267071e 0x1bb41ab8545099e)) (q (w 0x17c43ea87c3004a 0x11343eb87cb0f9e 0x99e5ef846e804b 0x104404481271661) (w 0x18ec4c1845b075e 0x1c1c25d86d30d8e 0xd4c01a88e90e8e 0xc9c4ca838b069a)))) (q (q (q (w 0xc7a185c4130f9e 0x261fe83fb0012 0x163c2df855d0bb5 0x156e1da8c04889b) (w 0x308232bc3211731 0xc8c1c3468987d2 0x26fc46e844c8d37 0x1c1e25c86c90d96)) (q (w 0x49a185c30b0c79 0xef43c38ad90112 0x1f3c1d0803f0632 0x160c2f74aed806a) (w 0x2914164827b0822 0xbfc4eb82811606 0x2bb41d688ab0a9a 0x19fc31d8b9f0f86))) (q (q (w 0x12e438386d30fb6 0x18f420988b1067e 0x1f5401287d90f9e 0x1f5c185838f064e) (w 0x103a2c1c7cb0f92 0x2cbe209842f165e 0x2cc62e2856505fd 0x1f0c1d78ad91606)) (q (w 0x260c46e8b9f08b6 0x1b4c36386cb0cfe 0x29c41a68b2f0972 0xc9c185838f0b06) (w 0x1f2401287d90f96 0xc62185c8bf0faa 0x2cbc3834583941a 0x943ec87d70f96)))))) (q (q (q (q (q (w 0xd5c4ca838f064e 0x2472581c7d50616 0x1bc5a14b2f878e 0x12744588953168f) (w 0xd5c4ca87cf165e 0x254c58187da92a7 0x29540e649538616 0xd5c299853b03d6)) (q (w 0xc2e185895309b2 0x1b1c25d8b870f85 0x259a4a9c3b50daa 0x1d9c09e84bb0abe) (w 0x2fb401f8bdf0f0e 0x163c38383990e4a 0x259e1c487d70f9e 0x2c0e1ab8bcb1239))) (q (q (w 0x12743ed89670fa9 0xd5c1c383231606 0x1f5c3e789530f92 0x28543a349538f8e) (w 0xa0452282990f82 0x1d9c45582ff1712 0x2c0c24e84a1074a 0x1c1c3ed87c3170e)) (q (w 0x1f24369867f0f9e 0x1b1c4d789830ab6 0x147c276838f0972 0x254c3ea87c50f4e) (w 0x285c45f87c70fae 0x943ec87cb0616 0xc2e0408076804b 0x1c724a9c58f0bbd)))) (q (q (q (w 0x23b425d4967868a 0x9601286ec91db 0x2cbe10782130c11 0x1c0c2df4b5785fe) (w 0x1c1c2af85630bb6 0x35c09247078b1e 0x15cc1354b5d8f0e 0x2db604b812696d7)) (q (w 0x252236ac3b50da9 0xd341c44b6f848a 0x2cfe58c8b3e970f 0x2cfa5c6c7cf0646) (w 0xd4c5c688e70a32 0x1f0a59fc7cf0b42 0x2cfc45f4b17962e 0x1bec2cd4b3f804a))) (q (q (w 0x2cfc3764b8d8d16 0xdb453c4b3f8fb2 0x1f642f88b3e9723 0x157c5d985da967f) (w 0x260c36487110972 0x1f545c984d513ce 0x16825ccc6ed0fb6 0x2e643e486ed06ae)) (q (w 0x1f2c0128b3f0b72 0xf2420445a1917e 0xa45d844098dda 0x1bb428f84d51733) (w 0x2d865b085c4973f 0x22fc0128b9f0b41 0x2ece01a83888b43 0x2f2e12783d91719))))) (q (q (q (q (w 0x1612580c3c91601 0x2f2c2ed4be58b46 0x3e42394bcb8bc2 0x102450b4bf18796) (w 0x942d088bf0b72 0x234a012cb3f0f96 0x16345dc440986a6 0x234e1a983868b43)) (q (w 0x1b4a59fc3c90819 0xd644ca4bb991ae 0xa3c5b0826c9803 0x23443c380b10f7e) (w 0x2d861938ad90112 0x9ea602c2d10bbd 0xdb45434c15929e 0x26bc4c1855a950f))) (q (q (w 0x16222adc4bb0d8e 0x22fa2d0c2c30b42 0x17825c9c9831726 0x8842be4c178abe) (w 0x307e11085869833 0x23c5e388d10f81 0x2bec0718af2978f 0x107425f4c2181ae)) (q (w 0x11ae1c2846a984b 0x1bb2613c31b145d 0x1f2423a8c299606 0x1f6c3e5802508f6) (w 0x30b623a8b029857 0xf042364c2f804a 0x30ce1e58baa9863 0x2d842f78afd0f81)))) (q (q (q (w 0x1c741f083eb0a56 0x11d43e7833f124e 0x237436986650c76 0xc9c1c687d90d96) (w 0x1efc11d8c2095fb 0x49447c89550f82 0x22ac16482fc96c3 0x15dc2c685ef0f86)) (q (w 0xd1460d84cf0a56 0x2b641d783e10632 0x2d843c3803f015a 0xd4c47480350e8e) (w 0x1f3c4ca863d0716 0x30ac01284750f96 0x1d1a455c3270fae 0xd4c3e78afd11d2))) (q (q (w 0x25b257ec327071a 0x2874090845502be 0xcfc57e8aed008a 0x288c45585f10c7a) (w 0x1b4c363867f0c76 0x9423e87670faa 0x1f2c61587c90f8e 0x171414c87c29157)) (q (w 0x2d8431b88dd0ac6 0x2f9c47487d90e8e 0xfc1a980350f0e 0x1c944ca863d0716) (w 0x22ac25f8aa3071e 0x1f1c19387d50f9e 0x1bb43e58c2b0f92 0x1cc0358ad89157))))))) (q (q (q (q (q (q (w 0x22ae3e388ab12db 0x2bec03e816b0231 0x1e1c5b081250e8e 0x22fa50ec035007e) (w 0x104c31e48ab9156 0x1f1c45588bf15db 0x259e4b385009157 0xa2c1158c130e49)) (q (w 0x118c2be8aa30526 0x279c37886cb0c46 0x1ac435589a90cfe 0x1a0434284d10012) (w 0x1f3434689cb0cb6 0x2e2a115c3b50f8a 0xff42be85c50112 0x1b2c4d78a2311ba))) (q (q (w 0x1c7425f84cf0d8e 0x8ac19583950a2a 0x11dc23c87cf0f86 0xd343ea84ed0a3e) (w 0xed41c385f10fb2 0x30ac3eb87c91156 0x30aa311c7cb004a 0x2d7450e465b8be2)) (q (w 0x2250ec035007e 0x9ea004c9cb0d0a 0x1c7452284cf1832 0xcac28a85c50502) (w 0x22432d87d90012 0x26bc51188dd07fa 0xe3c25f86c70d96 0x1f143e687cf0c46)))) (q (q (q (w 0x1f2c012847708f2 0x1f243eb88ab076a 0x1f0a004c7d509da 0x28741c4834d0456) (w 0xe3c1ca87250b2a 0x1bc436584bf1546 0x1ac435589a90c76 0x1f34004831b07f6)) (q (w 0x11e42eb84750f8a 0x9423e876708ee 0x1f5c45583b50f96 0x13b4615851f0f92) (w 0x1abc37a40098faa 0x1bb400488be8457 0x2432d8a168013 0x30bc3e588ab07ee))) (q (q (w 0x16561918be88013 0xc62004c0090dd9 0x2e7c004462386ea 0xff2004c8bf1856) (w 0x39c095465b876a 0x1c940ae87c28257 0x22ae1da83fa8d0b 0x22dc0a488ef0f0d)) (q (w 0x9423e87670f86 0x2434287cb0012 0x2c5a45bc7cb0f92 0x22dc5d6876714ae) (w 0x1f2c01284750012 0x2600487cb0d0a 0x9616180670231 0xb2416887c101da))))) (q (q (q (q (w 0x1d1c21e87c68d0b 0x28a438882990daa 0x1f0c2c786850bbe 0x133420985f50fb2) (w 0x5bc3e78bff0746 0x1a1417d47cb8012 0x2d3c5c982990cea 0xc3c22483390e8e)) (q (w 0x1f6c3e587d70dae 0x13342fa87d90f86 0x5bc3e78bff0746 0x1bb23e5c7c90012) (w 0xce405288b786a6 0x2ffc1d189430712 0x45a50bc0090f9e 0x1f413d802f00e2))) (q (q (w 0x29143a380a1159a 0x5bc3e782810532 0x163c2d94a1d8f86 0x1a345a987c694af) (w 0x1f5c36b832b0876 0x230409280e114ae 0x1e1c50e82fb0cea 0x285c01a803f0d0a)) (q (w 0x1f243e5848108fe 0x1f6c3d387c50f9a 0x104c2fa87d90f86 0x1f3c5ff83a3099a) (w 0x1f5a3e5c00902de 0x30cc3428a1d14ae 0x1f643e187db0f96 0xe8c26684130bea)))) (q (q (q (w 0x240b787cf17fe 0xe1c18d88aa8d0b 0x1c041a989af0f97 0x1f5c2c785c30dda) (w 0x112456687c70dae 0x1e1c0a08747087a 0x1f0c50b803f143a 0x133420985f50fb2)) (q (w 0x5bc3e78bff0746 0x30a43e44a178012 0x1a163ed8685142e 0x250c50bc323117d) (w 0x1c442264a1d8012 0x2ffc1d186d50e02 0x2bca57dc7cf0012 0xa0451482c905a2))) (q (q (w 0x33406a806b00da 0x10943a3807d0022 0x163c32b87c715f6 0x2bce3e4800902de) (w 0x3b457ec2410585 0xb2416887c1162f 0x19d4388859696a7 0x1f5c5a986ed1726)) (q (w 0x1e9c3e287cd15e6 0x17d43ec87d50f86 0x29419584c108ea 0x1a1424b87c90952) (w 0x1702579c7db0012 0xd34286845b0e0a 0xed450b83870696 0x1f1c2c487d70b1e)))))) (q (q (q (q (q (w 0x1bc0368281129e 0x4406680d50146 0x1e1c0a0874700fa 0x1f245798a1d007e) (w 0x12a424b84c1014a 0x1f0c3ec868508ea 0x2ffc1d1816f0bea 0xd2e3ed87cf0012)) (q (w 0x1a1604783b511d5 0x1002382c0ab0259 0x27ba50ec45b13d2 0x22dc4ca49ef8642) (w 0x2ffc1d18a83116f 0x136a579c0090f9e 0xc3c38e838706a6 0xa0450a8a4496bb))) (q (q (w 0x1f0c5fb82ff0f82 0x134428a8b84948b 0x15dc2aa85bf089a 0x26bc37889bf0e02) (w 0x2d7418d88ab0d56 0x13b42c7856f06b6 0xa64488444d876a 0x1134566874702ae)) (q (w 0x104c45f8af30f8e 0x2ffc1d187c50f9a 0x163c3ea87c30f9e 0x244600485f50fb2) (w 0x116c35f867f1489 0x2ffc1d18387069a 0x264c3ea87cf0012 0xb442cb4a458f92)))) (q (q (q (w 0x2aac33f87110f82 0x116c3c386bf1306 0xe1c522834d028a 0x10943a388bf0646) (w 0x195c3e383b515f6 0x11d425480a50656 0x1f143e68911099a 0x1f3c5ff83a30f4e)) (q (w 0x1f0c4c987d50e4a 0x1f2400485f50fb2 0x2d3c47388be9223 0x2ffc1d183450672) (w 0x2436b830f0f9e 0x1c445a98596948b 0x1f345a78b930cea 0x1f643ea87a70f8a))) (q (q (w 0x133423a832b061e 0x1b5c3e187c9148a 0xd2c3ed89110fae 0x17d43e78bff0746) (w 0x1f5c36b8a170012 0x1f6c004834b1222 0x109431e87c68b2f 0xa642c785c3117e)) (q (w 0x243e185f50fb2 0x35c22c85a08f4f 0x128c5e383af0f82 0x27bc3e386a90dce) (w 0x23743d387d70dae 0x19e4460899b137e 0x1e1c3a386750cee 0x13240b1816d0dfe))))) (q (q (q (q (w 0xe8c3e48597026a 0x1c943ed87cf17fe 0x17d43ec87d50696 0x125c614434b8012) (w 0xad21a5c0090696 0x1b543e34597930e 0x2ffc1d1841315e6 0x1aa600488bf0f9e)) (q (w 0xdb41da8bd31301 0x133431e84b10f8e 0x1c4451188bf0d52 0x121437585df0dda) (w 0x1f3c5ff83a30f92 0x1f0c50187d50ece 0x17d43ec858f0696 0x1362354c7db0012))) (q (q (w 0x260405286d58646 0x2c0c1ab8493070e 0xe8c2b786a90dda 0x2963e7800917fe) (w 0x1bb2354cb29117d 0xd1419c88bf11ce 0x2405287d70dae 0x14fc5c987d28dcf)) (q (w 0x19d433b89bf0bc2 0x12c424284cd163a 0x1f3c5ff83a30f92 0x1b5c18787670fb6) (w 0x1f643ea80a50fae 0x243e18a030bea 0x22a21a5c6e70696 0x1aa458146d78642)))) (q (q (q (w 0x241a585f517fe 0x29637680a50fae 0x2921a5c22104f1 0x1a12004c0090be6) (w 0x23456040a5827e 0xd140dc851c8d53 0x1bae06e845e8dcf 0x154a37fc4d50e39)) (q (w 0x178e2f185b70316 0x1fb238ecc170979 0x27c3a447258aae 0x1e9e0a4815b0f12) (w 0x1f0614c8bb9097d 0x190a3e4c4750bbd 0x77405b83db0496 0xbf408481070352))) (q (q (w 0x1b4c33f863105f6 0x91c51440b7859e 0x17c411687f7048a 0x1f8c4dd8659076a) (w 0xebc1e88b8f061a 0xacc230845f06ba 0x1fa43f088e51306 0x191a116c3310826)) (q (w 0x6a40ee836507b6 0xbf40eec109020e 0x8b433a862b05f6 0x1fa43d487e101ba) (w 0x1e9c4ba422d8662 0x5540a487690f12 0x39c4e843d1826a 0x103a315c15f07b7)))))))) (q (q (q (q (q (q (q (w 0x19d45f94643887a 0x19662458b088c8f 0x16343d3c5890fe5 0xb7424589d68f9b) (w 0x1f4e0e58bc48f9f 0xb2416882c30fb9 0x1f6e14c87f48fb3 0x1d223e6c7cd1451)) (q (w 0x72c1634911814e 0x1fd42f887f693df 0x11ec4bd8bf29407 0x26ec217891092f7) (w 0x14ea488c4b50fea 0x27143f34a1789aa 0x812522c47d090a 0x1efc555c2b50382))) (q (q (w 0x82c06b8af38c22 0x5843b487dd059e 0x25cc03581310fbe 0x122c5014afb8e4e) (w 0x280e25f84bd085e 0x1fdc2b5848b0bc1 0x251c3f385f10fe2 0x5843b487dd059e)) (q (w 0x25cc03581310fbe 0x15ae57d871b0e4e 0x12ec2b5842f0fe9 0x3cc57d86d31406) (w 0x4d407a87e5148a 0x5943a489470fce 0x1ac09881610ed2 0x1f8a2b5c72712e6)))) (q (q (q (w 0x2e24209841f081a 0x1cc3f287dd148a 0x251c3f380f501e6 0x1da40b287490fbe) (w 0x25cc035813102c2 0x2bca2b5c56b0e4e 0x12ec5c486d30416 0x2dc25e4a03859e)) (q (w 0x29141678a03045a 0x1da40ba87e50fba 0x1ea407380f501e6 0x11c06b89730fd2) (w 0x25cc48a84b50ad6 0x145428b890a845b 0x8b611687de9407 0x1f3245dc8bb17e5))) (q (q (w 0x59c3a487d10532 0xb7448a807100e6 0x25cc0738769148a 0x17cc3fb85f50fea) (w 0x1f7c2b587f1042a 0x3d43f2822d0fce 0x1f360ab87de845b 0x39c3b481510fbd)) (q (w 0x1e9a116c56b045a 0x1b42e1858d0b1e 0x4cc3f1842500de 0xa64180867911ba) (w 0x59c3a485f50fea 0x5a439387f1042a 0x17cc3fb82dd026a 0x4bc0b187690fbe))))) (q (q (q (q (w 0x4cc0568973045a 0x1fc2180c973045a 0x18043f2456b8aaa 0x1f9c23a847b0f4f) (w 0x8b4099806f0602 0x11f43d347d192e6 0x58425d876908ea 0xe644d787270d8e)) (q (w 0x107c3f88ac707fe 0x1bc05687490fc6 0x4d40998089013e 0xc043f3822d025e) (w 0x1e9e4b9838b0636 0x16842c68c050fb9 0x16863ef822d0b12 0x1f663ef822d0fb1))) (q (q (w 0x1f642f0853f0fe1 0xe343f283570fde 0x2b1c1fe831b076a 0x26bc4df85a10fe6) (w 0x1f4436386c90fc6 0x12fc037806d015a 0x4bc09a81330112 0xc043f38973045a)) (q (w 0x1f8a2d0c7a7071e 0x27c0568749083e 0x25cc11681330b42 0x1f922d0c3010fce) (w 0x1fcc26d83b506ae 0x1fb41c685890a02 0x143c18d850d0b1a 0x2b1c1fe85c50b86)))) (q (q (q (w 0x1f8c4d788dd0532 0x2b436386cb0e92 0x12fc04f806f00da 0x17c43fa89110fe2) (w 0x1e9c1c785a10fee 0x4bc09a81330112 0x1f9c3ef8973045a 0xa645db422d8602)) (q (w 0x37c3034301885e 0xa4c16c82fa8a1f 0xbec12685de8b43 0x29045f947a785b2) (w 0x10410247d185a2 0x82c10a87bf0e4e 0x24dc16282c905fa 0x1f7c3f886d30cfe))) (q (q (w 0x260c58387dd123e 0xd341ab87e50d8e 0x292a3ecc22d0f12 0x38430149118082) (w 0x12f44c2845c923f 0x12a4252831888bb 0x2bce23e8b88926f 0x2bee165829105f5)) (q (w 0xb1a584c35311a9 0x64258ec2c504a6 0x163c2bb4b298fd6 0x1fb46198b9c969f) (w 0xe1c1ab87ef0ab2 0x11ec24587e50ed2 0x11d419f8339068a 0x9240f082de96a7)))))) (q (q (q (q (q (w 0xbfc17e89030096 0x19fc31d861b0ce2 0x11e423e86d30d1a 0x2a8c1cc821508ee) (w 0xd5c1e887270fca 0x1e243ef80350082 0x1fbc1168927070e 0x2d4c3f885550f7e)) (q (w 0x104c3f487e10fd6 0xcfc19c832b0622 0x51c3ec84b88097 0x1e2402087270732) (w 0x1fc41c389730f7e 0x12c19f84130716 0x15ac3f7404b8672 0x1c9a025c04b03c3))) (q (q (w 0x239c02087f3014a 0x25cc3f687bf0f12 0xd5c3f287f10aae 0x249c0f08035070e) (w 0x112421d87490fc6 0xce419f804b0fce 0x104c3f58311068a 0x29623e8ae08097)) (q (w 0x1612124c0d70569 0xc6216fc3eb07c2 0x135416f856b91a6 0x2a8c23d87d88c37) (w 0x1f8c34287488ce3 0x104c3f58a83159a 0x14c417482c48d0b 0x1da44b387dd01ae)))) (q (q (q (w 0x29142f888f9024a 0x1b4c3ec87f70c76 0x1a143f38aa30ce2 0x155c3f6861b0fe6) (w 0x1e2402584130fd6 0x2ab43f28387045a 0x1fc41c5803503c2 0x1d2456687e68c37)) (q (w 0x1fac30d87cd028e 0x1efa30dc22d0f12 0xe2c30d87270082 0x1fac0f0856b062a) (w 0x72c162456b8096 0x19c6263856a8c37 0x249a342c4d505bd 0x18ec3ee88f9006a))) (q (q (w 0x2a8c3df86d313b6 0xe843f88727028e 0x1fac18c892506ea 0x1e242b5804b0826) (w 0x24ac3ee47cd845a 0x1efc02083ac924b 0x111c3a4492b871a 0x1c1c3ec87f50286)) (q (w 0x1fcc209847b0972 0x1f662ab87ed0d0a 0x81436982c916cd 0x14c41e888f50bde) (w 0x17c44b387df0a56 0x1fb43df87d90fee 0x24ac1c187f10aae 0x1f9c3e6831507d6))))) (q (q (q (q (w 0xe3c02584130ce2 0x1e243f5856b1162 0x22c4581452b845a 0x1f922b5c7eb0ad6) (w 0x14ae0f0856b0a56 0x15ae45583b513d5 0x1b0c4688149091d 0xd3c35c869d012a)) (q (w 0x118c15a835f004e 0x1f743ef80e30ad6 0xed43d480fd05d2 0x279c35886110c76) (w 0xb243fb88ab0d56 0x15ae2b78ab6891f 0x135422785c91761 0xd345b246718d0a))) (q (q (w 0x5ac1f683890232 0xe3c22784530082 0x12fc2f8848f0e4e 0x11dc3fb87691546) (w 0x156c23a847b148a 0x1e2428f87a90fc2 0x279c1da87bf045a 0x22ac4d786c70d56)) (q (w 0x12c25a86710fe6 0x1fb419387e30826 0x14ac18d87f10aae 0x114e1e887de87db) (w 0x85439343ed87da 0xb743df89d711aa 0x1fdc3ef876907a2 0x17c423a849f0fe2)))) (q (q (q (w 0x12d4209844f17da 0x1f94344831906ae 0xf463f5804b07da 0x136448e8b2d1301) (w 0x14ac1e883270806 0x1f94344831906ae 0xf463f5804b07da 0x1fb45d183cb08d1)) (q (w 0xc641e887f10aae 0xfb43f283570d12 0x1ac21e8c04b0fd6 0x1f9401a8145124a) (w 0xe2439383fb13de 0xebc03a80730796 0xc645d0835311aa 0x12c20987eb0d0a))) (q (q (w 0x131c11687890636 0x1efc3ef85f50be6 0x155c3f683270fc6 0x14ac1e887e70fe2) (w 0x1d2414c85c28097 0x11344d78acd0e02 0x1fa43f087eb1156 0x1f7c263831b0826)) (q (w 0x155c3f683270fc6 0x1fcc2c7852b0fe2 0x1fd42f987f70096 0x12e1e887e70bea) (w 0x13040258b030fc9 0x1772025c3d10fce 0xfa453943d18a46 0x81c51e820887db))))))) (q (q (q (q (q (w 0x113e04789f0889b 0x140a025c04b03c1 0x8b43c444698336 0x14ae1688a56891f) (w 0x116a338c0430715 0xfea34ec4bb130a 0x1f3623186c393d2 0x1f6617480ed0231)) (q (w 0x16402e81b71589 0x46c032811e924b 0x25ce0d981a49257 0x26165d184d516f1) (w 0x27c611b85a50b0d 0xc251ec19b0401 0x291608b811903e6 0x265c539c3230631))) (q (q (w 0x2cb60a98764932f 0x11b25a9c49d08d9 0xfa653f831907d2 0x2d76208840d0672) (w 0x7b45b0c25305e9 0x2d9e1688a2896cb 0x30224d0c9a105fd 0x2de6239846f07c6)) (q (w 0xa8c13d4337866e 0x2886510838a970b 0x257c1c54b8b9332 0x2e4e1e2858a92bf) (w 0x26825cfc19f04f9 0x6cc0d049a18512 0x28da5d6c5010a16 0x54417e4bb78a26)))) (q (q (q (w 0x1f40674bc7859e 0x293652682b297a7 0x2a8629d8aa10a65 0x142a5f4c0ad0259) (w 0xcdc1c44bf7864e 0xc9418c4337871a 0x30161938bac97ff 0x15ea604c3570a75)) (q (w 0x8a41344c138452 0x139c60d8874982f 0x257c56c4c1989ca 0x249a4afc32714e2) (w 0x1422201c3e10806 0x266c1344c21864e 0x17b45fd4c298cea 0x30be11085fa9857))) (q (q (w 0x1044206832507d1 0x3d40378132864b 0x2e1e1c78b8687d3 0x9f461ac06d04f1) (w 0x1c0e38185dc986f 0xac261cc06f0b11 0xe6a169c22305a6 0x14ea1cdc6410d42)) (q (w 0xff2350c53506de 0x51c3954c3b812e 0x1df261ec8190f1a 0x30fe405879f01b2) (w 0xb1a620c0971581 0x3d44e84c4381ee 0x1e644e7819093a3 0x311e3cc8190988b))))) (q (q (w 0x642381c7030b81 0x20740c84c49838a 0x161c5a5894e9897 0x27c0798132989b) (w 0x26c62c789b0989f 0x68a476c8ed0b85 0x9c41544c518086 0x1c12138c1af04a2)) (q (w 0x142a629c27f00e2 0x13542814c5589aa 0x316612b82c098af 0x80262dc0730b11) (w 0x142a62ec1b5035e 0xb9c4844c5f8636 0x8240e3844c98c3 0x18c7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231586822),(4,174),(10,515043509127709532471063355532),(18,8117414171977224265882),(20,139104664576106),(37,14564114486),(77,1884267),(82,29319808829438021958082586),(91,58654213782777646285261737994676838426),(129,981870488190722141),(149,720663362091008142),(193,14905419600110310195234),(203,1324114368224616454),(213,1544801200426909752),(225,1342130966025822218),(238,212523165492200682788326650029407069528578917757329434),(240,15704965174),(267,277328793864097631546246447120),(277,3039575),(278,12215115830),(281,1121529913046130869),(292,1414215499172503594),(307,8412701696994047139994),(312,136351858450599),(361,11585118260682304167978),(367,133605831155925),(384,36573585126059736060657689),(389,7859258829188887683222),(390,14794739153262386675778),(399,1468229558448218118),(402,69823878784448976383066262),(411,1026941125120966798),(419,119308287082633),(421,101167352037427),(423,1486246156249423882),(461,277328795487568756363026300994),(465,125359426797777),(475,1522266157846528083),(476,1522279351986061395),(488,14020088509751536091179),(493,87971601817753),(498,134705946779861),(499,12618009843415447429145),(500,120410684514446),(502,8412728729038447386824),(513,1026940026482221198),(516,129206374768782),(517,8412683686993852940441),(550,1053944579131490446),(551,26599578080260235488075790),(553,100062068129825),(558,240188176272891670371462545434),(564,1044962122311000233),(565,8117553796212673691791),(583,12214255646),(590,1139536064883155144),(593,10551929440373620023313),(595,1139536065151606984),(598,1139536064882999453),(599,1666456664415027250),(610,36574286084332234618626073),(613,101167351095319),(616,194620672491619),(617,194621209395299),(619,15705358563),(620,16242229475),(621,16242262243),(634,15033229408),(647,123615100291544634567647238),(654,136355079848104),(661,309521584070535900715809177632),(667,1058470171004756141),(674,138554237534427),(676,13429734148749316948012),(677,13429788191944845393964),(681,138554371571884),(685,156547503123621811077211596800598703620128),(693,124807925784691),(704,1884224),(705,1026938926232305817),(714,136904701657289),(715,1562782060006162458),(717,13724918087124272185396),(718,13724936101522781667380),(719,13724936103172250435636),(720,11806479223652350337056),(727,1135043461982863572),(728,1135043461982863540),(729,36574286084320138514333728),(730,1135041812513849524),(731,1135043461982617780),(745,75264229494205337832972438),(753,1117027413668823244),(764,1751936541212622854),(765,13651153631026661179442),(766,1769950939722104838),(767,14315123789751604543522),(768,120960977617055),(769,1823994135250550790),(770,128652457885712),(771,1842008533760032774),(772,15089887040847405711394),(773,3449143),(774,3481969),(775,1932097572630560800),(776,3547451),(777,37782916774058281973399612),(780,126458200146062),(781,1058449279075868826),(784,3318037),(785,1067478470241165512),(786,3350807),(787,3514649),(788,3547417),(789,10671595673),(790,3416349),(791,3514653),(792,3547421),(793,3121439),(796,37783211921949166198456352),(797,3547423),(798,15503917271),(799,14647165183078376472610),(800,14499591248083033849922),(801,1013428126947156118),(802,217710819360870),(803,15200680102428179562528),(804,3186983),(806,3350823),(809,3350827),(810,1751958534264283146),(811,14497276105),(812,37782510927659966457446429),(813,12618090910408166268950),(814,2892087),(816,1400655222267117600),(818,3547447),(819,1058439931279917086),(820,2810171),(823,3121467),(824,114362498277535),(825,136355885326525),(831,3547457),(832,3187043),(833,247613398103517356855681695750),(834,1094503917571219669),(835,14647165200672710262850),(836,129207314882773),(837,14942313105852063088706),(838,15052993570294320398402),(839,262473514573386303199385239579),(841,15436562490),(843,3187019),(844,3285347),(845,127007553306825),(846,29319845736440270149992480),(848,129207784546474),(850,282280555275775397087943393346),(852,16926990841650492131713038),(854,1544788004676763680),(855,3514711),(859,2842945),(860,3911052058432072925190),(862,3514715),(865,1562797455048327238),(866,3579060201952221806617),(870,133603012305049),(871,37782916796576829731733536),(872,309521584070549411513952895005),(874,133056142319815),(875,1094495120471548105),(876,11585118278274758623261),(879,3383655),(880,14610325769466728251436),(883,136355079987377),(884,11806208973589243494429),(885,12765561280206010277917),(886,1917102),(887,3121523),(888,3416435),(889,3449203),(895,74962366992199753001402566),(897,37783396497499936803749944),(898,100616052662426),(899,37783396492999085485949016),(902,20106703344301110340738612848971055138),(903,1053945129088696474),(905,134156727894227),(906,128657021952174),(910,940940819941210074808477777952),(914,126456051933238),(979,114859759342597481028821024),(992,299610809205174961963494801433),(996,1711489362825216060),(997,103370832332375810365915223),(998,27506309415048039130251290),(999,37782510927659965920575517),(1000,37781330205425513064038426),(1001,1094503914618085530),(1004,9335043396030130528404),(1005,9150404751430072582169),(1108,1094495120471548102),(1109,12618090910408166268998),(1110,126453434597392),(1111,126453434687504),(1112,125359158403281),(1113,9335156016812172951617),(1114,13557637262),(1115,1040449725382893742),(1116,133605160050889),(1117,309517654212968340240143351840),(1118,12987016787981636935697),(1119,1884334),(1120,3383583),(1121,2629919),(1122,1445673074652561430),(1123,118761685926041),(1124,8264979067335235330075),(1125,9150621011629736509529),(1126,11437373169657520209951),(1127,1117015863091658841),(1128,10551947470165694996502),(1129,129206576586950),(1130,112713499271313),(1131,1950094376537817120),(1132,1292568830941724704),(1133,1117019166458708057),(1134,3449209),(1135,36573843362462369216593952),(1136,16643981415),(1137,9150593986187708997784),(1138,3383611),(1139,1094503917638443206),(1140,1026940026482163865),(1141,26599578134303431016497166),(1142,36574286124867380446691360),(1143,87421711687822),(1144,36574286124865180886564896),(1145,136354877866097),(1146,12986944725439260139551),(1147,126454441320478),(1148,10551947470165694996494),(1149,8486484160886587252763),(1150,133605831098519),(1151,2892091),(1152,2892063),(1153,86441775180659589822799886),(1154,1035907085978312785),(1155,711647912471961630),(1156,12617998506),(1157,20771479616325677961960456857401491490),(1158,1035927981598785678),(1159,1026944424931451089),(1160,1058448728581857425),(1161,8486326530506415726742),(1162,10738720910),(1163,15436873824),(1164,100615380738099),(1165,126458199416918),(1166,129207382008018),(1167,122407096840658888262115334),(1168,16644882552),(1169,1094495670428688586),(1170,62871485144761566481203340),(1171,1026940026280788110),(1172,125358554357905),(1173,990895282853224588),(1174,1058448728514674830),(1175,8523418188582915293334),(1176,8966158066798841749654),(1177,1049439330438029478),(1178,87971601817742),(1179,1026944424931295389),(1180,13557153863),(1181,1008885485730537503),(1182,86441553801713007995387935),(1183,708131022280062442320593084447),(1184,702623118883528763),(1185,123708346867854),(1186,36573216146123571549315086),(1187,1013397337400287374),(1188,34458075451054643992690728),(1189,11437526296992653131814),(1190,11806479192865622130736),(1191,1135043461982617785),(1192,14020088512500382261301),(1193,14020088512500852293692),(1194,10551974489564368805902),(1195,2629947),(1196,309514328670813196232205615135),(1197,725165861937872960),(1198,914316493377454108),(1199,1040456872677785742),(1200,1044962122311065775),(1201,1139547611231568050),(1202,19647258394216945615552526),(1203,9150625517433354133702),(1204,1139513522008596634),(1205,968361891486441614),(1206,15503909019),(1207,96218006151322),(1208,5940563246797531381790),(1209,128108541165735),(1210,87971601817750),(1211,3514721),(1212,2892097),(1213,309514329630138468605683433504),(1214,1292586425543950368),(1215,3121473),(1216,1135036313882042570),(1217,3383643),(1218,9298253517067185127626),(1219,2842939),(1220,3416379),(1221,2580767),(1222,3121499),(1223,8265136760946588352608),(1224,29319845686888028388589600),(1225,11678122033),(1226,127008023118026),(1227,76473081513328474905436314),(1228,111063963394207),(1229,3383607),(1230,986391685037965471),(1231,2629943),(1232,19647073926779507122053142),(1233,1414228693312036890),(1234,2810167),(1235,1292563883072208918),(1236,3449175),(1237,2810143),(1238,26599578080260235488083990),(1239,3383639),(1240,37783396492986989851140125),(1241,2547999),(1242,1292563332980850710),(1243,1117010367546572857),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,2892119),(1247,3416445),(1248,3514655),(1249,1117015865104793657),(1250,123707272953910),(1251,96768768688287),(1252,963869287847886934),(1253,14315123807345938333762),(1254,1135006073687965820),(1255,103366643802285),(1256,120407261962393),(1257,102815075917977),(1258,133606032556210),(1259,29319845722916825407553568),(1260,120411020517526),(1261,1062978718233223343),(1262,96217939001494),(1263,2580791),(1264,18136064257745605194104854),(1265,1094504467595583658),(1266,1139534415481421978),(1267,3416411),(1268,2842967),(1269,1544785255830536218),(1270,1094503917571162290),(1271,1058448728716075162),(1272,1121529913046163637),(1273,128653464576030),(1274,15704768542),(1275,1044962120432017583),(1276,1040432130981970062),(1277,8929260079443331440723),(1278,1134992872366907451),(1279,8486340029205837258813),(1280,8929061886975671803965),(1281,20771641885508748347590385332159676450),(1282,9298212941231439749181),(1283,19647110820264355939139598),(1284,8265123215508995563547),(1285,16309330130),(1286,14430150809),(1287,1917031),(1288,8486340030308973068315),(1289,102816686727318),(1290,102816686727321),(1291,1094503917571096746),(1292,9298167939323382202461),(1293,129206173802669),(1294,27808651550416138681237526),(1295,3039547),(1296,1053962173196845198),(1297,3383667),(1298,3039553),(1299,136351858475181),(1300,37783211921949166198521888),(1301,37783211921949165929889821),(1302,3039543),(1303,13288718417),(1304,102816753819802),(1305,19647258443769736931311642),(1306,1950094376806252576),(1307,247607957051759260403119505414),(1308,9298275992726473170974),(1309,18136064257745605462638614),(1310,1040428282691272873),(1311,1116976274834137143),(1312,1445688469694529562),(1313,19647258443769736394440730),(1314,66498447071048940483936400),(1315,129207314727054),(1316,96216797241383),(1317,1058448728581857422),(1318,18136064262251954405949466),(1319,711635265403674654),(1320,13651108582383788974135),(1321,9335079442422691348680),(1322,120410953302203),(1323,309521584070535900715876286496),(1324,120960977617083),(1325,103915594293390),(1326,96218677321870),(1327,11585073225236054728730),(1328,1396207697464320022),(1329,14020088508102268911676),(1330,1116927895785627673),(1331,8412728725739308417174),(1332,118761685852310),(1333,123709488177302),(1334,1117027410178801816),(1335,1094495120404332698),(1336,127008023068814),(1337,1040456872476901575),(1338,1058469622188753101),(1339,702630265642000443),(1340,1026942225639637192),(1341,114362766712991),(1342,118211594494102),(1343,120410617782426),(1344,99517681959056),(1345,1026944424662982860),(1346,1116994424494465176),(1347,1026942225236975816),(1348,1026944424931451080),(1349,13872496542762007986201),(1350,102815746965555),(1351,1013431422864801934),(1352,16710893632),(1353,1693488158186733624),(1354,8560329705972183711912),(1355,2271899778577775247328590166507564),(1356,1035928531555958934),(1357,1855551773201891388),(1358,1094477526070509718),(1359,1094477526070542490),(1360,1058470170803519662),(1361,12987016787981636993041),(1362,1094495120471548054),(1363,133605831188693),(1364,1094498968963555482),(1365,94907170881870340119027738),(1366,129207314809030),(1367,1292586425544015904),(1368,29319845722898681519357974),(1369,10551929440923711389721),(1370,1094498968359362743),(1371,133056142303399),(1372,101167352160406),(1373,2842911),(1374,1418651476888338446),(1375,1292566082363932698),(1376,16926990841650492131688462),(1377,11806479192865420607517),(1378,109412682498185),(1379,29319698144468883111936022),(1380,27808651491856696322809878),(1381,1139539913509396685),(1382,1026944424662892697),(1383,134702725243050),(1384,29319698112917294823981078),(1385,29319698112917294823981070),(1386,10551803340134145040406),(1387,2271899778577775247328590166507581),(1388,127008023134358),(1389,12765709902292852490266),(1390,1139544310481829994),(1391,1013413832088191132),(1392,29319845736440270149648410),(1393,139103993348301),(1394,716156463458951310),(1395,87421443293329),(1396,120410281746574),(1397,1099011914909311159),(1398,15503908953),(1399,102815008792721),(1400,1035945575999684808),(1401,29319808829428677921341469),(1402,1292563883072307222),(1403,26599578080272879938953242),(1404,1711502556964552764),(1405,11806208973589042167833),(1406,133603280773274),(1407,129207382007962),(1408,133605160050871),(1409,15772385499),(1410,118761685926067),(1411,12765561280205473407007),(1412,129206375014545),(1413,13556654151),(1414,1693455172837998696),(1415,8302025743848535433361),(1416,1896081970556502072),(1417,1589788262728417294),(1418,1562802403186180128),(1419,133603280773277),(1420,1094500067938238664),(1421,10551929453568162258970),(1422,102816485294234),(1423,2515308503280075497729613917339700),(1424,824256049930616982),(1425,29319845722928921511723030),(1426,116010826260658),(1427,76171477315282266889027794),(1428,819754099772031030),(1429,1044962122311065769),(1430,5829873742162616893457),(1431,123616834470152191827386402),(1432,931027628072796158036596424736),(1433,73752592536779443454320793),(1434,1589803657770450970),(1435,11585118263981107462186),(1436,1697892797673570336),(1437,1058469622188777682),(1438,1058470720290775182),(1439,133605160050838),(1440,1585381974309797920),(1441,127008090284242),(1442,1418702609883824188),(1443,127008090284183),(1444,86441553801710807428620317),(1445,133605831123122),(1446,262473514573386303199385239562),(1447,13651153631026661310546),(1448,1292583126337929242),(1449,9335079442422691332250),(1450,1012672734756945604285477224482),(1451,8296297843674519892463142905856032),(1452,4612172457219889520669),(1453,1878069771875745852),(1454,8412701704141543784598),(1455,134156727500883),(1456,1135011021960085660),(1457,127000640020519),(1458,1135011021960126620),(1459,37783211921949166131413024),(1460,133603012305055),(1461,93696068076206599713513494),(1462,10551929453568162258958),(1463,34458075464566542386429992),(1464,1540340479806816278),(1465,299616249518986732073845473305),(1466,13872496542763753250872),(1467,1292568831210225696),(1468,8412701700842472407194),(1469,12618482751613226860566),(1470,1135036313882026188),(1471,118761685434451),(1472,12765709898993713274909),(1473,3039579),(1474,1121496924475826326),(1475,9530122315),(1476,29319845722916825340444701),(1477,8634058120078233428110),(1478,2434178864865468816033824912195636),(1479,972895731106177177),(1480,1026942225639629000),(1481,1094498968963571890),(1482,11806353092076122865689),(1483,118761685827735),(1484,139104530219114),(1485,111838699131638170830815282),(1486,1089999768255258822),(1487,1040432681274695830),(1488,623996742166823858302160109778),(1489,1094504467595583690),(1490,1040450275608436886),(1491,1139544311555875029),(1492,1139544311555596466),(1493,120960977617053),(1494,1040455772025569454),(1495,222108463186019),(1496,16376553698),(1497,13960298511),(1498,1445708812874612768),(1499,20106703344301109676547727708534161414),(1500,1589806406348177440),(1501,1819510327235371014),(1502,127008761258150),(1503,76473524203656097062863002),(1504,1135043461982617789),(1505,29319845686869884500394006),(1506,133603213525146),(1507,11806208973588706598929),(1508,1139544311555645621),(1509,517249969341432039186687935647780430217282),(1510,101167351947414),(1511,96718677800186443045756969),(1512,113643491678320666631143473),(1513,7969822190145430036630),(1514,118761685917897),(1515,127008090284233),(1516,1094477526137757862),(1517,972878685320454280),(1518,1441253589946695712),(1519,1026942225773822109),(1520,262473513392650549699564290058),(1521,37782916796570231252451357),(1522,1121529913046376658),(1523,1121521666105204940),(1524,118208238706842),(1525,1121521666105114777),(1526,14765744330),(1527,11806479192865622130720),(1528,133605361270971),(1529,11806479192865622065184),(1530,29319698144468883111927833),(1531,127008761372838),(1532,102816619479190),(1533,1135041812513849533),(1534,65288783422205408773849233),(1535,8523422700980582056135),(1536,8634116677871190278348),(1537,133605831172274),(1538,1040455773166420142),(1539,960671696029296940649682370594),(1540,129207784661162),(1541,1094478076094898330),(1542,1121529911972421813),(1543,282282369181081190045405478946),(1544,87421711761553),(1545,13651113095329265180727),(1546,76171477324280667164786838),(1547,11437499272096421175334),(1548,15369691238),(1549,127558852821207),(1550,986376289995956369),(1551,134156727894067),(1552,127558852731046),(1553,14765744333),(1554,12987052816778589241376),(1555,9530122311),(1556,1445686270402904102),(1557,1103514964445528253),(1558,15772377181),(1559,13651396827605965365330),(1560,120960977641626),(1561,133605428519069),(1562,101167352037527),(1563,12349530278),(1564,134156727500951),(1565,12617969311018801094687),(1566,1008893187613786145),(1567,837756402579406875),(1568,26296202859679909463449614),(1569,986391134678106271),(1570,56826413414915290053197854),(1571,810742502202261534),(1572,8412557569709665771688),(1573,98967590600768),(1574,9298276039463032791218),(1575,102815008759950),(1576,1035920284480430223),(1577,824250002012627094),(1578,1094503917571063974),(1579,1094503917638443174),(1580,842274847292014762),(1581,134156727500955),(1582,101716571013289),(1583,127008760971335),(1584,139100771688618),(1585,837765749569536142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457481,get4 s2457481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c632c54f0a69 0x71452d82c498cf 0x31661288c5898d3 0x31ae23d847d0f05) (w 0x292636c1670261 0x39c5f440a581ba 0x2fa60798be898df 0xc62638c1af040d)) (q (w 0x122c4304c73877a 0xb0a635cc6b0ee6 0x1ab432d4c7580da 0x31de0e5853a8d5b) (w 0x12c25afc58d16bd 0x286263cc30f0622 0x1d41614a1998d6 0x2bf263dc0f908e6))) (q (q (w 0x30a417c4c5b98b6 0xea41d583189853 0x6140e88c5c98fb 0x320600880cc98ff) (w 0x1e1a641c0f108d9 0xd1428e4c85838e 0x322623d8792990f 0x1e7c2ab8ad90f35)) (q (w 0xd1419c88e69917 0x311c0cd8aa0991b 0x16142c585a50482 0x66c3c34c8f89aa) (w 0x1694623851b0a06 0x1c4e26a871309aa 0x7ac5d183531631 0x1c4e19187990e26)))) (q (q (q (w 0x1e6438986a11631 0x140a389c32309aa 0x323c62387878a36 0xc641a98ba30aa2) (w 0x1c4c2c285a30b4a 0x1c4e19184d50f32 0x117c20b84210d1d 0x26bc4c183fb08b6)) (q (w 0x1d9424285db0e22 0xf2c0398793023a 0xebc3c887970f1e 0x2ec42c685b704be) (w 0x15343d28b2700d2 0x2e8c29e837906fa 0x1e6418a835b06a6 0x105e3d184d50a3e))) (q (q (w 0x7dc0fa811d0ec9 0x1e9429e855316b2 0x1a3e28e8a94823b 0x81a3cbc185038e) (w 0x7340cd85030372 0x4744f18797188e 0x90411f80710f16 0x1e4c4c2834d070a)) (q (w 0x24742d583f30b4e 0x2a9c5a583c30b0a 0xc8c38984170632 0xc6c26a8799064e) (w 0x105e6428c46823b 0x9f2262c4250989 0xc3c4c247138b9e 0x2ec2553c5a90a3a))))) (q (q (q (q (w 0x2a9c5d84b198b4a 0x7ac2978c471632 0x239c26a850b0366 0x25c408c4aa7823a) (w 0x37423a847b0eca 0x17024b8c46308b6 0x25c435d88dd149e 0x1e4c3c884c50e8a)) (q (w 0x199c1e583c900e6 0xebc037827b0f12 0x9842d48b270f4a 0x16ac12a825f04b6) (w 0x2c645d887a30b1a 0x239c28684d50f32 0x2a9c5d1834d023a 0x135428581b3082e))) (q (q (w 0x1bfa12ac11d11ce 0xc62130c3110b46 0x153c1308b270a32 0x1d411c8585188e) (w 0x239c28581b30f32 0x9543508535023a 0x153c2db426189aa 0x16a42a94417988e)) (q (w 0xc6428c84170316 0x1a8413085871696 0x142c0d982550a6a 0x1e6426a811d11ce) (w 0x9561ab8388823b 0x9861d380410711 0xbc6178818b05e5 0x1472179c3b51439)))) (q (q (q (w 0x10943aa44178682 0x107c4374519883a 0x1d422a7c5190ec2 0x314a333c83f085e) (w 0x199c42646ff8156 0x107c3ad454f8a9e 0x107c436466790d2 0x135c2c549718ebe)) (q (w 0x314e1a18012954f 0x15f2642c11d0f41 0x8ae1da865b0456 0x323e0dc81b3040d) (w 0x324618783591169 0x324e23a846d1431 0x1e5264ac6530d3d 0x24ee49d872302ba))) (q (q (w 0x35264bc1cb159d 0x5544c84c99810a 0x10ec1f64c9b859e 0xc3c18a845087db) (w 0x11461f78c2a8877 0x2f5249dc93b1879 0x282c5934bd5867e 0x1a9618386a49417)) (q (w 0x2fd2593c4e31719 0xc145a64b8d883e 0x1f3e0aa87ce969b 0x280a485c4e11215) (w 0x137c3864a0389be 0x2fd621f86568e1b 0xc02615c24118b5 0x10c5c5430182b6)))))) (q (q (q (q (q (w 0x2de06e80b69717 0x30f600086170075 0x161a62dc46706b1 0x98264ecb4b0b6e) (w 0x163c0d54c9f86ae 0x11d423641ab9156 0x328e1ab83369943 0x7424b9c4fd12e5)) (q (w 0x213a0e8c52f03d6 0x2f8e3b8883f17c6 0x9fa652c0e70e09 0xca2653c0ab047e) (w 0x32a65c58c919922 0xe2418d834d0f99 0x32b60a7876c9957 0x32be2818bbd0a39))) (q (q (w 0x254a658c03d1229 0x843014cb3931a 0x32de020838a996b 0x254a4a3c03d128d) (w 0x1a842a94cb985ae 0x22140c84cbb8a6a 0x27740558bcc997b 0x196c41f4bcd8156)) (q (w 0x163c4274cbf90a2 0x72c4844cc19096 0x2e044c685de9987 0x331611e8c4c931b) (w 0x2a0a663c3b50aed 0x13940c84cc98952 0x8be11781909997 0x3336450858f1139)))) (q (q (q (w 0x333e3bf848510b9 0x181a668c58f0fe9 0xb94117408b8116 0x29e2669c2c7058a) (w 0x29e620684110672 0x80266ac06b058d 0x7c429a4cd783da 0x2bc13d4cd99976)) (q (w 0x33760cf827899b7 0x254a66fc3af1941 0x2d7c2ef46ef8dde 0x4743ce4b5f88be) (w 0x8a41354ce18f42 0x316462e8cca99c7 0x339e17182c299cb 0x33a607180d90ee5))) (q (q (w 0x33ae0c981c10401 0x33b604b808d0ea1 0x33be06e80e30ec9 0x1d2c3c5808f0ff9) (w 0x1d2404787e299e3 0x50c3994cf399da 0x21940c84cf5827e 0x33e643a819099ef)) (q (w 0x22a25aec3c516b9 0x162219dc33b068a 0xcec18c83ef00da 0xf142368a7f16ba) (w 0x17cc2fa85ae8677 0x16be04b826c868b 0x319267dc0971369 0x172c5754c658392))))) (q (q (q (q (w 0x172c2c44aeb998a 0x33f61f5894e998b 0xbea66bccd719c9 0x177267fc2890282) (w 0x1b742c686090a8e 0x134e26784d30b0e 0xac415980230385 0x8fc61c827a9a03)) (q (w 0x30e60368c389a07 0x304a1bec37d0aa5 0x11642ef4c13876a 0x1bc44df82b30af6) (w 0x19bc680457b9312 0x15542b0820f0bba 0x13c0094d0585a2 0x5043cd4d078686))) (q (q (w 0x12144c64d098eb2 0x8f42c4498d85ba 0x343603a8b049a17 0x1182542c18b1509) (w 0x1ec05e45978b2e 0x7dc0f8805c80f7 0x21342a787c0817b 0x303a3e0c751107e)) (q (w 0x1ff22ccc58f0b32 0x303e16482d11986 0x20f25cac2991729 0xb645aa4d0f86ae) (w 0x1e44658872e96ab 0x344609a814902ba 0x4b2689c5571091 0x7d44844d1598ea)))) (q (q (q (w 0x345e0e585351976 0x34443e34d198f8e 0x1a3268ecbf31a37 0x170268fc489090e) (w 0x15742a38609052e 0x15ec46e85dd044e 0xb4433b8679137e 0x67c61b42278b1e)) (q (w 0x253414089b70af7 0x151441e82271a43 0x211426787af1082 0x134436e88470bae) (w 0x1ff42fa884d1a26 0x163460f42279092 0x15742a385c11a02 0x19e446e867511ca))) (q (q (w 0x74c0e08cba8a8f 0x151a60fcd010562 0x90c2ee84d3052e 0x8842c38c9d0b1a) (w 0x19dc47289bf183e 0xb442eb84cf0cea 0x151e61a8b9e89a7 0x17d46898d211089)) (q (w 0x89c269884a9a43 0x194c42387af1082 0x212468984d10dba 0x1ff469085f5109a) (w 0x175c2678d190f8e 0x11ec41e4227908e 0x133c2b885450bbe 0x66c4e444d38bae))))))) (q (q (q (q (q (q (w 0x169418c85030a6e 0x212c2c38b4b0b8e 0x307c2ca822109a6 0x211426788430f8e) (w 0x1b7432988470bae 0x26fc2fb8d1309a2 0x175c33a867711ca 0x3474269c2d1107e)) (q (w 0x89e3fe8227107e 0x211c2eb84cf1a2d 0x1e42113c7c7044e 0x56c0a4875113a6) (w 0x2f444a84571826a 0x84c59785990526 0x17d4424884d041e 0x1b743d7884109a6))) (q (q (w 0x26fc1138d1309a2 0x134e33c88dd0cee 0x134c2e3cd190ff9 0x134e42385d7099e) (w 0xbec12682451a09 0x212459787c71a22 0x1ebc42085f5107e 0x1f8a126c2d10ca6)) (q (w 0xb4c28182211266 0x2724308819b183e 0x17040e081c70e16 0x133c29e85690a6a) (w 0x194c42385d7108a 0x1f1c68984d10dba 0x1f8a3a8c2431092 0x18444b08c1f0446)))) (q (q (q (w 0x2544381871b0a1a 0x2cbc2cc82930ea2 0x21044248bcf041e 0x175c42284cf0f5e) (w 0x21341688653108e 0x1b7411384d3049a 0x171c3e38d1309a2 0x89e42385d7099e)) (q (w 0x89e11385551091 0xb0a05ac0b50861 0x10c6076824d846a 0x67c65781bd0a8d) (w 0x211426784d392c2 0x1a2a2ccc5f11a26 0x12f4213842b06ce 0x65a2e3c55f097e))) (q (q (w 0x305c0038d0102fe 0x23944cd8ce30452 0x212c4598bb082ff 0x26dc3f184cf02fe) (w 0x89c42785f10b32 0x1b74329864d108e 0xbfc33a8d1309a2 0x34442f88599136e)) (q (w 0x89c42785f3107e 0x109c60b859c8ea3 0x32bc2e285c10326 0xb2c30481a70a2e) (w 0x266c46e8751059a 0x210417f86750cf2 0x212442284cf0f5e 0x17cc41f8d11109a))))) (q (q (q (q (w 0x17c42cc89b70fc6 0x1be436e8227109e 0x1a6668984d10d32 0x252c1358007032d) (w 0x88c17d86751336 0x1a641098b2f0596 0x210426886dd0c9a 0x21344248d130f5e)) (q (w 0x1f8c2f9883f1a22 0x213c2f88599136e 0x1ff44248555044e 0x17a448445998f8e) (w 0x133c34cc1cb0a6a 0x16643e38227109e 0x89e4248555108e 0x16662818c8f195d))) (q (q (w 0x1822113c2271029 0x1f1a142c28d050a 0x2ec4660428d8af6 0x173c61a46f98b1a) (w 0x2584389c19f0e26 0x211a3a8c557108a 0x134c48d48b38aaa 0x25ec68747518ea2)) (q (w 0x246e29e855f0a66 0x178423d85451079 0x26fc42787fd1236 0x345c60782fd0cee) (w 0x20fc68885f1109e 0xb4a48dc8b30bea 0xf5c48585350382 0x170c28a85170a7a)))) (q (q (q (w 0x1be42e085dd0bbe 0x19e447289bf11ba 0x1ff417c86750cee 0x1ebc4158d17181e) (w 0x175c48d884d0fc6 0x5fc2ce46f99166 0x17bc2a582c90302 0x16341ee847506ce)) (q (w 0x192c32886e30df6 0x157c2e385c1097a 0xf7629e85570aba 0x14f429a81cb0ffa) (w 0x237433a88411056 0xbfc33e89770cf2 0x213c2f9883f1a22 0x5fc4254651908e))) (q (q (w 0x1a345d8864d0ca6 0xe441ca858d084e 0x20ac2b685c10b8a 0x8845a5464d9082) (w 0x30a4459c3191096 0x14040c98323182e 0x210c326850d0a06 0x2c1a326c8451336)) (q (w 0xe243c8883d069a 0x1cbc02088ef04aa 0x17141c78399096e 0x22cc13449338ada) (w 0x14040c98323182e 0x1dc4499850d0a06 0x266c421864d059e 0x19e446e86751306)))))) (q (q (q (q (q (w 0x344417f867b0c1a 0x19362ab8845108e 0x2b8c32686990ff9 0x194442385f3107e) (w 0x26dc37c8555109e 0x1d443f1891b109a 0x3c457f464d902a 0x193632687c681e3)) (q (w 0x176448e83af0aed 0x25ec25e883d08ea 0x19f44bb82270abe 0x2c0c41e45d997e6) (w 0x17642f0847508f6 0xb445f98677137e 0x19464258a230ffa 0x2fe434cc06b13dd))) (q (q (w 0x344432846f98476 0x23745ba85dc8ca3 0x19dc33c8751937e 0x9e414088b385f2) (w 0x213466085790442 0xb44328883f0bea 0x67c5118227109e 0x1ff44258557108a)) (q (w 0xa6c14f8cca8ca3 0x76c158822104f2 0x152a0e9c1d3059a 0x171c25e86e306ce) (w 0xa042a3454b8abe 0x1b4c33f854785fe 0x157c3e081d30a96 0x1be43fe88411056)))) (q (q (q (w 0x67c41f8d11109a 0x74e4238557108a 0x15e411080a104fd 0x15b43e084bf0b76) (w 0x3444426819f044e 0x25dc33d860d107e 0x14c41c4454b8cfa 0xe64397804113f2)) (q (w 0x152c2a345c7871e 0x20fc68881d30b8e 0x19442eb85f30be2 0x13540cf884b0df2) (w 0x288c4728557108a 0xf4c50141d3908e 0x1f1a1e9c5dd0b82 0x247441e41d383a6))) (q (q (w 0x26fc2f0847508f6 0x34442ec8bf30cee 0x330442685f5107e 0x8a42be8579075e) (w 0x213c425822705a2 0x34420988f48a8f 0x19f40db806712ee 0xbf4672821f13de)) (q (w 0x7b40448cf301ae 0x49c09283990592 0x1043c8872f1212 0x24b410080350086) (w 0x205468881cb0c9a 0x20f407887708a97 0x3c623a847b0916 0xe641c580410e5d))))) (q (q (q (q (w 0xb2448445c7871e 0x19fc328c2fd0bb3 0x3c42e384bd0da6 0x2054688854b156e) (w 0x19342ab884509aa 0xb2445940f18396 0x33042bc82210582 0x20fc2fa884d136e)) (q (w 0x151c3fe81cb01e2 0x230440a8227109e 0x135442587e31446 0x3c63268557108a) (w 0x151e25f85bb0ad9 0x8242b6c1c1056d 0x104217809d01be 0x1cbc2e286250c0e))) (q (q (w 0xe541cc85630d1a 0x1c2c885470722 0x305c1ee85790326 0x2104415822919c6) (w 0x23944cd82270f5e 0x20fc2eb87c71446 0x1e2f8884d0be6 0xb0417382e31391)) (q (w 0x64c0cd894b0442 0x1c3fe81cb0a96 0x19f446e860d12ee 0x344417f86790cf6) (w 0x17c441f884d136e 0x135442580f10be6 0x266c4608557108a 0x74c3f187c7108e)))) (q (q (q (w 0x177a003c8150c9a 0x19e44df88dd07a6 0xb0416482f90cee 0x15dc2bc8221044a) (w 0x1ebc415884b1982 0x296204ec84f044e 0x155400340f18796 0x155c1468844800f)) (q (w 0xa042fa81d3936e 0x1c33a8815129a 0x346c41f4225909e 0x19d440a8bf3044a) (w 0x1942112c84f000e 0xa363e381cb0ae2 0x9aa1e9c19f0df1 0x88435a83d7016a))) (q (q (w 0x199416086090bb6 0xb6c28b855d0a2a 0x170c37b82c905b2 0x27417c82ff0b82) (w 0x33041e987e3136e 0xa3441f85f5109a 0x21143e384d50396 0x20543d788410aae)) (q (w 0x1c4438086750c9a 0x8943fe884f000e 0xa040e9409d908e 0x20543e38d1105fe) (w 0x17cc41f80070cea 0x1e2aa809d0be2 0xd3423d80e30b2d 0x20fc5be8533107a)))))))) (q (q (q (q (q (q (q (w 0x2762f8884f0bea 0x27405ac4ff1679 0xb445f188ef0f22 0x72c0e387fd0aa6) (w 0x2c2410382050382 0x155c2b388450082 0x854397820b0ac2 0x20fc68885f1109e)) (q (w 0x205400387c70bea 0x8e42c3409d908e 0x1c0c298858d1982 0x213c2fb82d104c2) (w 0x72c3fe884d102a 0x5fc5cc884a83a7 0x20fc68882fb0cea 0xeda0bfc7c70be6))) (q (q (w 0xadc2be842701c6 0x25dc4c486f111ea 0x305c11486630cbe 0x212c11c8ba8844b) (w 0x1dc44778791044a 0x104113817f059e 0x2d42f9883f0f8e 0x1a9c327864903a6)) (q (w 0x90c597863f0bfe 0x1f8c4db87fd1392 0x66c0e081cb038e 0x81c1028193033e) (w 0x159c2b288450082 0x1ebc42085610aae 0x1f1c109820f0416 0x205400382150e5e)))) (q (q (q (w 0x1e04e884d108e 0x81a04ec03d025d 0x155400340b58082 0x5fe23d84bc800f) (w 0xd2a0e9cb5b0ced 0x2122112c19f0502 0x37c2fc4007800e 0xa360cd8786844f)) (q (w 0x18fc37042d989aa 0xede1a985388697 0x29ea1eec0d713b9 0x27c0954517871e) (w 0x178429284608257 0x26fc4f38b5e8a4b 0x152e01a82068a8f 0x28ea2b8c4931845))) (q (q (w 0x81410381c10326 0x5fe1cc817e8b23 0x16ee0c9808913c1 0x24da2e3c0930bf1) (w 0xcc4341460d8022 0xd9400b83df0006 0x48c25d84bd0bbe 0x1c440848107024a)) (q (w 0x239431789c112ee 0x36424582b30cda 0x11ec5e1401785ae 0xd1c065436581c6) (w 0x11f43754347819e 0xf561ea859e87bf 0x167e33a88e514bd 0x15f2312c68109a1))))) (q (q (q (q (w 0x13441eac57907aa 0x17fc30486810dfa 0x193667987908c93 0x193e23d80e30a8d) (w 0x193a328cc4d04f5 0x10ca327c0e31346 0x14e2219c6410d66 0x234233dc1e503e2)) (q (w 0x132c15946838112 0x19d446088e511a2 0x2caa265c0e305fa 0xf642ce46b3837a) (w 0x9e21ecc5c10b8a 0x300a2cec25304ae 0x66461b46b5847e 0x1be614d8c988dc3))) (q (q (w 0x1e0a1a1c3430199 0x222a381c77f0b1e 0x1da2397c09b141e 0x79c17a47878516) (w 0x10023d7c2c3058e 0x223e0c303060e 0xd40c987c7840e 0x84417f47e38416)) (q (w 0x47447b483f850e 0x2c6a08ec9f50f3e 0x177a445c09715ea 0x154429c48b388f6) (w 0x23d60c9892c8aa3 0x216a48dcaaf16d9 0xd45b649338aaa 0x268e1a4801292a3)))) (q (q (q (w 0x227a4dbc0db1561 0x12f425d8399083a 0x28ee28d85089407 0x812558c47b0d59) (w 0x2c1e0e28af58432 0x1f6e51f87db0e91 0x299651f8a650e99 0xfdc67980910e89)) (q (w 0x86c0cc82069657 0xede2a683b6967b 0x2abe5a4847d155d 0x2d2600782a701a1) (w 0x2d6e17382e319ed 0x26da5afc691063d 0x22040c849b788fa 0x1cfc145872696eb))) (q (q (w 0x1d0423d87309733 0x2f8e64487a497a3 0x300e3be82dd1141 0x303e3be80db10b5) (w 0x246e209891b0095 0x137e27184df0b7d 0x16fe41e80970fc9 0x176c2ef836315ad)) (q (w 0x46e016811a8bb7 0x20f645f84d50dd9 0x46a56bc02f022d 0xbac08c411b85da) (w 0xa7c5fe42ed810a 0x5540ae872097fb 0xb941708c46983f 0x1e1e3c387809853)))))) (q (q (q (q (q (w 0x3226594828b1979 0x330611483b50af9 0x340644d847b10b1 0x341617781f3022d) (w 0x64c687c08904d9 0x344e07286029a23 0x1db268cc13d0ed9 0x7940c84d1b88fa)) (q (w 0x4f40a3872083cb 0x347459687229a3b 0x347609e8ad4965b 0x2aba690c1390ee9) (w 0x56c4114aaf827a 0x50c3a64d238eba 0x56c3a24d258292 0x4f43a14d278292))) (q (q (w 0x53c3b24d298286 0x642694cd290e8a 0x21540c84d2b90fa 0x34be39a81909a5b) (w 0x34c6450848b0ef9 0x34ce0a381590e89 0x34cc39181430e3d 0x1d740a7877c9a67)) (q (w 0x2a861ab8aa0829f 0x34d632d89ab11a1 0x34de40880e310c1 0xc9c60c8967081d) (w 0x30644b38b469a73 0x34e25a3c4ed064e 0x139c2804d3989da 0x34f6193840e9a77)))) (q (q (q (w 0x1034208833908a9 0x2ae60508ab888ab 0x1dca0d1c1a3186d 0x140a69fcad511a2) (w 0x6420cec19d0372 0x107c4244d418eee 0xe643be4d438eba 0x199c4234d458e42)) (q (w 0x1d2c20f87fc8ccf 0x1d0c20f87709a8f 0x352e07a87049a93 0xdf262dc36d18b5) (w 0x139c19d41f783ee 0xdf617084308677 0x4aa595c2651655 0x138454b412b82be))) (q (q (w 0xd2e270834a952f 0x161200bc13d002d 0x4f44db4d4d89aa 0x19660aa8658936f) (w 0x1e0a6a7c1eb0321 0x12143b54d5181ba 0x4dc3be4d538ffe 0x1f044154d558f3e)) (q (w 0x355e0fa8cba8f83 0x211e42384250eb5 0x35663bc80dd10ad 0x1ff63fe841d1001) (w 0x356e44d85591125 0x2cb43998d210f29 0x34862ab8cf8965b 0x213e438841d109d))))) (q (q (q (q (w 0x201a6aec47b0975 0x1d726afc8090ab2 0x4dc3ba4d559aaa 0x2d1e5a38d389ac3) (w 0xb5c69cc0d90565 0x2dfe2098b7e9ac7 0x1e7a65cc4851971 0x29442b48f791ee)) (q (w 0x32f420e8cf69acb 0xd45234d679392 0xc6c31d8857024e 0x2b445c686d301c6) (w 0x1cdc482808f117a 0x21143ac879b10ce 0x27ec6b249058aae 0x359645a83ac971b))) (q (q (w 0x2e34565835704aa 0x1b4c31d8125006a 0x1de450887371546 0x155c422879b10ce) (w 0x21aa508c69309b2 0x2e3644f8849083a 0x11323fec7fd101d 0x33a43c94d698326)) (q (w 0x8ec66d4d6b99de 0x51e0a38aa29adb 0x336a6b7c06b18e9 0x155444c4d71847e) (w 0x1de42ab877c9ae7 0x35de2bd80089aeb 0x13be31b84ef1621 0x2bc2c483eb08a9)))) (q (q (q (w 0x2c461e48b01047e 0x21a26bccd73113d 0x349c3c64d7b8aaa 0x5643954d7d9a4a) (w 0x8f44898a9c9aff 0x1ed4419890a9227 0x2a7601e8ae49217 0x17da572c07504fd)) (q (w 0x11f43564d81896a 0x361601e81749b07 0xb0a6c3c03f0265 0x11d45914d898476) (w 0x2c8e239846f075e 0x11d425089ff13ad 0x35fe6bf874c9b17 0x363603e816b0195))) (q (q (w 0x46c08c82eb0321 0x1f40078011095a 0x107420680068237 0x34643c64d8f8826) (w 0x3d407381029a33 0x1a3457d8b569b23 0x2b4446083950cea 0xeec2c44b578246)) (q (w 0x36560b581149b27 0x365e0e5823b058d 0x2b2423c847716ad 0xd341ab885701c6) (w 0x1e6c14c80410c32 0x2840558759120a 0x1ecc39784b50112 0x24162ab88731062))))))) (q (q (q (q (q (q (w 0x260c1c586c71681 0x2d063e684630636 0x27ec5abc23f15b9 0x2d024fdc09b075e) (w 0x51a5a0c619069a 0xd445789031202 0x215c07189fb1682 0xf2c50849018aae)) (q (w 0xcdc23984a10082 0x1e6c480835717da 0x12d4003890513ba 0x1a4c2ab8875103e) (w 0x2cc2482c72f1b2e 0x1b4c365867f11ba 0x159c2b188de9423 0x23a246fca11097e))) (q (q (w 0x1d6426c8d0d15c6 0xa0414c8d7104f6 0x1cbc48280af11be 0x24162ab8875103e) (w 0x136432b8ae30631 0x1c508cb01141a 0x2414209841d11b6 0x12d4397855710ea)) (q (w 0x205a46dc0091b02 0x27ec57049059a36 0x27ee42b8845083a 0x1034140841311bd) (w 0x1de423e89fb1ada 0x3b42ab881f10ae 0x1ac06b8d8101f2 0x1e6a598c8db00e6)))) (q (q (q (w 0x11f43bc80e71202 0x363c06b885713f6 0x207c46d807300d6 0x2cc42ab8845100e) (w 0x85445748079b02 0xd5c48e86191b16 0x1ac6c788070e5e 0x155c40f88db00e6)) (q (w 0x237a403cb311b02 0x207c4038cdb0502 0x1ac0398d8f0aae 0x1d92403c8db00e2) (w 0x211668c81550292 0x1e6a46dc4a108d9 0x3622480c81f0292 0x155c48049fb85d2))) (q (q (w 0x55465287789663 0x201c09a8557103e 0x3466076884499b7 0x201e4038cdb1661) (w 0x2466dc0ab13b9 0x2aae3088aaa9a37 0xb3c10586d30086 0x202c3be8b890976)) (q (w 0x3cc0738d911b1e 0x35c411806b00e6 0x2e2640380091a36 0x162386c2cd0e19) (w 0x365c3974d1b8022 0x13bc3624d8b8012 0xb3c18044ef9566 0x2eda6c8c77d0206))))) (q (q (q (q (w 0x11842e280030042 0x260c46e890311a2 0x1b2c16682cb0c76 0x12ec18086d30d8e) (w 0x13da180c29901c6 0xc6c15b84630aea 0xe241c581c1069a 0x82c3f1838f040a)) (q (w 0x1b7c4bb82ff097e 0x1c2433f86111306 0xd42e2870b0e02 0x164c314807a89ef) (w 0xe7425f88f10da6 0x187c3038037001a 0xc3434686a30c2a 0x144c28886870c82))) (q (q (w 0x240c468800309ee 0x11dc23c829901c6 0x2bec386400d8602 0x237433a85c5172a) (w 0x11dc00686371182 0x364407e830108f2 0x13bc0038b11113a 0x208c25a875d0532)) (q (w 0x38c43d88350f6e 0x2272006c80b10b6 0x26c1d783b516ae 0x12fc1a68b0a80f7) (w 0x26a4363846307f6 0x18d431b88c113ce 0x1ec5a0803511f2 0xc62180c0e31092)))) (q (q (q (w 0xc3650688e90cae 0x136411f83c915b9 0x34180830d15c6 0x223443e800910b6) (w 0x201c4058b890f3e 0x366c0872f0136 0xd425d8c3f1625 0x11bc19b84750942)) (q (w 0x1cbc43e800d06ae 0x201c5c4879f1b16 0x28445c643019b02 0x1cbc1808413119e) (w 0x201c43e8d81096a 0x104c2068b8c8603 0x35b41648bdc861b 0x72c424867f1212))) (q (q (w 0x12ec397807b0da6 0x3e442d810315c2 0xc3400680d701da 0xc0425a806b00e6) (w 0x201c6c080091046 0x12ec01a8b12801b 0x24745298475116a 0xc34006872f06ae)) (q (w 0x360425a806b00e6 0x201c5c4879f10fa 0x1e7a006c30101ae 0x5540a4877d194a) (w 0x201c411800d026a 0x15643ce400d9242 0x5ec0be857c80f7 0x5f6102800882f7)))))) (q (q (q (q (q (w 0x22180cb5111f1 0x1d4592430d9b2e 0x13be0b580ce873b 0x162a03dc07b0f35) (w 0x1c7a27bc07100e6 0x312a288c15d02b6 0x54c39545138292 0x20720a9cc1f0eda)) (q (w 0x22622bac7990292 0x2bc5ae45938ab2 0xbec48c82b28c2b 0x4c230fc67d0cda) (w 0x2de4556464182c6 0x6d4624465786ae 0x364a351c2070412 0xeec53346df8b4e))) (q (q (w 0x253a384c39f0746 0x31cc533470d886a 0xdbc5f6480794d6 0x246669d896691e3) (w 0x141a4b3c3c714b1 0x28942bb45078326 0x287e50f8a5e9423 0x2532571c0d714bd)) (q (w 0xd445414b118cfe 0x2c961a98a829627 0x3002326cb2b0c99 0x1dca595c99506da) (w 0x14fc4854b4199de 0x242e0a8871e8a7f 0x2d5e0a681570e41 0x1d0a59fc0ad167d)))) (q (q (q (w 0x55c3ae490b9216 0x163c5144b898e76 0x7bc0194b9585ba 0x22a20f7c05900be) (w 0xd641c648a997fe 0x242e5ab890a976f 0x2182532ca650fbd 0x4ec3904bdd9aa2)) (q (w 0x38c22f4bff828a 0x307e4688abb1803 0x34cc3aa8cf50f29 0x21a40a4882098e7) (w 0x1e4c0a48816994b 0x3296652879c99eb 0x34ce3c9813b0ee5 0x1db43a681370f19))) (q (q (w 0x34ee0a08742826f 0x3546410815b0eb5 0x360667f808d1189 0x14443aa81570e65) (w 0x362e67a88508a23 0x1cda6c8c2d11045 0x26243274d93842a 0x34ea6ccc6350c9f)) (q (w 0x139c54a4d3b8276 0x21a26cdc4e50312 0x4ec3ca4d519aa2 0x367642288190eea) (w 0x48a47ec8fd0819 0x28c06649a7934e 0x35fc40c4d9f80fa 0x25044114d7f8a22))))) (q (q (q (q (w 0x1d140a687649283 0x20a209bc1371a76 0x15ea6d0c7830276 0x8dc6244da38502) (w 0x9fa11bc2c50586 0x66c51d4c49815e 0x36962ec82fa9477 0x369e3b281510e45)) (q (w 0x36a63be815510d5 0x36ae43781490f45 0x36b63f381490f11 0x226d7c2e9162d) (w 0x36140994db193b6 0x2ffc6d34d85825a 0x32e433786d897ff 0x24dc6648bd69973))) (q (q (w 0xacc337895297af 0xa041108a328cdf 0x254e0cf8b9f04fe 0x1e22519c63b0245) (w 0x642326ccf30c9a 0x165a679cbb10b4a 0x26ac2004da781ba 0x80e10180089357)) (q (w 0x117a6d9c9870dd5 0x26526dac63513ce 0x2f9c31e4db786a2 0x36ee4ca83a11b73) (w 0x21b26dec47b10b9 0x2b40984dbf8bea 0x23e44618bee9b83 0x37161408d769b87)))) (q (q (q (w 0x230c0924dc785f6 0x2f4a6e4c0d9178e 0x85439e4bd382d6 0x373606c81249b97) (w 0x2b626e7c1b50dc1 0x25d43bf4dd1878e 0x4d40a487a102aa 0x56c3d0875f013e)) (q (w 0x1824bac8250292 0x1f5a6e9c0cd1162 0x2a743eb4dd58082 0x376608980609baf) (w 0x3326edc053023d 0x38c42e4ddd9a0e 0x37861ba85389bbf 0x1dfa6f1c5f310d9))) (q (q (w 0x5140a887a10c56 0x379e4128de58e7a 0x4c26ebc09f1bad 0xfc48a4de980d6) (w 0x379c6f6c1351bd7 0xc8c2ab888e9bdf 0x21b444089370716 0x1dfc2618dd512ea)) (q (w 0x20946f787a10276 0x22744ba886d1bce 0x15541a988969bab 0xdfc4408acd113a) (w 0x4ec6eb87a086ff 0x2b34412802f0efe 0xdfc4ba886d1102 0x375409a84cd159a))))))))) (q (q (q (q (q (q (q (q (w 0xdfe4ba886d1102 0xa2c09488c31299 0x95c13d87f3012e 0x3b4038880d05de) (w 0x24ac08b81f501ae 0x375e452882500fa 0x375c6f3c06b022d 0x7dc451803500fa)) (q (w 0x1e8409d877f0712 0x10f442585f5104a 0x2b341bf836f0be6 0x220409a8dd5099a) (w 0x2b9a0fbc97510da 0x7de0fb836f813e 0x7da1bfc555112d 0x7de4ba886d074e))) (q (q (w 0x375e4ba83a710d9 0x1dfc017804100b9 0x1ac54e87a10276 0x4d46eb84cd159a) (w 0x22046ea80090416 0x20940fb897510da 0x45c06380609baf 0x37be2668acd005e)) (q (w 0x95c5ba804d18e1 0x464028802d01aa 0x131c63e8087022e 0x1e8409d877f1bde) (w 0x82c0048dd7013a 0x21b409a888103ee 0x37946ea882512ea 0x37b439e404d904a)))) (q (q (q (w 0x1d7c0a087a102ae 0x2dd2026c825009a 0x72c52e41f78536 0x14d455b838a92eb) (w 0x31c60e580410412 0x375e31b860b0b5d 0xcfe19f83391559 0x109420f8a91104d)) (q (w 0x379632d88169523 0xe3266ac23b19a9 0x72c4864ded9442 0x1aac4f3845a9be3) (w 0x37d60cf850a9be7 0x226fbc0d91115 0xed42314df98402 0x7b40f980609bf7))) (q (q (w 0x287e50f8c1283e7 0x226fec1cb0011 0xa940c84dff8086 0x271c4c94e01854e) (w 0x27e40044e038416 0x381e0cf80089c0b 0x22704c9dd0011 0x8240044e0b98fe)) (q (w 0x1d3404887de9c1b 0x78c0ed82b49c1f 0x78e3ed8a6483b7 0x22526c2291499) (w 0x24b40044a6592c2 0x2e0e5c1845e9c23 0x117a180c0e30601 0xbcc3ff4e13876a))))) (q (q (q (q (w 0x24340044e15901a 0x386652d80089c2f 0x1f9c3aa8a091b01 0x5046c04e1b9032) (w 0x36960e58da49b03 0x64270ec21505f9 0x23c1fe4e1f838e 0x32540e14e21884a)) (q (w 0x9c1af8c95869e 0xacc600846303ae 0x1bd430886bd056e 0x75e071857d0dee) (w 0x2bd21afc4850a8d 0x5045594af5838e 0x38966d280089c47 0x2b5a713c35708e5))) (q (q (w 0x23640924e298952 0x38ae0398c0c91b3 0x802716c8c10249 0xd445394e2f834a) (w 0x29ce49483890716 0x38c618c83231559 0x1182719c3990979 0x14842304e3588fa)) (q (w 0xb840c84e378bc2 0x16f46094e3985ca 0x199404b8c3b19c6 0x1aec37989a90d7e) (w 0x49c3c446bb876a 0x105420d868c9c77 0x38fe03689ee9c7b 0x107c25f89bd0cb5)))) (q (q (q (w 0x38d606e8e34937b 0x272a1bbc377022d 0x2e42720c393072e 0xce61c4838b0672) (w 0x21aa721c13b0dd1 0x67c2f885f3001a 0x34ac12b827a9c8b 0x391e0cc887d045e)) (q (w 0x2304092803514b5 0x9ec1408ac30cea 0xaec079879f0276 0x208c72288a101ae) (w 0x392672382e50efa 0x5443cf89470e75 0x392e3be813b1b52 0x2a7c26c85350e5d))) (q (q (w 0x391c0fa81e71c92 0x36266c48e47833e 0x391c0e282c100e2 0x227c6668a2a9c93) (w 0xa746aa88231856 0x2284140829b04b6 0x216c2428a130efa 0x6647248d2b01f2)) (q (w 0x3cc7238e451142 0x284e6c480ed0efa 0x80462e81ed1a55 0xa7c6954d5584ae) (w 0x284c5fc4d898536 0x2dda722c0ab1427 0xd46b781270592 0xa04044887d0d46)))))) (q (q (q (q (q (w 0x1d74722879f0282 0x362450982751046 0x95c6b78a1296ef 0x231417d4b7796ee) (w 0x7146aa82c0918b 0x284c13a827316ee 0x2dde66a8a1284e7 0x67c03784d71569)) (q (w 0x30d25ecc1cb17b2 0x30d6509827303fe 0x9e4117819d0e5d 0x136c0e2887d040e) (w 0x72c509827317b2 0x1cba0cecb77186a 0x2ddc0e5819d033e 0x37bc306805e833b))) (q (q (w 0x202c168859684e7 0x1be4486837d0382 0x125c008832310b6 0x2b342668475126e) (w 0x86469580851c52 0xd3445082730436 0x98402085f30716 0x1cec3ae877d074e)) (q (w 0x4d40a281410276 0x28c4405427390fa 0x4442d8c9901c6 0x2b342668937092e) (w 0x9cc3be80851c52 0x1e7c4118d2b0276 0x215a139c96f074e 0x375417985978aae)))) (q (q (q (w 0x1c044825b1872 0xc8c19080cd1932 0x11d449b84970022 0x2147148acd099a) (w 0xc6c130834d0322 0x18361d380410716 0xdb4008803300b1 0x33c128807690af)) (q (w 0x30c03682629427 0x353463882f11426 0xe2c1ac8a0d0652 0x34cc40b40c38082) (w 0x30e061805885e3 0xfbc1f881910066 0x154c5448a870632 0x17cc1b6833910ae))) (q (q (w 0x18341d3804104c2 0xed46f94a1384e6 0x1b0c22d4b779156 0x13411c8077075e) (w 0x15543bd46c396ee 0x3fe3e680ff186b 0xed403b82390099 0x31436180ff075e)) (q (w 0x6441788059018e 0x1c574835306e2 0x1334209843d159a 0x25bc139860d1426) (w 0xe2c18d8261069a 0x208a062c3a70082 0x316406740ff9c96 0x9ce58481cb159a))))) (q (q (q (q (w 0x27d43bd813b1041 0x19407f82730aaa 0x3fe07d806b0322 0x1332306c09f0261) (w 0x119c1a886c3959a 0xffc2df87928f9b 0xa2c3fc4a139156 0x297c2d78ae9901e)) (q (w 0x199430889f50096 0x16240268a130d62 0x2ae422680730326 0xb24129825f05c2) (w 0xbc02c811f0192 0x10f4566800706a6 0xe2c18d84130982 0x9843e680d70082))) (q (q (w 0x31c604283a70bea 0x4360868d1b126d 0x3fc0c88c71099a 0xe9c062860d0f9a) (w 0x9ca062c04104c2 0x43407d806b00ca 0x9842668c5b0322 0x27d207fc3a70082)) (q (w 0x2ae4025810d95ee 0x16400380c90322 0x10f4566835306e2 0x98406b80ff0826) (w 0xe9c020838b0636 0x36c3bd40ff818a 0x27d4607855510b2 0x2ae4714804b021a)))) (q (q (q (w 0x1c06480c70322 0x2b341a9837100b2 0xc6c1308413087a 0x3141d380410716) (w 0xfc4061410d81fe 0x12c40198a8707de 0x30e1b6804110ae 0x2272139c7250fe1)) (q (w 0x338c258c88f0aae 0x1c9617f86751336 0x20943e6c2f3102d 0x1be4392827298b7) (w 0x22461c8e1518b6 0x1c1408a3104b6 0xc8c1908c99019a 0x30c49b80850022))) (q (q (w 0x11d41b681910aa6 0x17cc07f810d099a 0xe2c18d8261069a 0x86406283a70082) (w 0x2a22061c20b0436 0x2b34266849710ae 0x30a062c3a706a2 0x10410c80c50c1a)) (q (w 0x1e02061c00904c2 0x2db2062c8270276 0x3fe3f987a1009a 0x43642d80e31015) (w 0x22306cd251031 0xf4415846f993de 0x358a1e8c989137e 0x269467147259316))))))) (q (q (q (q (q (q (w 0x2fba62dc3ff10af 0x99a638cce3133e 0x6842844c9986aa 0x346e4af884a8343) (w 0x346a692c089006a 0x346e4408089012e 0x22d2640c16b1901 0x10c07f4d5586ae)) (q (w 0xba407482c49ac7 0xa240a086a881d3 0x375607681148d53 0x1f1a6edc0571bb5) (w 0x26ac5b64def8416 0x5043064df3812e 0x35f43aa87950c1b 0xbf44bf88b29c2b))) (q (q (w 0x39161b8803292ff 0x20523eac19d0fa9 0x37826f2c8251bca 0x350c4354de186d6) (w 0x208c60182fc9c8f 0x2f8e5f187949c93 0x1a2bac57510c9 0x72c29a4e4b864e)) (q (w 0x393e356885a9c9b 0x39460d78a310321 0x225eccbd90011 0x2441ff4e539372) (w 0x25ba72bc41f1cab 0x20426f4c0431bd2 0xdac1c54ab19562 0x1c9456a436b871a)))) (q (q (q (w 0x30042b988b28e4b 0x279c4df82b31167 0x23e407186351312 0x2bc2084e5988f6) (w 0x9fa72dc3270792 0x8f461c8d031ca2 0x1cc6058a9f03ce 0x79c6b74d0b9a16)) (q (w 0x2f6466a4e5d99aa 0x275666589d497b3 0x8f454f81e71ca2 0x2baa728c257035e) (w 0x2bae11e85870bce 0x244c4f684ff176d 0x96c665857f14b6 0x9fc72880f9035e))) (q (q (w 0x172c2f3894f062a 0x8f413d84e51a16 0x1d941af87a48aff 0x19dc46081250f26) (w 0xd7c31a49138cea 0x1db440b8829024a 0x244e48982fb0f1a 0x244c09a8ddd0999)) (q (w 0x253c1f5857f006a 0x3e407980650bee 0x179c33982e501ae 0xaac14082c91ca2) (w 0x342c12d8ccb0b96 0x9fc13d81af09ca 0x273c004457f847a 0x96c665857f1227))))) (q (q (q (q (w 0x9ec0d784e51a16 0x302a2bfc23d04fe 0x9ec2bf8aeb09ee 0x1bc55a457f847a) (w 0x2ede5ec857e95d7 0x186457883a70089 0x1160e784d50a62 0xbec4138a8b0e99)) (q (w 0x18dc46088dd0cea 0x73c093811c839f 0x10401a8a45026a 0xc4418a80450d46) (w 0x172c33985b70bee 0x1ebc5db828104ea 0x39742c6825f0bce 0x335403580ab00c6))) (q (q (w 0x2bc00380a11a16 0x35bc1648aeb09ca 0x11611e857f0112 0x9ec13f8e511815) (w 0x387439e41cf847a 0x9d620e84ba847b 0x353a2bfcd6f0265 0x27540c84aeb89d2)) (q (w 0x2bc646d8d9c93ab 0x2ede358863b0251 0x1db43c681390e55 0x2cc306413997fe) (w 0x2ae614d8ab88c1b 0x23c25ecc16f1c51 0x5c4061437986f2 0x5e60bc8be08187)))) (q (q (q (w 0x32a2478c13b1b91 0xfdc5094be18086 0x302e2dc800c9427 0x19625b8cb710715) (w 0x271c00446598512 0x335620e88ec9953 0x1e22685c17301a9 0x25e413a4a4f949e)) (q (w 0x37262f988649a9f 0x152a6eec7e30b5d 0x188c1c4454b8416 0x3743ba4623916a) (w 0x38a604787529c3b 0x1e8c728c3b50bf5 0x35843aa4e5d8f26 0x2aec0924d299a52))) (q (q (w 0x193c33b4abb88be 0x240a6b0c2d117e6 0x4da481c2d11b32 0x1f926ccc1350232) (w 0x46272fc753011a 0x4c68541199a0a 0x11a40dc8a3c9a0b 0x398658380089a17)) (q (w 0x1e2c3d2897b0f19 0x183c3364e638f26 0x6b60d68b208c1f 0x1e8a590cdab104d) (w 0x2ba43ee4dab949e 0x208c145889e95d3 0xfac2db4e658fe2 0x39a61458bee9ccf)))))) (q (q (q (q (q (w 0x1c8a735c2d11b01 0x39b63c6879f042a 0x28c6c64e639cc6 0x39be4748d9e9b1b) (w 0x27f43b582dd1021 0x22ee16888ba9ce3 0xd4c63bcc770011 0x14cc575853a9ce7)) (q (w 0x20842aa882295d7 0x39de07a8e271ceb 0x39de73b804307d1 0x8a42318987056d) (w 0x26942004e79876a 0xc6c5bb49a584de 0x2dde1c4838b069a 0x228473dc5571125))) (q (q (w 0xb4411488a49cfb 0x25ba73fc2b5056e 0x2292060c9dd0182 0x5443994ccf999e) (w 0x54e0a987751032 0x11b2740c4430819 0x3a0e1e2840d00d6 0x3a16039807112c5)) (q (w 0x17843d381df0bfd 0x3a1e17e82fb0352 0xac401181d502f1 0xcc40ee40238566) (w 0x86410d8c4683bb 0x3a2e2f98e149d13 0x19c15c8c5d0195 0x10402f42b980da)))) (q (q (q (w 0x35bc3ec80cd1162 0x3674174879900fa 0x3a2c2f9800f1d12 0x66c03d47d9826a) (w 0x3b44f789f280f7 0x3c0c282f50572 0xae466189f48573 0xae63ec81350f3e)) (q (w 0xb84744891100f5 0xb8474480b51852 0x3b430d407b826e 0x1ee09b807b13ea) (w 0x2d66238041160d 0x1043ecce4500b9 0x2d40c583a704c2 0x1f6205ac1351b3a))) (q (q (w 0xe9c1308041160e 0x1ec0c382b88fb3 0x367406180b48573 0x1ee15c807b0f32) (w 0xae403d8c290861 0x1ec15c8c29188a 0xae603e8dd4816b 0x8fc1e48e5b154d)) (q (w 0x47608e87a08863 0x32e2488c98714bd 0x1ec00449f38452 0x3934004407b97fe) (w 0x30a62ab8d92954f 0x311640585551011 0x332559c8c31565 0xbfa069c0d304b2))))) (q (q (q (q (w 0x33bc3b542598276 0x1ddc2534c4781b6 0x186c00444a78956 0x33a462387fe8957) (w 0x32e66da8122988f 0x205a674c44d0011 0x1c9a6c9c7530512 0x1cc26dac7df028a)) (q (w 0xfd2745c817028a 0xfd604380cd00de 0x1df2746c5570ef1 0x1db2747c79f0276) (w 0x77425d4e918532 0x1b1c17e82fb097a 0x18d4460862d0cea 0x27a43754e93859e))) (q (q (w 0x1d0a74ac3b50cb6 0x135427b4e919d22 0xeec21c840c9d2f 0x2d2c16f8b049d33) (w 0x5543a642df8776 0x1dd21ddc7430eaa 0x222c3ca4b05829a 0x11d47194e9b8fce)) (q (w 0x1a2419f83189d3b 0xd447a87f88d13 0x2554468826d11eb 0x171274fc63b0cca) (w 0x1b4c38584bf0ac6 0x209c3ef81e31d3e 0x10bc41180090e9a 0x23425a860d104e)))) (q (q (q (w 0x23d22b1c74d0fbe 0x19944aa826d19c6 0x12ea47ac08d0c76 0x205c47a86d3185a) (w 0x1f7c413842f0ac6 0x1d3425a860d03c6 0x2d1415a45638012 0x2d1601e800891eb)) (q (w 0x389a74fc4ed0b01 0x3a7c40f83cb1d2e 0x3a8624b81369d3f 0x268a751c0410011) (w 0x5143cf49a3837e 0x1e22752c8230e76 0x1aec6004db59b6a 0x163c6094ea7876a))) (q (q (w 0x14042e689189d53 0x1a1464683189233 0xf045ef8baa991b 0x3aae2aa88209757) (w 0x118a756ce770011 0x15644334eaf81c6 0x331c4204eb190d2 0x138c26e885310fe)) (q (w 0x331e20e83fa9083 0x1cc439f8e510e81 0x3a2e74587929ca3 0x3ace3d08ad110d9) (w 0x45275ac29911bd 0x1d72029c05700a6 0x3ade3cf810d1c46 0x3ae65f788c311a1)))))))) (q (q (q (q (q (q (q (w 0x20643958aa31045 0x1cc03781ce9d77 0x1ac7134ab5956a 0x4ec3bb4ebd80de) (w 0x160a75fc81d0f32 0x367409c83ab0752 0x1cba1d4cebf026e 0x9fc55b89811656)) (q (w 0x1034543864300ea 0x3afc26680a91512 0x4dc21e83a90be6 0x10f45808d9d026a) (w 0x190c1908d9d026e 0x2a609b8d9d0152 0x7bc1ab80410dd9 0x31e4032806908e6))) (q (q (w 0x442f984cd019a 0x367409a830f0892 0x250a0f7c139026e 0xea66ce81391d46) (w 0x8ec2fd8c471705 0x260437643ab8442 0x14d2224c3850082 0x17405e86ed03d2)) (q (w 0x9fc55b84491372 0x24c402683b50756 0x3684061800707c6 0x17d406284750be6) (w 0x6442668a8905e2 0x4e45fe8d9d1572 0xca475f8137026a 0x2f605481ef0752)))) (q (q (q (w 0xeac13f8ab70891 0x2a4003804d076a 0x4e46ce85f31b42 0x2ec2224c2f108ea) (w 0xe24224823f125e 0x2f418c85b706da 0x2ae406283a90652 0x4d426685f51512)) (q (w 0x36742f981ef0152 0x9ea05ecebf026e 0x2b341bd80610192 0xe9c09a823f017a) (w 0x367409c80c30142 0x3ea1d4cebf026e 0x3241d58077142a 0xbc403083b5018e))) (q (q (w 0x2a241bd83cd018a 0x7bc56684450896 0x2a40038135017a 0x368406180a1074e) (w 0x4dc75f8d9d0be6 0xea402684750272 0x1bc4617827a81f7 0x22ac0d586ab0502)) (q (w 0x13461182f1076a 0x24bc32841ab800e 0xc6c19481ab047e 0x367409b85f30142) (w 0x1b345ce81a28357 0x18400780c90a3a 0x250c46983710082 0x112c06281ab070e))))) (q (q (q (q (w 0x7bc07d8413159a 0x17cc0618da1017a 0x3afc09b81350142 0x4e46ce83a70152) (w 0x1dec6a687788153 0xfbc1f185550aae 0x1dac3ec8008817b 0x1b5455640fb9d4e)) (q (w 0x3ec6998a890a8a 0x17d406285550ef6 0xe9c23a8135009a 0x1ddc5ff85f30186) (w 0x367405487691a76 0x289c5ed40fb8eca 0x124c00880610066 0x30c1d384c11512))) (q (q (w 0x2b320d1c5f50eee 0xe9c0d184cd1846 0x321c0d041a38eee 0x1740078041070a) (w 0x220d0c37100c2 0x1de40d081ab84c2 0x30c1d38acd0aae 0xdb40d541a18eee)) (q (w 0x133463c80bd0632 0x4d42fa81a30342 0x1ddc5ff85f3074e 0x1d946ce80a91a76) (w 0x13342fa81a0817b 0xe9c05480bd01f6 0x4d45ff8d3b1b3a 0x2ae43b440bd8eca)))) (q (q (q (w 0x1d945a480971a82 0x2243c08a9d0102 0xbcc209841d1a92 0xc9c18c877116ee) (w 0x28641a6831b0646 0x9541c4838b0ee6 0x1de40208b0915ea 0x15542ab80090ef6)) (q (w 0x2c02040c7750eee 0x39c207dcd710ba2 0x68617d82c91226 0x155c004819f0ef1) (w 0x6ae3be82790347 0x6ac03681a304f9 0x25745f641ab8efa 0x9e622b81ef88ea))) (q (q (w 0x19dc4df82d10e3a 0x15545f9867d12ee 0x1dd43be87830eda 0x1dfa179c5f10bea) (w 0x1dcc6238d6114be 0x2fcc33a88e505e6 0x6ac3b485f50eea 0x17c43c182d1055a)) (q (w 0x2a6a179c1210eda 0xca652f88e50ac2 0x193c36485670979 0x286462383290efe) (w 0x1df42fa87750ee6 0xb4415681ab0ed2 0x4843b685f10f06 0x28c2218aa48653)))))) (q (q (q (q (q (w 0xdee2b38bc286e3 0x25c1bd855504f1 0x36043a183710ee2 0x1da43be85f50eea) (w 0x17c43c182d10356 0x257213cc3290eda 0x35c23983718aaa 0x115c3be83cb04f2)) (q (w 0x1042c842798652 0x1db42f8878305a2 0x6ac3b4877f0452 0x1c22189d886f7) (w 0x22404680970e86 0x6ac3b4827906f6 0x85439080090416 0xbcc194876d0efa))) (q (q (w 0x35c687813284f3 0x266c47282b505e7 0x1d0c14482fb0cea 0x64c0e0891502ca) (w 0x1c8401e8207040a 0x1df410582150012 0x1e0c16881ab0ed2 0x9e43b2876d0be2)) (q (w 0x70417987d08653 0x1da410382050326 0x2fcc33a899b0356 0xbce3b685f10f06) (w 0x1de43bf84d51631 0x15542ab80810ef6 0x86410d80571a82 0x5943a1828905e6)))) (q (q (q (w 0x1df42fa803d122a 0x6ac3b4876d0be2 0x38cc0f7877282cb 0x594390855502fe) (w 0x1df42fa87750012 0x1e0c5f9867d12ee 0x1d94194876d0be2 0x37ac0a9416584f2)) (q (w 0x5940f7c1351b3a 0x274c1dd41658bea 0x2ed213cc13502b6 0x1bc179c2fb1926) (w 0x2fa409682c91a92 0x9e407985f11a2a 0xca62fa87750eda 0x35bc03782c905e5))) (q (q (w 0xdee6c2800885e7 0x3cc2f88d4905e6 0x1d0c144877504f2 0x17d43b681ab0ed2) (w 0xbcc056837a85e7 0x313a179c5f501e6 0x5943b582f31bfe 0xb24255877a85e7)) (q (w 0x1b4c33f82fd0aaa 0x1db43be8721042a 0x1a40678d4886f7 0x324c209896700de) (w 0x12f425f847518d6 0x17c40b98d4506f6 0xdee2fa8d9d0eea 0xea64f78b610c35))))) (q (q (q (q (w 0x10463483ab986a 0x241bd85f10efa 0xdee17981650ed6 0xe2c49684ff1975) (w 0x3514020890d160e 0x17d43ba85f1071e 0x2b6400343bb8396 0x2f0c2ab80970ef2)) (q (w 0xeec61a43e38ed2 0x17d43ba800907c6 0x1cc50c81ab0efa 0xdec06b80f900d6) (w 0x17d417987651b3a 0x5960b2876b0be2 0x19f44bb85170979 0x17d43ba85f10342))) (q (q (w 0x9e40b282810eda 0x6ae3b685f50eea 0x1a8c01e81750651 0x1ddc6a082a7035e) (w 0xa9e0b282810bea 0x3164179c1cb1869 0x1df40d582a70653 0xca43be41ab82ca)) (q (w 0x298c3bd432982ca 0x19dc1648a1b137e 0x1e0c3be81a1139e 0x594140876d0be2) (w 0x6ae2fa81ab1b3a 0xbd4179c2f31211 0x1df42f883290356 0x3a8c1c441ab8012)))) (q (q (q (w 0x25dc25e838f1a8a 0x17d43ba82fb0cfa 0x1db473881650502 0x17d40f785f10356) (w 0x11d45f68c6a8357 0x17c42fa87750356 0x286458a8ada8357 0x17d43ba80f90ee6)) (q (w 0x6ac1a685f10f06 0x1624040877e8653 0x1df42fa807100e6 0x35140b285cb0be2) (w 0x17d43ba8329071e 0x19d401a8e2c8103 0x1df41d581a118d2 0x204140876d0be2))) (q (q (w 0x206004876502ca 0x19d44c18adb06e1 0x1e0c3be85f50eea 0xca60d5834d0be2) (w 0xca40d082a70011 0x594140876d0be2 0x3cc51841a18102 0x2060b280810342)) (q (w 0x17d43ba82791b39 0x1b470441a18eda 0x35c51885f10f5e 0x9e60b281a10102) (w 0x1eba153cc690011 0x35c51885f10476 0xca60b281a10102 0x266c4668d0d000d))))))) (q (q (q (q (q (w 0x8842e882810cea 0x35c51885f10f5e 0x1d940b281a10102 0x206194876904f2) (w 0xbec00482c905e5 0x1db43be81a10102 0x1c72040c1650502 0x25dc2aa895d08f6)) (q (w 0xbec33b867d137e 0x1e0c3be85f50eea 0x39c40d581650502 0x7bc04085f10eda) (w 0x61c54040818bea 0xc6c01a8df282cb 0x11b42f28a0a8343 0x13dc1e58aa90b0a))) (q (q (w 0x1dec2aa877c8357 0xa041ce878683df 0x4d40968d9c84f3 0x9e6040827885e7) (w 0x1db409a812d0179 0x59c49e87648653 0x104c33a80cf1182 0x1d0c19485b317de)) (q (w 0xb0c262876b1ce2 0x19445e0877d0ed2 0x1e042f98783189a 0xebc0d5877309ee) (w 0x1dc41e1806900de 0x161c2c680810792 0xdc63b6827900ea 0x10741bdc8df0ef9)))) (q (q (q (w 0x1e041b8877505e6 0xf243b8806f09ee 0x9e63b682790102 0x16143be85550051) (w 0x1e1c445437184f2 0x1da4040876d0652 0x1d9c4ee876519de 0x8fc036822109ee)) (q (w 0x6ac3b982410ed6 0xdc42db82df0ee2 0x162c11c85850102 0x32ba13cc77d04f2) (w 0x1472194c503037a 0x30d20dfc349037e 0x2db213cc27909aa 0x18ec33282ff1bba))) (q (q (w 0x9e474643498cfe 0x11d45f68a1884f3 0x9e613c877c86e3 0x1df42ab863d0ef1) (w 0x10741d5c007073b 0xeee20980810f02 0x19dc33c82c90ea1 0xf8e0e58da51212)) (q (w 0x19d41fc8a230bf5 0x1dac5f7822918e2 0x1d9c2aa877b07c6 0x1c0c3b687690f0e) (w 0x9e43bf87830efa 0x1dd42f9839d0ee2 0x2043c084130776 0x389c4ee8b40888b))))) (q (w 0x39c4572807112a6 0x1d9c5fc827f0ed6 0x155c0d1877b0ef2 0x1db422280a10aaa) (w 0x1dc421287430efa 0xeec3ba85f3073a 0x68e04087810826 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231586822),(3,1753174),(4,174),(6,136354878382177),(10,515043509127709532471063355532),(11,2535548817783202240660741470543901),(17,6368939089060312379133258705018920),(18,8117414171977224265882),(20,139104664576106),(34,16308986039),(37,14564114486),(38,16241279009),(41,63173310847859545213141137),(61,6899793938074766155806),(64,16711385116),(69,123615100178952994213257226),(77,1884267),(78,788217906391629969),(82,29319808829438023770046493),(84,824245603696648223),(90,6899870500373311791134),(91,58654213782778251633642296189116481565),(94,47758325767883440792018972),(96,977377337078399129),(97,1026944421978120337),(98,1116978477548183583),(105,7969808679346279465096),(116,1139513521471742109),(120,133605428519099),(125,136905506873527),(127,86447125146319662665621518),(129,981870488190722141),(134,981886980864598043),(140,623988277582909994478114914452),(141,626466574553785706363132977289),(142,10604134430),(149,87421711753358),(155,86871888822305),(156,86871888756769),(163,12987016787981636984849),(167,702645112270495777),(169,123155772473377),(178,12148154512),(188,32040223802813787805122570),(189,203417369329699),(190,11812552846),(191,106390084321065885076029457),(193,14905419600110310195234),(203,1324114368224616454),(206,102816619552880),(208,60149335686491133622616095),(209,85767879917596),(213,136355751149787),(214,100617193595030),(223,16644907145),(225,1342130966025822218),(231,1094477526070411414),(232,130305752514731),(233,1445724207648178236),(235,284758249185828961997027688479),(237,1414190210337841178),(238,25942769225122153660669548427196984680334556897306),(240,15704965174),(241,136351656902713),(242,1026919682966642856),(247,15704752156),(249,7674696810111240904840),(251,73146838206245638688153714),(257,96768433111182),(267,277328793864097631546246447120),(274,1040432130981044275),(275,117570471193471488694116358),(277,34760233285634986286137366),(278,12215115830),(279,8412557571359201657000),(281,1121529913046130869),(283,73450656103665879947215002),(286,792354770467905826713149866016),(292,1414215499172503594),(294,103366643851418),(298,129207314808974),(300,11806208971939439173661),(304,123708615549073),(307,8412701696994047139994),(312,136351858450599),(313,15436529718),(314,12987052816778924843040),(316,16308731932),(322,123617129618052973334986786),(326,1121523315976298665),(339,102815948292238),(348,6936818032816577257612),(361,11585118260682304167978),(364,9187573052624927580329),(367,133605831139541),(374,76472675473257231524511897),(376,981871590655082529),(377,1008892088773951521),(384,27506087995559712257204238),(389,7859258829188887683222),(390,129205167120538),(399,1468229558448218118),(402,69823878784448976383066262),(404,1117019716349010086),(411,1026941125120966798),(412,1026942225639669902),(413,1094502817254269082),(415,129207314882761),(417,65289705903524282327285908),(418,134706416591060),(419,55616786528941771532173456),(420,130869429999517199419834399),(421,277331515939561726010775109666),(423,1486246156249423882),(431,1032515441575152628214060523546),(434,309514329630138465305336471574),(437,13758939278),(439,10671562897),(440,1135030264956944477),(443,66498631741153310279942292),(444,15906595021),(445,386273865842146691105809498140),(446,12550840477),(447,133056611369073),(461,277328795487568756363026300994),(465,125359426797777),(468,76170997447705630625464474),(469,118757725487132),(475,139103993176234),(476,1522279351986061395),(488,126035128903319903525101618),(489,1058472918575931567),(490,921139219441970303187357696050),(492,931043344219167655751412285492),(493,87971601817753),(494,96217938968603),(495,12765583798204147130397),(497,39049865620094583775299209429384626208),(498,134705946779861),(499,12618009843415447429145),(500,120410684514446),(502,8412728729038447386839),(506,604181238061297173290005241992),(513,1026940026482221198),(516,129206374768782),(517,8412683686993852940441),(523,136355079921832),(536,133606368010423),(537,2434136767347830231678982132613144),(541,1008925627905581208),(550,1053944579131490446),(551,26599578080260235488075790),(552,134706416558269),(553,100062068129825),(554,74961665925842512922214550),(558,240188176272891670371462545434),(564,1044962122311000233),(565,8117553796212673691791),(583,12214255646),(590,1139536064883155144),(593,10551929440373620023313),(595,1139534415615557660),(597,129205234262170),(598,1139536064882999453),(599,1666456664415027250),(600,16242229362),(610,4464634531228745654297),(613,3732416480631746550397719739105311),(616,194620672491619),(617,1117019716348993711),(619,15705358563),(620,16242229475),(621,16242262243),(623,206716307021912),(631,65288783368158364753363089),(634,15033229408),(635,16309305499),(643,1044962122311188519),(647,123615100291544634567647238),(648,1008889889078911009),(649,6641602578036832870431),(652,1008889887535603799),(654,136355079848104),(658,7708172341677700124820318760296474),(661,309521584070535900715809177632),(667,1058470171004756141),(671,579393721486876025016562384936),(674,138554237534427),(675,1032515441575152628765896966170),(676,13429734148749316948012),(677,96218407903247),(679,1117015867252736089),(680,1058458625931321514),(681,138554371571884),(685,156547503123621811077211596800598703620128),(689,614089290592750429016045387807),(693,124807925784691),(694,1414224295198343194),(696,15101288653),(698,125909115060257),(701,127005942538415),(703,846779544954421390),(704,1884224),(713,136355146301543),(714,136904701657289),(715,126458467852378),(716,9150625516330419536014),(717,13724918087124272185396),(718,103916131229862),(719,11843327642267988451354),(720,11806479223652350337056),(727,11437373169657520111647),(728,1135043461982863540),(729,36574286084320138514333728),(730,1135041812513849524),(731,1135043461982617780),(733,50478224155869445255217178),(735,8043744286519219970071),(739,117570471175457090184601610),(745,75264229494205337832972438),(748,12550750269),(749,517249969260297448407461202620828797698114),(753,1117027413668823244),(764,1751936541212622854),(766,1769950939722104838),(767,14315123789751604543522),(768,120960977617055),(769,1823994135250550790),(770,128652457885712),(771,1842008533760032774),(772,15089887040847405711394),(773,3449143),(774,123147517157401),(775,1418687215110324256),(776,3547451),(777,37782916774058281973399612),(778,8966144560948835704986),(780,126458200146062),(781,1058449279075868826),(783,1059731987518848873676346228762),(784,3318037),(785,1067478470241108110),(786,213862125977699),(787,3514649),(788,3547417),(789,10671595673),(790,3416349),(791,3514653),(792,3547421),(793,3121439),(796,37783211921949166198456352),(797,3547423),(798,15503917271),(799,14647165183078376472610),(800,1013397337870090382),(801,1013428126947156118),(802,217710819360870),(803,15200680102428179562528),(804,4125806661722910743014263376384913609589063714),(806,963870386419859479),(807,1032515439619671655611281924127),(809,3350827),(810,1751958534264283146),(811,8670996655768476369050),(812,37782510927659966390312985),(813,12618090910408166268950),(814,2892087),(816,1400655222267117600),(818,3547447),(819,8634085150470546735193),(820,2810171),(823,309521584070553912365539541018),(824,114362498277535),(825,136355885326525),(829,129206173704365),(831,3547457),(832,3187043),(833,10552217703737335218207),(834,1094503917571219669),(835,14647165200672710262850),(836,1058471271456252108),(837,14942313105852063088706),(838,15052993570294320398402),(839,74961924229792541808378024),(841,15436562490),(843,3187019),(844,1058448728716075159),(845,127007553306825),(846,29319845736440270149992480),(848,129207784546474),(850,34458075595187426402336840),(852,2398324455051618361358),(854,284755528881373903497283764246),(855,3514711),(857,1040455771153162409),(858,133605831172279),(859,2842945),(860,3911052058432072925190),(861,859166961513258265664530341919),(862,3514715),(865,68917073743773313178796185),(866,3579060201952221806617),(870,133603012305049),(871,37782916796576829731733536),(872,309521584070549411513952895005),(875,1094495120471548105),(876,11585118278274758623261),(879,1139544310817661106),(880,101167352111273),(883,136355079987377),(884,11806208973589243494429),(885,12765561280206010277917),(886,1917102),(887,13688047119174080364604),(888,3416435),(889,3449203),(892,129205167079578),(895,100616455323807),(897,9298248970029465772060),(898,100616052662426),(899,37783396492999085485949016),(900,8966144564247370801302),(902,76171477324287816272371897),(903,1053945129088696474),(905,1121524415823536303),(906,128657021952174),(910,940940819941210074808477777952),(914,37781108803955435071840278),(919,1917158),(963,9150404801458388541468),(971,614089292400864661346956189867),(979,114859759342597481028821024),(983,9298001285247925452954),(992,188030850195478),(995,11812520078),(996,1711489362825216060),(997,103370832332375810365915223),(998,539776617140332483861558067222),(999,4612122915974116933661),(1000,37781330205425513064038426),(1001,1094503914618085530),(1002,12550856816),(1005,1116992773347090489),(1009,3288653839),(1022,9150593984536695742522),(1027,1026944424528674966),(1054,16309313710),(1055,11806208971389213605905),(1056,1666464917665529957),(1058,86871888371745),(1059,8634040080387332194393),(1063,9298167937122211668057),(1067,12654984380961251581974),(1093,26296202859679909463449626),(1108,601708682971479263127449272524),(1109,12618090910408166268998),(1110,126453434597392),(1111,126453434687504),(1112,125359158403281),(1113,517286689366230118061172669833153459150879),(1114,13557637262),(1115,1040449725382893742),(1116,133605160050889),(1117,37782916774043986778521632),(1118,12987016787981636935697),(1119,1884334),(1120,3383583),(1121,2629919),(1122,19647258430245742634549270),(1123,118761685926041),(1124,8264979067335235330075),(1125,9150621011629736509529),(1126,11437373169657520209951),(1127,1117015863091658841),(1128,10551947470165694996502),(1129,129206576586950),(1130,112713499271313),(1131,1950094376537817120),(1132,19647110820264355939172366),(1133,1139531116342124698),(1134,3449209),(1135,36574175444400737622622240),(1136,16643981415),(1137,9150593986187708997784),(1138,3383611),(1139,1094503917638443206),(1140,1026940026482163865),(1141,26599578134303431016497166),(1142,36574286124867380446691360),(1143,87421711687822),(1144,19647221500728248306376718),(1145,136354877866097),(1146,37783211921946417352228890),(1147,15436333086),(1148,10551947470165694996494),(1149,8486484160886587252763),(1150,1094498968762245330),(1151,2892091),(1152,1035914782559707169),(1153,601676641603635984366515249166),(1154,981870487184056384),(1155,711647912471961630),(1156,12617998506),(1157,702645114417717281),(1158,1035927981598785678),(1159,1026944424931451089),(1160,12802558334100885135386),(1161,12617998509),(1162,10738720910),(1163,15436873824),(1164,127008761389254),(1165,537320986753730234229943689230),(1166,129207382008018),(1167,122407096840658888262115334),(1168,16644882552),(1169,1094495670428688586),(1170,62871485144761566481203340),(1171,1026940026280788110),(1172,125358554357905),(1173,990895282853224588),(1174,1058448728514674830),(1177,14630608986),(1178,87971601817742),(1179,1026944424931295389),(1180,13557153863),(1181,123155906691105),(1182,86441553801713007995387935),(1183,708131022280062442320593084447),(1184,85769423659067),(1185,123708346867854),(1186,36573216146123571549315086),(1187,1013406134097330321),(1188,34458075451054643992690728),(1189,11437526296992653131814),(1190,11806479192865622130736),(1191,1135043461982617785),(1192,10552181672741024563231),(1193,4685689757393953241241532473016346),(1194,10551974489564368805902),(1195,2629947),(1196,309514328670813196232205615135),(1197,725165861937872960),(1199,1040456872677785742),(1200,1044962122311065775),(1201,1139547611231568050),(1202,19647258394216945615552526),(1204,1139513522008596634),(1205,968361891486441614),(1206,15503909019),(1207,96218006151322),(1208,8929233021562488823895),(1209,128106460790951),(1210,1058448728514699406),(1211,3514721),(1212,2892097),(1213,309514329630138468605683433504),(1214,1292586425543950368),(1215,309520072249192106574746091552),(1216,1135036313882042570),(1217,3383643),(1218,9298253517067185127626),(1219,2842939),(1220,3416379),(1221,2580767),(1222,37783211917454912755327005),(1223,8265136760946588352608),(1224,29319845686888028388589600),(1225,11678122033),(1226,127008023118026),(1227,76473081513328474905436314),(1228,111063963394207),(1229,3383607),(1230,986391685037965471),(1231,2629943),(1232,19647073926779507122053142),(1233,15637545097),(1234,26297162157928486757777430),(1235,16926990787607296603275286),(1236,3449175),(1237,1292580927314640918),(1238,26599578080260235488083990),(1239,3383639),(1240,37783396492986989851140125),(1241,2547999),(1242,1292563332980850710),(1243,3579078226246335963158),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,284755528844462396549617623062),(1247,3416445),(1248,3514655),(1249,1117015865104793657),(1250,123707272953910),(1251,96768768688287),(1252,963869287847886934),(1253,14315123807345938333762),(1254,1135006073687965820),(1255,103366643802285),(1256,120407261962393),(1257,102815075917977),(1258,1094473677444317352),(1259,29319845722916825407553568),(1261,1062978718233223343),(1262,96217939001494),(1263,2580791),(1264,18136064257745605194104854),(1265,1094504467595583658),(1266,1139534415481421978),(1267,3416411),(1268,2842967),(1269,1544785255830536218),(1270,1094503917571162290),(1271,1058448728716075162),(1272,1121529913046163637),(1273,37783396492986988307603485),(1274,15704768542),(1275,1044962120432017583),(1276,1040432130981970062),(1277,1139513522344140954),(1278,1134992872366907451),(1279,8486340029205837258813),(1280,8929061886975671803965),(1281,106394622148047674540294161),(1282,9298212941231439749181),(1283,19647110820264355939139598),(1284,8265123215508995563547),(1286,14430150809),(1287,1917031),(1288,1445719259778662482),(1289,846816880043695580120248672326),(1291,1094503917571096746),(1292,1135030266030686301),(1293,129206173802669),(1294,27808651550416138681237526),(1295,287236849089221411937397956634),(1296,1053962173196845198),(1297,3383667),(1298,3039553),(1299,136351858475181),(1300,37783211921949166198521888),(1301,37783211921949165929889821),(1302,3039543),(1303,13288718417),(1304,102816753819802),(1305,1950076232918056982),(1306,1950094376806252576),(1307,247607957051759260403119505414),(1308,9298275992726473170974),(1309,1121523314097250473),(1310,1040428282691272873),(1311,1116976274834137143),(1312,1445688469694529562),(1313,19647258443769736394440730),(1314,66498447071048940483936400),(1315,129207314727054),(1316,96216797241383),(1317,1058448728581857422),(1318,34758831188952601950732314),(1319,819742001720664094),(1320,13651108582383788974135),(1321,9335079442422691348680),(1322,120410953302203),(1323,309521584070535900715876286496),(1324,120960977617083),(1325,103915594293390),(1326,96218677321870),(1327,11585073225236054728730),(1328,1396207697464320022),(1330,127558852821175),(1331,8412728725739308417174),(1332,118761685852310),(1333,123709488177302),(1334,1117027410178801816),(1335,1094495120404332698),(1336,127008023068814),(1337,8523422703179604828302),(1338,1058469622188753101),(1339,702630265642000443),(1340,8412710711340798935190),(1341,114362766712991),(1342,118211594494102),(1343,120410617782426),(1345,1026944424662982860),(1346,136351858401432),(1348,1026944424931451080),(1349,13872496542762007986201),(1350,102815746965555),(1351,1013431422864801934),(1352,48934106431513),(1353,1693488158186733624),(1354,8560329705972183711912),(1355,277331515939597768003812868140),(1356,1035928531555958934),(1358,788217356233130129),(1359,1094477526070542490),(1360,1058470171944370350),(1361,12987016787981636993041),(1362,1094495120471548054),(1363,129758144512187),(1365,130872714015405558066536474),(1366,129207314809030),(1367,29319808829440772280672285),(1368,41874454680166658051635680586850631702),(1369,11843201526083380002841),(1370,133605830910135),(1371,133056142303399),(1372,12282405017),(1373,27808651527870649867649038),(1374,1418651476888338446),(1375,1292566082363932698),(1376,16926990841650492131688462),(1377,11806479192865420607517),(1378,109412682498185),(1379,29319698144468883111936022),(1380,27808651491856696322809878),(1381,1139539913509396685),(1382,1026944424662892697),(1383,134702725243050),(1384,29319698112917294823981078),(1385,29319698112917294823981070),(1386,10551803340134145040406),(1387,66498483964537087903039633),(1388,127008023134358),(1389,12765709902292852490266),(1390,1139544310481829994),(1391,1013413832088191132),(1392,29319845736440270149648410),(1393,11585253399457786454071),(1394,116010759012502),(1395,87421443293329),(1396,1116994974383554617),(1397,1058470170803470504),(1398,15503908953),(1399,102815008792721),(1400,76472823218374094898806817),(1401,29319808829428677921341469),(1402,1058442131310518414),(1403,26599578080272879938953242),(1404,1711502556964552764),(1405,11806208973589042167833),(1406,133603280773274),(1407,129207382007962),(1408,133605160050871),(1409,15772385499),(1410,8264843959344669401113),(1412,129206375014545),(1413,13556654151),(1414,1693455172837998696),(1415,8302025743848535433361),(1416,15975443353523980795952),(1417,8412728727938801524939),(1419,133603280773277),(1421,10551929453568162258970),(1422,102816485294234),(1423,2515308503280075497729613917339700),(1424,1117015863494377505),(1425,542278793642921171429886263318),(1426,8670996659068152242379),(1427,297140974714950986839901093940),(1428,819754099772031030),(1430,1008893188419747873),(1431,123616834470152191827386402),(1432,1035914783297904673),(1433,73752592536779443454320793),(1434,1589803657770450970),(1435,11585118263981107462186),(1436,1697892797673570336),(1437,1058469622188777682),(1438,824254950418817166),(1439,133605160050847),(1441,127008090284242),(1442,10671497359),(1443,136354945843415),(1445,133605831123122),(1446,32040223946946570214768650),(1447,13651153631026661310546),(1448,1292583126337929242),(1449,9335079442422691332250),(1450,123617277192009961460531234),(1451,702640711069343769),(1452,4612172457219889520669),(1453,9335061411529963667552),(1454,8966144560948835467414),(1455,1765467133854670854),(1457,127000640020519),(1458,1135011021960126620),(1459,37783211921949166131413024),(1460,133603012305055),(1461,93696068076206599713513494),(1462,10551929453568162258958),(1463,34458075464566542386429992),(1464,12618509773210991083542),(1465,299616249518986732073845473305),(1466,1089970077414260850),(1468,8412701700842472407194),(1469,12618482751613226860566),(1470,1135036313882026188),(1471,118207567044691),(1472,12765709898993713274909),(1474,1121496924475826326),(1475,9530122315),(1476,684626315714240545),(1477,1053962172861112479),(1478,1117015867252408409),(1479,972895731106177177),(1480,1026942225639629000),(1481,1094498968963571890),(1482,309521584070553915114117136413),(1483,118761685827735),(1484,9150404794861318774800),(1485,111838699131638170830815282),(1487,1040432681274695830),(1488,623996742166823858302160109778),(1489,1094504467595583690),(1490,1040450275608436886),(1491,1139544311555875029),(1492,1139544311555596466),(1493,1026941125859541149),(1494,1040455772025569454),(1495,222108463186019),(1496,16376553698),(1497,13960298511),(1499,1544751716363321358),(1500,1589806406348177440),(1501,1819510327235371014),(1502,127008761258150),(1503,76473524203656097062863002),(1504,1135043461982617789),(1505,29319845686869884500394006),(1506,133603213525146),(1507,11806208973588706598929),(1508,1139544311555645621),(1509,517249969341432039186687935647780430217282),(1510,101167352111263),(1511,96718677800186443045756969),(1512,9298140877039728304144),(1513,7969822188495894134929),(1514,14430118089),(1515,8523422706478744264861),(1516,8301958157414907936913),(1518,9298140883638609731611),(1519,1026942225773822109),(1520,8634112174271495528607),(1521,9298167939323516395550),(1522,1121529913046376658),(1523,1121521666105204940),(1525,1121521666105114777),(1526,14765744330),(1527,11806479192865622130720),(1528,133605361270971),(1529,11806479192865622065184),(1530,16711868617),(1531,127008761372838),(1532,102816619479190),(1533,1135041812513849533),(1536,12765561280206010277919),(1537,1134992875521056829),(1538,1040455773166420142),(1539,960671696029296940649682370594),(1540,129207784661162),(1541,126456119107681),(1542,1121529911972421813),(1543,981870488190181403),(1544,87421711761553),(1545,111829918476942290041921591),(1546,76171477324280667164786838),(1547,11437499272096421175334),(1548,15369691238),(1549,127558852821207),(1550,986376289995956369),(1551,27808651527885493341773846),(1552,127558852731046),(1553,14765744333),(1554,12987052816778589241376),(1555,9530122311),(1556,1035907086716248113),(1557,134156727582907),(1558,15772377181),(1560,120960977641626),(1561,133605428519069),(1563,12349530278),(1564,16376553623),(1565,12617969311018801094687),(1566,2435123348914091147270),(1567,837756402579406875),(1568,26296202859679909463449614),(1569,986391134678106271),(1570,15704997946),(1572,118209782366374),(1573,98967590600768),(1574,9298276039463032791218),(1575,102815008759950),(1576,1035920284480430223),(1577,114910240571529),(1578,1094503917571063974),(1579,1094503917638443174),(1580,102816753819818),(1581,284752808613717738307371589654),(1582,101716571013289),(1583,127008760971335),(1584,139100771688618),(1585,837765749569536142),(1586,1139539913509134509),(1587,1139539913509036205),(1588,842269349196808334),(1590,1013397337601654926),(1591,118208238706845),(1592,309519768837001462063827255318),(1593,1008893188151312417),(1594,103366643630231),(1595,129207784521915),(1597,120410080772283),(1598,1026944424327389329),(1599,1053944579802652841),(1600,65289410557456870878118033),(1601,990912328639144093),(1602,1058472916629209118),(1604,74960116241692341310070841),(1605,968389379210002462),(1606,8966176092744169758924),(1607,128104850071694),(1608,8634112174271495725198),(1609,9298167934925336166493),(1610,3911052058432744284170),(1611,1103511113872875695),(1612,71032804604058107328569498),(1613,29319845686888028321480733),(1614,9298276039463032750258),(1615,1058469622188466321),(1616,120410617364573),(1617,1058471271455735950),(1618,1053965468711075873),(1619,133602945056927),(1620,11812552863),(1621,515043205641529215043431448602),(1622,702614872478982169),(1623,1117019716348870822),(1624,96218006151313),(1625,12802603403636021887036),(1626,14942200505962955137030),(1627,114362498277521),(1628,27808651527870649867649046),(1629,1135036313881641130),(1630,1116991675178483832),(1631,846818694760842776950768074774),(1632,111829881506892948957519927),(1633,129205234262191),(1634,1121529911972405426),(1635,12618117935304398225478),(1636,8412728729038313152669),(1637,124806650757288),(1638,1135040155125457008),(1639,9298249004116675018845),(1640,9150404784419448447030),(1641,68915671624569631903293594),(1642,36574286124867380379582496),(1643,68613513974664914764382374),(1644,1135036313881682090),(1645,100617059295386),(1646,1040432681274720431),(1647,120406858768467),(1648,1040418382992457758),(1649,11437499272096421175318),(1650,8375664084311025746090),(1651,1139513522210095258),(1652,128655344058510),(1653,96768767647783),(1654,963853886832238615),(1656,7896044219949998620695),(1657,9187573048776301314216),(1658,981871586695659553),(1659,1008905284121591904),(1660,1035926881885814886),(1661,10588822941716789379103),(1662,1135043461982658745),(1663,11806208974138932191257),(1664,9298212975316300472413),(1665,134156727550135),(1666,37222765377683665702790216475523317904),(1667,114910240563337),(1668,8486213926217247629345),(1669,1040455770481967273),(1670,14497276083),(1672,1396207703839670327),(1673,122407096840672632358789126),(1675,1135036313881764015),(1676,842260002139545633),(1677,73148535122020941823205399),(1678,10551974491763392094230),(1679,123315045737123898500644930),(1680,1035926881885814897),(1681,83570400698401),(1682,73148535509330511857377295),(1683,711652310518341665),(1684,8264852999535111446559),(1685,98967590600816),(1686,981883686357368922),(1687,810742502202146832),(1688,1134992875521319005),(1690,284753715345052498618726211606),(1691,9298140900131283918875),(1692,11584825526706189361181),(1694,127008090284182),(1695,86446239585456102966550550),(1697,963853890657984601),(1699,7896044216647773003834),(1701,120408805474463),(1702,1099011915513651410),(1703,11843354684208932642848),(1704,1053965468308422689),(1705,8043618171438351753274),(1706,129207314751630),(1707,9298226495469085237418),(1708,8486484144393913065499),(1709,138554170458236),(1710,12987070831177367224352),(1711,128658297012282),(1713,708174849198727253695167913998),(1714,8265082709507742761102),(1715,74961665921321318558793817),(1716,1053944579131293735),(1717,981871590654828571),(1718,118210050850999),(1719,12617998487),(1720,133605092688055),(1721,136355146301553),(1722,15436316700),(1723,15503655095),(1724,16644915320),(1725,128657893761120),(1726,86871619936289),(1727,123155504037921),(1728,2398346975798534291481),(1729,284755528844466903997535723542),(1731,87421510402193),(1732,833266547921461360),(1733,1008926173902356513),(1734,7932928700348474990728),(1735,945838393240854617),(1736,68726993428539),(1737,981868287690743863),(1738,56825306493165181198278796),(1739,1058448729051619482),(1740,66497856766229733121884193),(1741,127008962429102),(1742,123155906789409),(1743,7969961801733878521992),(1745,127005875363897),(1746,96722736381154319414001696),(1747,27808651491857247890653213),(1748,1008892085954682913),(1749,1116992773749678110),(1750,8264961087019841667105),(1751,139104529899677),(1752,129758144315579),(1753,11621863147636018077725),(1754,819742003264143393),(1755,1040451924875935949),(1756,1121523316110844108),(1757,9187519005580034916497),(1758,8929205985121317691485),(1759,136905438937184),(1760,118208238706830),(1761,309512515282083774287235506190),(1762,15503646777),(1763,11806956639297712128032),(1764,16980418656),(1765,8928872712701510950961),(1766,10551803340134145040398),(1767,100617193644201),(1768,127008291610774),(1769,37887480728195765903539943364824760456),(1770,6936818032816577216652),(1771,10588822942266880737311),(1772,547232368480420023590592848008),(1773,66498631664601462463430801),(1775,8929205979070312210459),(1776,129206643695786),(1777,139104462192736),(1778,103372086783084842277404694),(1779,8117288054694379421836),(1780,11745362079),(1782,128657491804302),(1783,11141234737),(1784,8671005645374336917646),(1785,26297162157928485549760526),(1786,1040455772025577647),(1787,215419400557778545337688121373),(1788,11812552870),(1789,12765664862997775466522),(1790,15772115115),(1791,1302671),(1792,1121521663957368985),(1793,93469159850033),(1794,127005875323022),(1795,15503646887),(1796,10671571094),(1797,128655344214185),(1798,11409866894),(1799,819738700904136727),(1800,129205166981262),(1801,12765664863547799822362),(1802,123155906756641),(1803,126456052400270),(1804,12684992654),(1805,4543799548086983461980589080707103),(1806,8264843959346414444571),(1807,8670996634326321684648),(1808,12618117929806504124441),(1809,10551929459065653248025),(1810,11806974655895244832800),(1811,129207314825370),(1812,8043465012764586795031),(1813,1121529910428868763),(1815,8486322025807343861928),(1816,71032915325062643619332300),(1817,12987016787981905428497),(1818,12765583798203610259485),(1819,940939006552453628518105317402),(1820,1026924631440031901),(1821,86444911428887246354432014),(1822,123314123386405015691821122),(1823,1058448728514576535),(1824,117269494288329120636485649),(1825,11806208973589243486237),(1826,111611974221965),(1827,1008923974476628057),(1828,11807051200049633951776),(1829,15503777878),(1830,1062978719843836079),(1831,4421850053658601821823194192150550),(1832,7505115550092362133623752429551632),(1833,127005875388566),(1834,12617969311017995788313),(1835,12618009843414642122777),(1836,2535585955985303143781221217329166),(1837,133606166683831),(1838,7505105637502890508614596360028190),(1839,8043600154838469697559),(1840,102815948218510),(1841,5111707018198229804413790208655390),(1842,136351656575033),(1843,1135043461982658740),(1844,96718677800160054364004384),(1845,37781330205429360616488985),(1846,86871082672158),(1847,68916704736807853516595336),(1848,1135009371148263485),(1849,129207784546491),(1850,1916992),(1851,120408268595264),(1852,284753715308100463677694885914),(1853,138553901154417),(1854,16913318012),(1855,777502515926371432365142917146),(1856,1121514518809354390),(1857,1094495670428696791),(1858,139104933011611),(1859,64475265903537215234865257122017591328),(1860,6641625099887354978334),(1861,981871589849776161),(1863,711654510548230177),(1864,702645112874147868),(1865,390660774542806199975480254115423709274138),(1866,284754017687192385712879280150),(1867,133606435250331),(1868,1094492921246458006),(1869,4543710409148386094868209466605594),(1870,12987503185538090008593),(1871,133606435151936),(1872,8302030249094074794017),(1873,1187983),(1874,86871083188257),(1875,299616249518986732075724759071),(1876,916113412467674390415538610231),(1877,15704399936),(1878,14698143808),(1879,12765556771658043711519),(1880,128658297323616),(1881,4908897768978080221745797618941974),(1882,36574175444400737622425625),(1883,708167595791306962263798898753),(1884,309512515282083774287235506198),(1885,12987516713378798632992),(1886,15772377239),(1887,125904685858849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df405e8de90ecd 0x104c1d581a3026a 0x28c406741a38eda 0xe7603980690f5e) (w 0x1eba1d5ca310f5d 0x1fe1ce807700fe 0xe7617c85690bb9 0x336c03889b91ae9)) (q (w 0x39c452b43bb8156 0xeec3b344458f06 0x4d465881528777 0x1e043ba837b0ece) (w 0x2041dd87870346 0xf8c738437b8eda 0x10c48a813514ae 0x1c0c3be85550ef6))) (q (q (w 0x1d9c1bd85f30f06 0x9e43bf83bb0f0e 0x1db40d180810f02 0x1dd42f9844486f7) (w 0x1e0413c877f11be 0x1dea1ddc1a30102 0x1e0c381855507c6 0x9e446f87750be6)) (q (w 0xeec0d180810f02 0x35d20d1c76d0efa 0x3a443c380a1173e 0x2043c081a30502) (w 0x250a0d1c7670eda 0x1d9c05e80411c96 0x367409c877d1aea 0x68e3b6837b0346)))) (q (q (q (w 0xebc59d83a31c61 0x15c42a284cf0aee 0xdee6ab853484f3 0xeee2b085670d9d) (w 0x35321f1c97917dd 0x85441044458b92 0xdac18c44498e72 0x15a604688d08a2f)) (q (w 0x145e1938c190a2d 0x116a04ec1690139 0x67c44845718d7a 0x89a2c1c5590402) (w 0x161609381230072 0x16460b78dcb1049 0x1fca2f2c2151139 0x22401a89b91a36))) (q (q (w 0x19d44608123024a 0x2ea2fdc82505fa 0x44406a46518092 0x1b3e2f888a28d47) (w 0x1b562178eb51049 0xa045728d8f11bd 0x67c412857b0142 0x223c2f888a3009a)) (q (w 0x1c0e3eb889d0aae 0x1074390c63d1095 0xa2c46f47438826 0x1c0c3f98743104a) (w 0x228c02686d50ebe 0x22742ab888f0be2 0x2292381cde30dab 0x155444e47519b7a))))) (q (q (q (q (w 0x1b434c4767912e 0x9b234cc7d70ece 0x346c56a4771851e 0xad43f9866d1382) (w 0x81410381c1033e 0x36416b81350fae 0x1dfc40688a50962 0x8842fd47d98f42)) (q (w 0xbf433a88e50566 0x82c06c82d70fae 0x4d43ec84b1104a 0x20343bf87a1114a) (w 0x152432986e48bf7 0x6401585230386 0x70e08485e103b2 0xbf402085e50e79))) (q (q (w 0x37344608675104a 0x1f5c3d085fb006a 0x20343bf82d7026a 0x26fc0e145e5914a) (w 0xbf441241c38c5a 0x118435f867f0bf7 0x95442e8ccf01ba 0xb5c09a8389069a)) (q (w 0x225c10587d70086 0x194e452877f0aaa 0x374372cca310b9 0x32523ecc88101ae) (w 0x11840ec80190056 0x26244f38109056a 0x19dc2fd40198c5a 0x3d4651402b826a)))) (q (q (q (w 0x2204015801910ba 0x10c44b87d9026a 0xfa448e41d98fae 0x1cf40ec8475199e) (w 0x155444b865300ae 0x22943bf82d70416 0x225a0ecc7d70086 0x1f442fdc5550fb2)) (q (w 0x5a4412873d042a 0x194e3eb8043026a 0xad41dd89890055 0x21b424585fb026a) (w 0x76410281c10ca6 0xb5c3eb8043113a 0x1794452880d0efe 0x7662128e548057))) (q (q (w 0x1e82131c2a504c5 0x1f5c01a8043024a 0x133456681e28bcb 0x2c2423a8dc70bea) (w 0x1cf42f0888f074e 0x8542b08557112e 0xbec3eb88810aaa 0x28da2fdc89d104a)) (q (w 0x2bec1068003006e 0x1d7c39e81250246 0x58c0b6816f0f42 0x21fc41b87b90056) (w 0xbec0d485fb055a 0x23944e086750e22 0x1f4416882b50cda 0x21722fdc5d7104a)))))) (q (q (q (q (q (w 0x194e23a847b1606 0x1ee62f28d1b0245 0x3bc2aa8aff112d 0x122c23d877f10ba) (w 0xb4444e83bb08ea 0x17ec43688250fa2 0x98e04282628fa3 0x225e3e887031149)) (q (w 0x2dd20fbc29f03ed 0x72c4f78a3d04a6 0x7dc5cf492f8fae 0x23c04b875f0fe6) (w 0x20320fbc7d70112 0x1f5c0e081cb0bf6 0x1fcc0e389f88bf7 0x2b4c04b81f7006a))) (q (q (w 0x21b409087d71d66 0x257612889b89263 0x330a217c42f0d9d 0x10bc3af496785d2) (w 0x36945f7880c885f 0x2766145804d0fae 0x1f5c1cc8cb70e79 0x67c5fc4a0b871e)) (q (w 0x28de0cf8c0a942b 0x25ce10389730715 0x298e3eb80351ac5 0x14ea330c28b0cc1) (w 0xbf2540c999156e 0x1afc33f88251402 0xd341ab885d1c6a 0x1f5c02182091502)))) (q (q (q (w 0x3f4156820b009a 0x1adc56d40fd8ece 0x1f6c46f46b797e6 0x27e42f8889d1146) (w 0x1adc45284b1085e 0x20943eb8043009a 0x2a041a6835710ba 0x82c3eb80430412)) (q (w 0x3f43bf862b0ece 0x3f602688970382 0x1a64217c0f313b9 0x2a8c44e4a018fae) (w 0xa2417f867d12ee 0x1dfc608873d104a 0x1343eb80430fb2 0x203407e80d70416))) (q (q (w 0x212c4b887671402 0x27c05687f30ebe 0x1f5c4ee84b50156 0x280440680fd01ae) (w 0x2ec02484be81fb 0x25c4331862712ee 0x2684144884b04da 0x22405587f3015a)) (q (w 0x64c3af84b5009a 0x1f5c07e8043040e 0x2774608873d104a 0x225a024c7d701ce) (w 0x2034024877f0fb2 0x271c0e0804d0396 0x1d9c07e87d70086 0x4c4381802a8093))))) (q (q (q (q (w 0x27c500862b0086 0x1ac2024c0490fae 0x38c37240bb8692 0x3fc01a8a4b101a) (w 0x1343eb88811636 0x1fcc3b380490f42 0x17da07fc72101fb 0x330c0e5892f18c2)) (q (w 0x1b963b384b50fae 0x38c3bf8c9910b9 0x110c372880d01b2 0x25543af88e90882) (w 0x1e840268881024a 0x212c3f987670092 0x1ee207ec0ff01fa 0x1344408ca31bbe))) (q (q (w 0x3f401a8a4b101a 0x1d9c02487a10fae 0x1b5445240fd8fe6 0x8140e080ff8fa2) (w 0x229236ac04d0fae 0x2a8c0bf87430d9e 0x38c36a80410e7a 0x1243d0804d0fae)) (q (w 0x3a7439e46cf913a 0x328c1ab804108de 0x1b5602687d71102 0xb24020823d1049) (w 0x1b3c4068cc31496 0x1f5c44e86d510ba 0x1b1c33a8767009a 0x212a07ec0fd1182)))) (q (q (q (w 0x2240fb8ae515b2 0x10439e8215140e 0xa0401a81c7113a 0x15ec41282070402) (w 0x1343eb80fd033e 0x12c43b380490f42 0x24742f8875081fb 0x38cc3a184751146)) (q (w 0x203211ec04d1546 0x81452581c101fe 0x227411e873d0082 0x1ee446086c700e6) (w 0x1ac03889b90fe6 0x3f406b804d0fae 0x1d9c02487a10962 0x3acc4988d2481fb))) (q (q (w 0x12d4026888115a6 0x155c44780490f42 0x7dc4d640ff913a 0xc9c39e884b0432) (w 0x3fc50583990636 0x1243d0804d0fae 0x22742ab888f01fa 0x8640fb8a3281ff)) (q (w 0x2f2c39e884b0e36 0xe541cc84b70c7a 0x21fc41b855f0722 0x3f402487a1009a) (w 0x228c2f888a50826 0x223c3eb80ff0e86 0x2f0a11ec89d0aae 0x1243d0804d0ca6))))))) (q (q (q (q (q (q (w 0x1d0c45185f1114a 0x22742ab888f01fe 0xa8c2bd423d847a 0x212c4b880970fe6) (w 0x228c11e80891a7a 0x223c07f84130e86 0x12d43eb889d0aae 0x19ea07fc0490f42)) (q (w 0x38c42e823d86ae 0x1f5c0f6861b101a 0x35c07e80490f42 0x1734373439581fe) (w 0x34f419381fd0a12 0x223c0fb884b12be 0x1e843eb88810aae 0x2241ca80fd0092))) (q (q (w 0xd44b241f7913a 0x94c5ba8975104a 0x72c30d82c70592 0x1243d0804d0fae) (w 0x3fc06b80fd0416 0x14e20fbc1f7072a 0x7ec24f84a10aa6 0x21741ab8ca308de)) (q (w 0x203406c80e30efe 0x1f5c440839503ee 0x35c07e80490f42 0x309c25f404981fe) (w 0x23044d486c707fe 0x390425f40fd8c6e 0x19f44eb8977090e 0x1d9a07fcbf305a2)))) (q (q (q (w 0xe7c46940498092 0xc9c31e8a8303ef 0x212c024886d1102 0x36fa0fec89d06fe) (w 0x2304251437f8092 0x1d7c3d0867501c6 0x5b40b18bf30e7a 0x134015859102de)) (q (w 0x2294406804910da 0x35c2fd82088057 0x22045238ca3156e 0x124436804d0fae) (w 0x11cc75e8ae4872b 0x179453180d7033e 0x2fcc33a88c1072a 0x327c2a2873d042a))) (q (q (w 0x1f5c024886d06ae 0x2094452880d03fa 0x1e821cac89d009a 0x1f5c06b80e312de) (w 0x23042f28208890f 0x1340cf8dc70cea 0x3444098449f8fae 0x24f42f287a10412)) (q (w 0xa2c33a88c11336 0x17ec24f87f313b2 0xe5442e802b090e 0x134452882505a2) (w 0x7f43eb804910da 0x22741bf88a3101a 0xae024886d0be6 0x87c2d789470f41))))) (q (q (q (q (w 0x24b44ba8a5b0326 0x23044cd8a631496 0x228c4ec828b0cea 0x12443687f30bea) (w 0x2094452869903fa 0x12601587d70e06 0x2e7a026c1ed19c9 0x1a64024819f19ae)) (q (w 0xac3818d170396 0x1f5c0158cc30fae 0xb02015c4b10ece 0x67c1008cdd009a) (w 0x205c1da83008093 0x278c09f8ebd0056 0x8640f8834d0e56 0x1363c680350cf6))) (q (q (w 0x205c6f280e3176d 0x16242128e2703e3 0x312c14e825b104e 0x1e3440a874d009a) (w 0x2ac03780af0142 0x80462e803500d6 0xf4c3fc819f13f2 0x1364dc808919ba)) (q (w 0x20520fecebd1371 0x27b40f8437f9522 0xf4c3fc81fd06fe 0x1bc0cf8c490112) (w 0x2843a680ab0f1a 0x23421bfc0351372 0x2dcc31d84751b32 0x205c6f280e30d62)))) (q (q (q (w 0x20543a684250f1a 0x209c6a681fd0056 0x64414e825b0b3a 0x18c1bf8207036a) (w 0x2ac037806b0142 0x207402681c71892 0x2241e987f9033e 0x1832026ccdd1372)) (q (w 0x205c22784711d42 0x27dc11580350636 0x31742678531040e 0xaac35981ad037a) (w 0x1c403a806d186e 0x134110819f0462 0x23c09080b30056 0x27720d6c5b9102a))) (q (q (w 0x6b43c6806d00e2 0x23c0f841ad809a 0xd40218e270f1a 0x30dc1508c4b18c6) (w 0x67c118807100ea 0xf4c40a804d0ff2 0x205454881ad104e 0x7c61da81d6835b)) (q (w 0x10c713878d102e 0xa8c19489f9099e 0x1c403a8c3703ca 0x147c0cf881d0462) (w 0xac02682210ff2 0x20543e183d31b9e 0x7f63e181ad0e9a 0x804128829f1c3d)))))) (q (q (q (q (q (w 0x6b43a681fd0af6 0x1f0c026819f103a 0x7f611f804c835b 0x1b4115cae515b1) (w 0x67c02681fd035a 0x29b2026ce750f86 0x16020d6c5890b96 0x15543ae41fd809a)) (q (w 0x155c3ae42ab8eb6 0xaac1a989950eb2 0x10d43ab8a830746 0x155c31e875886ff) (w 0x1d1a1bfc37f0eba 0x315401543959962 0x11dc23c89ca87a7 0xdac0178924889f))) (q (q (w 0xe5469344718742 0xe5609a85110eaa 0xaa243cb930055 0x196c3a9449f8c9e) (w 0x1cfc501886e8947 0x1d7404887f08963 0x1d4c212885e8a13 0x14461ff8401076a)) (q (w 0x21ac28481031c9d 0x1796046837e8b23 0xaa2c5c58b0055 0x179467645fb92c6) (w 0x18362c988908bcb 0x286c51e82e30321 0x2e041a6820b114e 0xb241da8dfb05fa)))) (q (q (q (w 0x22144f689090056 0x279c33a88271af2 0x1fd458d86351182 0x22444b689b9109a) (w 0x1e0442f80c511c2 0x3cc07680f90f46 0x35c039806b00e2 0x48c07987a28c9f)) (q (w 0x49c3d1465381ae 0xb1a34cc0350086 0x94c33a88c10ca6 0x296c1058cbd05fa) (w 0x94e41382c9040a 0x8040c98a8d04dd 0x193c4b2860b0416 0x10c34c87a30c6e))) (q (q (w 0xb243fa8253006a 0x160c44c4253904e 0x193c4b28d970416 0x160e01a80430f46) (w 0x2264460865313dd 0x8bc17e85590cea 0x27e452d820b1122 0x209c1298583040a)) (q (w 0x193c16288850592 0xd42ec8964845f 0x80441381450416 0x10439f80430f46) (w 0x2b64426425394ba 0x1fd4163809700ea 0x94c0448921173e 0x193c02187a318ba))))) (q (q (q (q (w 0x39cc2c9425394ba 0x21343b080d111d2 0x19c4428097011a 0x4fc06587608b07) (w 0x198c4e08699026a 0x1b4033858304de 0x1e8c62e82c70442 0x64c020873f0086)) (q (w 0x66c26c88910362 0x1fd452e864f178a 0x2132129c2530332 0x31456c822f012e) (w 0x7b417287a31c5e 0x1d465e87f513ba 0xb1c58e823b00da 0x316129864f1212))) (q (q (w 0x2c7416282e71979 0x94e0e580c4845f 0x229a2c1cbc50055 0x179c5e045938be6) (w 0x13dc2c38b4b15fa 0x7a472245d98482 0xe9c061805d040a 0x3afc09c804104c2)) (q (w 0x367409b8009026a 0x193e2fa8d9c83d3 0x6fc28e81bd01a9 0x279c4df8e36837b) (w 0x1a661ca874c8ca7 0x86410d85131d11 0x1cdc0a2881e8a27 0x1e944a6878a8d67)))) (q (q (q (w 0x3adc41146cf8f1a 0x1c8c0a0871e8dab 0x55c0a287448dcb 0xb4415941578dca) (w 0xb8466546e581c6 0x2e842d58d4c8dcf 0x8a414180228b57 0x278c01540238352)) (q (w 0x1c7e4ef82b68e07 0xaa1e2c3c50055 0x169401542398472 0x16a62d4802a8b4b) (w 0xaa2c3c5870055 0x135401545898b12 0x16d62b785b489ab 0x136a120c2410055))) (q (q (w 0x169c01544db8ade 0xa6014802a8b4f 0xaa1dfc3bf0055 0x15bc1e643c38786) (w 0xf2e1e5802a879b 0x16c21e4c3c90055 0x168c01545b18ade 0x8fe11f802a8b47)) (q (w 0x1362390ca6f0055 0x2b7401544d98ade 0x1d0e5d0802a8e7b 0xaa3a2cba70055) (w 0x2da4015474791ce 0x1d5e5a5802a8ea3 0xaa3afcba30055 0x2c0401547679762)))))))) (q (q (q (q (q (q (q (w 0x1e865f8802a8eff 0xaa3dccbbf0055 0x1b5c01547c39172 0x1a16342802a8daf) (w 0xaa3e8cc330055 0x27c401547d7930a 0x1fce2b78bfa8fb3 0xaa228c56f08a1)) (q (w 0x30ac015480d95fa 0x2096626802a902b 0x333241bcc9d0055 0x2ea4015484b8ade) (w 0xd162b78344909b 0xaa42ecd030055 0x2a94015486d981a 0xcee19d802a90ff))) (q (q (w 0xaa440cb5d0055 0x30e4015488f9792 0x8ce119802a9123 0xaa2a3c5470055) (w 0x3c40154897942e 0x1b36366802a81e3 0xaa16cc2d90055 0x3534015483d907a)) (q (w 0x1ad635a802a913b 0xaa36fc6df0055 0x1c2401548a39ae2 0x185630a802a8e13) (w 0xaa27bc4f70055 0x23f401548a5962e 0x2386491802a9173 0xaa11bc2370055)))) (q (q (q (w 0x2cfc01548a99152 0x23f654f802a91cf 0xaa491ccc50055 0x38ac015492599e6) (w 0x24c64f6802a925f 0xaa4aacc570055 0xd7c0154045808a 0x258e4ea802a86bf)) (q (w 0xaa0e7c1cf0055 0x2f9401549719cb6 0x271e742802a930b 0xaa4eacdaf0055) (w 0x15bc73f49d99d06 0x10c6218802a93bf 0xaa481c9030055 0x323401549e39d2e))) (q (q (w 0x27c674f802a93db 0xaa2b7c56f1081 0xb7c01547d38fa6 0x210674c802a85bf) (w 0xaa07dc0fb0055 0x6ac01549f7956a 0x1116222802a8357 0xaa500cca70055)) (q (w 0x176401541ad835a 0xae2d5802a8bb3 0xbf22d5cb990e55 0x25044054a0383aa) (w 0x285e021895e9417 0x2e52217c0ad085d 0x104c2ea4a338516 0xb5c29282b494b7))))) (q (q (q (q (w 0x285a292c0dd090a 0x36cc36c481d903a 0x2076056881c8db3 0x1032531c13518dd) (w 0x2d5c1bf843d00e6 0x4c401e8a6302a6 0x29b609a80ad025a 0x12ec1058aab0da5)) (q (w 0x266c67149d793ae 0x107442f4a6f8cea 0x2dc25e4a8190a2 0x209c3c0847d014a) (w 0x203c44187bb10de 0x24ce4998858950f 0x28ba4dac9b50251 0x56c1ca4a8d806a))) (q (q (w 0x2a466258cf7072b 0x78a4a3c9470011 0xf41034a9b82ce 0x1f7a54fc19b0436) (w 0x2a9611685f31b5a 0x1da43ef813b091d 0x2b3435184cc9553 0x2aae03e8aa88d47)) (q (w 0x4d4555804b01a9 0x2ad604f8dac9557 0x2ca255bcbd91599 0x33256ec1b504ae) (w 0x4d404f8afd80fa 0x133257fcaa90096 0x21c0888b0198fa 0x38c659845e8223)))) (q (q (q (w 0x1c3ee83b505a2 0x1f940518d6f1122 0x133423a8113092e 0x2a943fb8c7d129e) (w 0x44406687f50fbe 0x44e09a87eb1552 0x44c25283a70999 0x2bfc3c48dad0bea)) (q (w 0x2aac55481350fbe 0x12946f341138096 0x44c55a8aa9026a 0x182252caab017e) (w 0x31f46ca8a2715ba 0x27c6d6806b0bea 0x2fc55481350fd6 0x2aac08987df094a))) (q (q (w 0x2aa4025813515fa 0x2fe22987e680c3 0x24dc089c04b0999 0x4d43f5804f017e) (w 0x13e03080111552 0x33a05fc2570551 0x4d402e84c700d6 0x95c02a811284af)) (q (w 0x13c007810b017e 0x4449b81350bea 0x1563f58aa900c2 0x24dc04380c71601) (w 0x14436140bf8022 0x1460088937005e 0x14408f8055022d 0x4d43f58937017e)))))) (q (q (q (q (q (w 0x15603080111552 0x4d43ef89351b59 0x13e02a804f1552 0x13e027822d1b69) (w 0x17c01781b50d45 0x33202ac00f00b2 0x1860178acd0222 0x8b43c481410fbd)) (q (w 0x2fba05fc04f0e92 0x31e05f87df03c6 0x42e0448d3d0c99 0x23446fd80031969) (w 0x1b6c3ee88f901c6 0x15dc26784d11a2e 0x9e400387e5076a 0x17d43fb8cd10c7a))) (q (q (w 0x23044c18a230be6 0x2fc3f587e10f52 0x13b4025822d0f12 0x1efc2aa81e104e6) (w 0x15842ee41118fe2 0x47e1688bf30227 0x1f40b6806d019d 0x3b414081e313de)) (q (w 0x334408f87dd1b4a 0x17cc2fa87f70fbe 0x1efc0f0804b017e 0x44438886750fe2) (w 0x1d2455980c68223 0x83c4a440c7817e 0x1b945f985a1179e 0x18d446089890cea)))) (q (q (q (w 0x209208fc0bf0fd2 0x2242cc80cf04e2 0x47c47c88d1006a 0x38c063816d00fa) (w 0x18f400381ab0fca 0x7843f684d50f7e 0x1fdc3ef804b0aae 0x1e2405f87f10be6)) (q (w 0x1fd43ee8111045a 0x13543f640c78bea 0x7842ab87bf1a2e 0x135468b411f8fe2) (w 0x31c2f9811e8357 0x28b467140c78222 0x129c2f7411f9826 0x1dac0aa880084af))) (q (q (w 0x387442842718ff2 0xaa606e885e84f3 0x114e1458b390b81 0xf52154c2a90f01) (w 0x1a5c37d834f0a4e 0xa2403c861d0c42 0x6c12583b30516 0x1bac23086e906c2)) (q (w 0x1bcc33a8109020e 0x19ac472862f0d7a 0x37416782b30cda 0x22f4398401b8452) (w 0x1abc4bb8cbf0cb6 0x41e0ad8b0480f3 0x1a640838cad1031 0xed44f5865a820f))))) (q (q (q (q (w 0x92e4f28af082b7 0x121c27b806d1101 0x1fbc2ac87ec86c3 0xd863f5836087ab) (w 0x11b4035804b10fd 0x2b471d44a5878a 0x18ec23388810112 0xfb43f384bb0da6)) (q (w 0x11d420980bf0fd6 0x1e22233c035094a 0x1c8406b812501ea 0x22c419c803508ce) (w 0x1f9c25d86d30c76 0x104c05f87eb07da 0x135a233c4a508ea 0xd841e28b431d7a))) (q (q (w 0x6421b0c46710fe 0xf841e64467991e 0xf862c784c4879b 0x129660b8a2d1981) (w 0x1df2253c6ef1d51 0xf7a263c80b014a 0x1fc450584f79222 0xf9a293c80b0efa)) (q (w 0x3cc6cb43e7876a 0x18762f884d309b6 0x24b2310c0430b31 0x17c431084db0086) (w 0x55446f462f8012 0x359c6258c891a56 0x2c7411781a316b6 0x17c42f980e91212)))) (q (q (q (w 0x237c65e40e981e6 0x2d6c09a8c4b1a56 0x4bc2a781e305c6 0x3a40ff8c4f0afe) (w 0x66c2f885f301e6 0x3a6004861d0c5e 0x3cc48481ff0afd 0x187614582fa845f)) (q (w 0x1d3441483b507c1 0x1ac433f861d102e 0xf865c5831b0a22 0xffc33385551c8d) (w 0x18be17e8675135e 0x18bc50285551805 0x39dc50c87cc8d2f 0x15c53d834d0d2e))) (q (q (w 0x82c10f81691822 0x37a40998089026a 0x6e418d80f3189e 0x10c10385030a16) (w 0xb244ce469789b6 0x1abc33a851105f6 0x78c13686631336 0x8d46278089026a)) (q (w 0x3cc65e8133025e 0x4be02187f5104e 0xe040fc805b02e9 0x2674547810f0066) (w 0x180453f84731886 0x66c6278ac51bd2 0x10c079813300de 0x15546c188688067))))))) (q (q (q (q (q (q (w 0x175420985911266 0x1ebc0408a3104be 0x854695405b8bea 0x5841708e390e6a) (w 0xb242fa862f00b6 0x3cc0cd822f026a 0x22403680331cea 0x3cc6278de90266)) (q (w 0x4bc27e831b0086 0x1a5c0cd81930636 0x226c1dd88688067 0x1964435405b8aaa) (w 0x43e72388a10eba 0x16c2aa89a10eb5 0x17dc0408089021e 0x4d411684750592))) (q (q (w 0x26742488bab0266 0x8d473b83e914b2 0x37b40798c4f1bd2 0x139c23383410632) (w 0xcc280867106d6 0x10c26d86970326 0x332c0798b1c8067 0x72c525897519b2)) (q (w 0x2852019c0430066 0x136c31040818156 0x19d430e8e76821f 0x9b4164899b07c2) (w 0x43c0c9822d0afe 0x4d42dc8c4f03c6 0x4cc71f80891bd2 0x1c019804301e6)))) (q (q (q (w 0x20607480338102 0x29dc41440e98012 0x1214709410f9ce2 0x7e625a8dc8825f) (w 0x1872117c96f0011 0x95c44443e19a9e 0xc4c16482d1059e 0x1d9a12bc4e909d6)) (q (w 0x21f2189c4eb09ca 0x63467c83e98aae 0x2994288c18f0312 0x1d9a2bfc4e709ca) (w 0x95c07189e10452 0x13ac2728e4d100a 0x272404b885509d2 0x13ae0c4818f031a))) (q (q (w 0x13ac43c855510f9 0x63c0c48c4b1836 0x64c2bf87eb031a 0x13ae27284e70a06) (w 0x6240c785f51911 0x13ac6cd4601831a 0x13ae2bf83e910ea 0x21d2317c3e91831)) (q (w 0x139c27283e90a06 0x27604e80088cb3 0x312a34bc43d171d 0x2a540c6818f14da) (w 0x139427383e910ea 0x13ac3cc81890afe 0x35c12b8a4c8d47 0xc4c040896f100a))))) (q (q (q (q (w 0x312c30081350d46 0x1e643f5818d031e 0x2a5432c819309d6 0x139427383e910ea) (w 0x305a351c1890afe 0x20440282570cc2 0x312c30087eb0626 0x17d4442818d031e)) (q (w 0x19640c984eb0f32 0x139c1f48875152a 0x1a8c0c4857f09ca 0x320a12bc3e91832) (w 0x2df443c43e9892e 0xc5c272887d0aaa 0x7e612b81f9062f 0x13940c789611a41))) (q (q (w 0x21f4273818d0312 0xa2c20e88de84af 0x15fe317884289d7 0x312c27585f11109) (w 0x21940c6818f0312 0x4aa300c87d03f2 0x2a443bb8d2f007a 0x18040aa815d0aea)) (q (w 0x62462582570fd6 0x7e4432818d031e 0x277201ec0090afe 0x25c3bb879901ce) (w 0xed44d286d90112 0x215423d8c191392 0x25843f58229062e 0x14040c9831b0012)))) (q (q (q (w 0x219427384e50a06 0xf44e6880503f2 0x13b40c7818d0312 0x155443c403d8a22) (w 0xf601e83128257 0x13a42728e4d0255 0xf6004887d007a 0x4ae46880e316a1)) (q (w 0x208a0c4c3a7161d 0x155439c418d8292 0x7e64c982fc831f 0x43e0878e710ff1) (w 0x216a12bca451659 0x4d412b43138b2e 0x1ccc5e884bc84af 0x13962b1878c862f))) (q (q (w 0x1cba273cd7b10d5 0x266400444e98c7a 0x101421c89268a23 0x2f042c44405807a) (w 0xc6601e83188ac7 0x299a2bac03d11d1 0xf424e457f807a 0x102e01e840a893b)) (q (w 0x2a0a1d1c03d0745 0xf44934597807a 0x18be01e87428c03 0x2f9a0c8c03d0321) (w 0xf44584659807a 0x1a8e01e8bde8cc3 0x12b2361c03d17d5 0xf44af44ad807a)))))) (q (q (q (q (q (w 0x1bbe01e8b788dd7 0x294a19bc03d066d 0xf45a94735807a 0xc9601e83248e87) (w 0x265a201c03d0805 0xf463e4749807a 0x1e6601e890e8eef 0x334a3dfc03d1721)) (q (w 0xf453c47cd807a 0x1fb601e88808fd7 0x1c22133c03d04cd 0xf44034709807a) (w 0x185601e8614900b 0x2c4a32bc03d0cad 0xf45924807807a 0x8de01e8236904b))) (q (q (w 0x2a22421c03d1151 0xf46644855807a 0x21d601e893690cb 0x36ea43cc03d1c01) (w 0xf46e9487d807a 0x221601e89249103 0xce2444c03d1c71 0xf40614339807a)) (q (w 0x79601e81e48187 0x188a454c03d1251 0xf45394623807a 0x22f601e8ca29163) (w 0x1a22474c03d13d9 0xf45eb4689807a 0xae01e802a921f 0x285a492c03d1b71)))) (q (q (q (w 0xf408d4927807a 0x24a601e8ab68237 0x152028c03d00a1 0xf40304055807a) (w 0x24b601e8e6e80c3 0x119a1f6c03d07d9 0x2443b8403d807a 0x1dc62aa886a88cf)) (q (w 0x170249ac58d0b11 0x1e341cec701073a 0x15dc30d8a230592 0x175c68b84cf01da) (w 0x1e7c00489f50b1e 0x44a30dc7170cf2 0x175c3c686cf05a2 0x44e3c587170cf2))) (q (q (w 0x1e7c2c783b50c36 0x2d421e81568c37 0x1e340898da50c7a 0x2f8c3b2861b0f22) (w 0x163c2eb8457090a 0x242ab879b13ea 0x1e4a05ac6790f3e 0x27d423a80b51606)) (q (w 0x1e3473682fc816b 0x20ac04b87c08227 0xc1c1848b4e88af 0x1b3e05689268c37) (w 0x35c23180f51059 0x388c15788cc8e2f 0x2942157c28919fe 0x3aba3c8c3070612))))) (q (q (q (q (w 0x1e3a493c307060a 0xf76493846307ba 0x1bbc29d80d70ad9 0xc141ee456d86ae) (w 0x143454943dd860e 0xc1c1818cc68ddf 0x1cd419f86d6926f 0x345a36bc3c506ae)) (q (w 0x155c41847358be2 0x342c0c8495f906a 0x6ac0e5888f18ca 0xf2c71341ab89aa) (w 0x1b4498488f93c6 0x115a4cbc9dd00de 0x20b456c83dd13d2 0x1e3c4988e2700da))) (q (q (w 0x155441989e3132e 0x24c63e2895f106a 0x20b435589e707b9 0x1bc1e483cb08ae) (w 0x265c3c789310f8a 0x20cc4af87c513c6 0x1bd43c888350aaa 0x115c4f48dfa87bb)) (q (w 0x25b43c7882d1056 0x35c18280f301f2 0x6ac2be822113de 0xc1c18486f512be) (w 0x1fec41a85551066 0x20ca1eec7c507ba 0x1c5c4ee47918aaa 0x115c3e0878f0112)))) (q (q (q (w 0x1abc3e28307060a 0x15a222bc3dd0d7a 0x20bc3fd878f0286 0x38fc056874f105a) (w 0x1bac2028a47104a 0xf744e087c514e2 0x115c4b683270c7a 0x7dc2cb456992be)) (q (w 0x1cb40a3882f03ef 0x15a402180410f1e 0xf744bb87c5106a 0x115c31e8413064e) (w 0xf7641a879112be 0x115e1ee80450fc1 0x20cc2b4c4d509a5 0x155c2aa88310f8a))) (q (q (w 0x16e441a83dd0fc2 0x6441c28c628e2f 0x67c6fa823315d6 0x1f1441984d505b2) (w 0x1f842ab85551062 0x20e422b883507ba 0x10c3e242338e2e 0x2ac4dc44578dd6)) (q (w 0x1c5e1ee87e10f8a 0x20c2396c5571069 0x1f1238bc72d0e2e 0x20e43a782a3173e) (w 0xfec49b8089083e 0xc1c181882b0f82 0x115a181c3dd0fc2 0xc0c1ee87e10162))))))))) (q (q (q (q (q (q (q (q (w 0x9542b687fa8163 0x118c41680f71aaa 0x2ac02189dd01ae 0x13642ac88330f8a) (w 0x1abc35e80b11062 0x15f437b86f50c22 0xc2418287170442 0x8cc1ee87e1060e)) (q (w 0xb3c69c40b1905e 0x48c06b8e2681ef 0x2652182c08900de 0x2e7a22bc63d0cc2) (w 0x143405785c50502 0x67c31e8c210826 0x15b605785d28a1b 0x18f4610850d1072))) (q (q (w 0x1abc380830317ee 0x8842be86f51446 0x20bc11983070612 0x1f844af87c5033e) (w 0x152c093430987ba 0x152e33f863b05fe 0x152c35880af0605 0x26e466e80890502)) (q (w 0x2c43c781490612 0x1f840cf882f1026 0x2c64af87c507ba 0xc9c31e84350c01) (w 0x1dbc0b186fe8607 0xc1c49389b10f1e 0x1af405883dd0fc2 0x20b4119861b0dea)))) (q (q (q (w 0x1d403887fb1c4e 0x1f0404489b9142a 0x20cc418850d033e 0x15542ab86af0e02) (w 0x20ec30d86f51446 0x17d42f988351072 0x2c411983dd0fc2 0x7fc1c540b18f8a)) (q (w 0xc443b385e30a6a 0x17d428e8417061e 0x2eb41e987470366 0x17cc41b41b389aa) (w 0x27dc0e6823f0316 0xf4c0d9819f09aa 0x8fc3ab42338bea 0x1a842f18766860f))) (q (q (w 0xc1c2fa82330e06 0xc620d9c4d50366 0x6cc26a86a10646 0x8140c2868e8467) (w 0x8fc1c2855319b2 0x6cc35088970e06 0x135411987570622 0xc62119c5f30bea)) (q (w 0x1d7c0d9832306a6 0x64401e8468860f 0x8fc11c8797039a 0x1d5c1c282410bea) (w 0x13543af83070622 0x1f5a01ec2330366 0xf429785f3062a 0x7fc00441b38466))))) (q (q (q (q (w 0xf42978623039b 0x16da183c1b30466 0x32ba184c1870a36 0x1d9c2818309110a) (w 0xf40f581b3060e 0xf626a82330be6 0x932045c0b10115 0x1b9c11b41b385c2)) (q (w 0x540f6821c83d7 0x8760ce880a802b 0x642119c7770999 0x72c4ba8c69163a) (w 0x14b43a283188397 0xf2453e424d8a9a 0x13341d38a44860f 0x399c1f98673062a))) (q (q (w 0xd5c39043098b6e 0xc2e1de830a87bb 0x48a1f9c9b316d9 0x4fc3c64417957e) (w 0x55e0ab874d0e56 0x105a28ec9071cc5 0x2ee4719452d81c6 0x11dc58f452f82ba)) (q (w 0x165a23bc0b108f2 0x16de1e289d914ea 0x161a2e9c14d0dd1 0x23a45d245e38dde) (w 0xf2420646018632 0x15341a9875e8c37 0x153626a87450c02 0x13541e482df0c5d)))) (q (q (q (w 0x227c734880a85bf 0x180645088230fe2 0xb7c30d83c90889 0x2bbc3cf42df8a9a) (w 0x11163ae8b890282 0xcc420a859b0bb5 0x26fc36384bd1aba 0x2c423d86351182)) (q (w 0x166e2f888a08a9b 0xae01585a91139 0x1ecc3cd80170ef1 0x2c4433889310e6) (w 0xd406b81ca8b53 0x48a2edcb6d1636 0x21aa30dc26b1366 0x18be23a849504ea))) (q (q (w 0x2d1a330ca2114e1 0x33a347c63d0886 0x10f40b68d9f0376 0x72448441bb80fa) (w 0xd5452a41c985ca 0x264c14488d68d43 0x12e44ed87f10da6 0xdd43ae83951ada)) (q (w 0x110c2e8887d071e 0x18f41a989950826 0x17d4435847b1046 0x1a8442d85f11142) (w 0x49431985e0872b 0x22843cf8e8f1806 0x1e9c1b4834a8973 0x300c3db84b90212)))))) (q (q (q (q (q (w 0x6a431a89bf0c5a 0x39243be88a11586 0x1e7c09288c10cea 0x19d472484b903be) (w 0x4263cf81251182 0x4f41a5c5f310d5 0x1cba09ec77d0f3e 0x282c6c043699ba2)) (q (w 0x399225cc79f1046 0x2c6c72188491d02 0x19b447289c10cea 0x1d744118e8f01ee) (w 0x1cc03580d70972 0x3bc3be80f50f3e 0x1fc407c880b0452 0x18b658d88488ba3))) (q (q (w 0x373401a823d0409 0x390c0e386751182 0xa0412d81af0322 0x24411827b04fe) (w 0x1ac35a84d70b12 0x202c3cf807300e2 0x208c747877d01f2 0x49211ec0ef01ea)) (q (w 0x21ac01a86339d26 0x14cc23a85f30c46 0x15141ab891d0932 0x3a3c11e84d90e5e) (w 0x35c43d87b71046 0x202c07a879f00e6 0x2c4077877d01f2 0xadc01a8abc847b)))) (q (q (q (w 0x14ec29981c10c46 0xd5c48e813d0932 0x1cc06b872f0a8a 0x8a407a879f01de) (w 0x8f43f880f91016 0xdcc12a413d89b2 0x21fc26b8689123a 0x1cc038806b090e)) (q (w 0x105c0e186348933 0xb5c42480971636 0x2154450873b060e 0x1ac06b8495193e) (w 0x1df407c880b0f3e 0x11d445f823d0fe2 0x7a43978073123a 0x70e07a80ef027a))) (q (q (w 0x1edc183ce931045 0x1a26058886b10f6 0x2c6c01a84991091 0x11d40e186891b9a) (w 0x4f40f4872f123a 0x1cc06b823d0fe2 0x3e440580f50f3e 0x187209ec0ef0efa)) (q (w 0x271c44f88231416 0x26e43f880ef01f2 0x70e038806b027a 0xb5c2ee85230569) (w 0x26fc33a81c31142 0x2c6c31a88c11312 0x26e4424858d0fe2 0x225437683690b12))))) (q (q (q (q (w 0x1c403580d713c6 0x202c07a879f00e6 0x4f4077877d01f2 0x1ac4dc85d08387) (w 0x70c004813d00e2 0x70e221887e827b 0x3d407781e90279 0x8f60ce870e827b)) (q (w 0x21ac147814311d9 0x104c21f83ed113e 0x233c476436988ea 0x21aa21fc89f10d6) (w 0xda43e14499892e 0x16242c683ef0632 0x28c036879f0eba 0x11b453f87ed015a))) (q (q (w 0x177a1b4c3cb027a 0x1b42fd88a11b22 0x389c4ee86ec8ba3 0x19fc15788228d13) (w 0xabe36986650c76 0x1a2403689350ba1 0x1b244df82af0f3e 0x11d43ae8d430976)) (q (w 0x202c1e5813d08da 0xabe3f883691092 0xabc2e8c09f0d11 0x1a261e5813d10d6) (w 0x389c1c583230e5d 0x2db461f80350d46 0x1a861c7879f1636 0x1edc3be8c3f060d)))) (q (q (q (w 0x21ac405847510f6 0x2fbc41143078162 0x4406a86e78502 0x1a8c03e816b1142) (w 0x230433a830711b6 0x29fc361880b08da 0x1b9a377c3cb027a 0x228400880d50cfe)) (q (w 0x1a8c03e816b0da6 0x1a8461f84bd11b6 0x202c23a86ef1636 0x2124435879f0d86) (w 0x4f453f846d06d2 0xb4474346e78796 0x236c2c288a11046 0x30fc33f863b137e))) (q (q (w 0x12f45e186d30d92 0x202c23a887b0f6e 0x60a377c0b10f3e 0x150c41182d3107e) (w 0x10545e5868b0a46 0x1b1c46d84bb1142 0xc1c4c489bf0cea 0x1a841c986351182)) (q (w 0x389c44a86ef072e 0x1e7c04b86e70e76 0x1edc43582af0d12 0x4f4236847510f6) (w 0xda4424880b0796 0xabe05885b90fe2 0x26fc169caf90b11 0x2b5439286350442))))))) (q (q (q (q (q (q (w 0xaba16bc2d7012e 0x174469142af8bea 0x17d443583cb027a 0x6344354307855e) (w 0xc1c3cf81e9092e 0xf2c09e846d055e 0x7a416b88a0855f 0x11d424b89e50efa)) (q (w 0x228216bc79f1016 0xf8450582d111b6 0xb5c43588230292 0x4f423684750f3e) (w 0xda4424880b0796 0x236c50542d7913e 0x208c30083e1060f 0x9d4369867f0fe2))) (q (q (w 0x11b423a85d1913e 0x21ac42483cb027a 0x36a415787f106d2 0x4f423688db092a) (w 0x27443ae43698796 0x53609a877d029a 0x27c300cae70e75 0x125c4358d2302ba)) (q (w 0x4f41e5846d029a 0x1b42c4414d9046 0x28a42c6800913ba 0xda445082d1029a) (w 0x11b423a88231cca 0x99440583cb027a 0x389c397414d85ae 0x8fc0048cdd05af)))) (q (q (q (w 0x5321b4c3cb027a 0x2d9a0a6c7f1055e 0x202c45083690502 0x8fc2c4858d1046) (w 0x337441e42af8796 0x21ac0068cd50502 0xabc2fd8495113e 0x212435a846d08ea)) (q (w 0x16242c6813d0c2a 0xabe1e5814d047e 0x1e7c0f481490931 0x208c15781351a96) (w 0xf2c09e846d029a 0x23f4298823c829b 0xda612086f8855f 0x258a24cc13d029a))) (q (q (w 0x1c3c2c18a3b038a 0xfbc18c832310da 0x135c53f846d0b12 0x9041e5858b0932) (w 0x229224cc13d029a 0x162423684990ce6 0xf2c0a68241027a 0x12643dc84b28933)) (q (w 0x9042c483ef14fe 0xf2c09e846d029a 0x22847328a2a8933 0xfa44f285f50efa) (w 0x11cc15784750932 0x11b42c585890b1a 0xf2c0a682411046 0x274c3cf42af827a))))) (q (q (q (q (w 0x17d44358d230292 0x4d416185ed1782 0x16241f78823055e 0x4f4236814d0482) (w 0x7a4392414d8796 0x1fac23642af8efa 0x1d409e806d14fe 0x4f403a82d68933)) (q (w 0x67c2e783288967 0x242f6cb9f12c2 0xabe157879e8c2b 0x21ac41181490ba1) (w 0xabc35184970b2a 0x25c23684751016 0x212430a87f10f3e 0x208c73288c4855f))) (q (q (w 0x17c4183824b187e 0x25c15788a111b6 0x1fc400489dd0f3e 0x1b411084b30c2a) (w 0x1d409e8e2709b6 0xabe24c8849029a 0xc1e22686a308d5 0x212431783490da5)) (q (w 0x17c453e889f1cca 0x208c3f887430496 0xc84205424b8f3e 0x10fc4768b8d0817) (w 0x1df41f486a310d6 0x4f453f814d1466 0xa2c2dc8a5908ea 0x5241f4886a887f)))) (q (q (q (w 0x10fa235c79f03d2 0x10fe450814d1096 0x10fc44f828d0e5d 0x1fc452c8d2b0496) (w 0x8ec71384db046a 0x4f44ee846b029a 0x1d4157882300da 0x4c2e780d08497)) (q (w 0x16543ae85010f7e 0xe14717889f0d52 0x7b421f80350082 0x273c0e28c6118d2) (w 0x1e7c235824b030a 0x1b4033822113ba 0x8ec3f8847314b2 0x4f471384db055e))) (q (q (w 0x24411814d00ea 0x10fe0c6879e8497 0xe8c01a886b16da 0x12663cf8387066e) (w 0x13642a285591129 0x1262259c14d111a 0xebc1e084010636 0x1abc4e0813d08e6)) (q (w 0x2ef224cc79f012e 0x2e341d1838b03fe 0x100418c831b0b2a 0x25c1d783c11876) (w 0xe2a2e7c3511092 0xfa43cc81e912a2 0x2a345b643e98f3e 0xfa4435843f097a)))))) (q (q (q (q (q (w 0x11d43cf89771382 0x177c2b9826e8ba3 0x30f44cd89bf000a 0xbf402386750cee) (w 0x208c4b9820b043e 0x2c6c5b685d5003a 0x22840f4828d10f2 0x21543df8b8d1c8e)) (q (w 0x10041ff87430d46 0xc6c19183850702 0x173c52c84750ba2 0x3a43cf80970932) (w 0xb0c26d81c50592 0x4f43db89ef058e 0x27043f88849029a 0x76058824b0d5e))) (q (q (w 0xd4418c83ef0012 0xfa45c6457394b2 0xffc2b985950646 0x1e7c04b86af1382) (w 0xd5c26d88490fe2 0x17421f4ca59029a 0x212452c83e90636 0x745d643e98fe2)) (q (w 0xc6c2ca8b8d068a 0xf0461d84010632 0xd5c26d83e9075e 0x25c357814d06a2) (w 0x126442487f10f3e 0x21aa1a2c7f11092 0xfa61c783a3097a 0x2e3427c88790ba9)))) (q (q (q (w 0x21544c085090826 0xc8c3a4840107f6 0x79c1f483870636 0x4b4621870f026a) (w 0x1d423a84510086 0xcdc1d7806f0782 0x4f4239846f18f6 0x25dc3578849029a)) (q (w 0x277438a43e9868a 0x114463a43fb80de 0x29640a6801d13ba 0xd141f4835707f6) (w 0x92c387401d827a 0x4f41f48357003a 0x8f611d823c803b 0x113216bc13d05ad))) (q (q (w 0x246fa819f070a 0x136c239823d05ae 0xb5e0a6813d1c4e 0x13cc0c985051119) (w 0x15f413789a3099e 0x104c378860b01a2 0x23ac31a86370636 0x3a9404b8b6d1be6)) (q (w 0x212403483af029a 0x4f44ee879f078e 0x17d472340d180de 0x4fc4a288eb113e) (w 0x310209fc8490eba 0x4fc06882811d4a 0x1e7c04b83af0e76 0x2124037813d13ba))))) (q (q (q (q (w 0x22c439740d1878e 0x34409fc041117a 0xcda068c13d0782 0xd04283434588ca) (w 0xc8c18f838b134a 0x11bc1a883190656 0x1cbc5078691068a 0xdc45e85fd09b6)) (q (w 0x1cec06880350072 0xebc0a687b7027e 0x27743cf80970782 0xf1c424806f027a) (w 0x17b439740d18162 0x1bc06887f1027f 0x53409e88bd09b6 0x136c037813e8657))) (q (q (w 0xd40a6813d117a 0x95c5c684be8683 0xe3c1d186c710d6 0xc8c2e7838b135e) (w 0x156444688b10b2a 0x1fc4114880b058e 0xd4418c832b0682 0x1d403483c1078e)) (q (w 0xd1403789dd0f3e 0xd445e84db112a 0xd14237814d027a 0x2db21a0c13d006a) (w 0x1ac41d1863b04ae 0x22c419185cf0716 0xb1c18c8559111a 0x8a4405846f1846)))) (q (q (q (w 0x212403a80690782 0x1bc4ee879f078e 0x136c44a83450682 0xcac0a6813d117a) (w 0x1fc44dc872e84af 0x4f403a88bd04ae 0x18cc435425780de 0x128424a877d187e)) (q (w 0x2c0c1ab898108ea 0x3a9426c809b112a 0x26e40ce821d1046 0x1d40a6887b0f6e) (w 0x1bc09e89dd0f3e 0x2c412b80410682 0x4f44f7872e8657 0x202c11480d0868b))) (q (q (w 0x34619587f1029a 0x7fc7528c5f1be5 0x27bc1a282c709b6 0x10419587f101a2) (w 0x27743cf834104ae 0x1bc1d7814d027a 0x241e3884900ea 0x22f40d08aac81a3)) (q (w 0x82c17e88228343 0x4d415881c1040a 0x236c6c888a083ff 0x262433a81ff1416) (w 0x64c137865f1336 0x27740218089089a 0x4f40688e2712de 0x53440582290012)))))))) (q (q (q (q (q (q (w 0x1654183850a83ff 0x338c39781931cca 0x19ac305825784de 0x4f40688e2709b6) (w 0x202c11482650012 0x95a183c089029a 0x34471384db0cbe 0x8a41328009027a)) (q (w 0x95e044814d1016 0xb442918ca10bc1 0x225446d88a11046 0x95c4df880b1c4e) (w 0x53411483070562 0x236c450882305a2 0x95e405813d01a2 0xa24046814118e1))) (q (q (w 0x1dc03e875d060f 0x202c0a6882304ae 0x228415781ff0f3e 0x95e09e80d111b6) (w 0x18b2157cc3f0971 0x1cbc336868f1382 0xabc3ae882301ee 0x95c3be81e9187e)) (q (w 0x136c11481ff0f3e 0x53409e80d11c4e 0xb5c3f841ff9016 0x208a0ffc0d103fe) (w 0x34409a8de908d6 0x19645a3425783fe 0x1cbc33e801d0c7a 0x8f40a684db05f6)))) (q (q (q (w 0x4f40ff8a7f1c4e 0xabe411825701a2 0x341216bc0a30fd5 0x17840ef8217008e) (w 0x19f438c83f11c92 0xcc00e86a30632 0xb5c2598595051a 0x17d42f586c31142)) (q (w 0xa1c14182890eba 0x79c15782811cca 0x1edc16182c70592 0x29fc0a684db10f6) (w 0x8f43f88a5908ea 0x7fc09e80d11c4e 0x24125882304ae 0xce0288060803b))) (q (q (w 0x227a023c5f31141 0x262c07b40618bea 0x2e1400640d19a3a 0x1ba207bc0091372) (w 0xf445f413d94de 0x27c704414d8dda 0x12ec4bb861e83bf 0x202c08181551b1e)) (q (w 0x227c50588230efa 0x314401e86ec83cf 0x187c35e8e131bd2 0x208c00e880b10b6) (w 0x9fc07980e71416 0x18020ffc07101ae 0xa7c42481ff02a2 0x208c3be827b0d2e))))) (q (q (q (q (w 0x79c4358c6d02ce 0x3cc0738071170a 0x740ef80d700e6 0x12140234151813e) (w 0x2e140f3886b02a2 0x1c406b809f10b6 0x1df400e80f300e6 0x22820a8c1df01ce)) (q (w 0x216c24281030696 0x77c073877d003a 0x7fe6f4800883cf 0x36a4411423d82ce) (w 0x6c4f984328497 0x149c1d983970726 0x104c05b88e7097a 0x202c42d887b0f6e))) (q (q (w 0x21243f8877d003a 0x275a00dc0b11046 0x22fa12bc8bf0086 0x95c00d873b153a) (w 0x35c05988231416 0x21ac0f380f31016 0x27c073823d0496 0x54442481df12da)) (q (w 0x95e1da85268037 0x1adc157c1c11c05 0xe3c53d834d1b4e 0x2a744eb80b7097a) (w 0x271c45080090086 0x282c1f0889f04ae 0x216c43d87b71046 0x74079880b01ae)))) (q (q (q (w 0x92c00d87f10efa 0x8f4435809f01ce 0x6e0ef815103ce 0x2b1a04fc19f1401) (w 0x2c9a0a8c8491a86 0x91c21184190a82 0x9ac1ff81d90bc2 0x19dc4cd89af137e)) (q (w 0xa245618a2b0cea 0x228441184851806 0x21ac0b185f30efa 0x4d4424850902a2) (w 0x2e2c6f4831b064e 0x1d7400e885b112a 0x2c404f87f10036 0x5444f1899682a3))) (q (q (w 0x265c6b4846682a3 0x27542f880e7113e 0x357425d88a10206 0x1ac44d786650d8e) (w 0xc9c4248d431cae 0x10c33881350636 0x1d7400e885b1bd2 0xe3c04f87f10036)) (q (w 0x108c1ff41df82a2 0xec433a839b135e 0x12141448a1d1586 0x1df4411835b0a12) (w 0x58c1a683591092 0x29ec18d8327026a 0xf44508b8b1bd2 0xe3c0ef886b0be6)))))) (q (q (q (w 0x21ec04f87f102a2 0x6c3ae801d10b6 0xd7c33b409f8162 0x282c06e86e91142) (w 0x67410e823f0be6 0x208c3be801d10b6 0x37452086e882a3 0x37c40e0880b1416)) (q (w 0x227c14c8151121a 0x58c2fa877d1046 0x6c3ae801d10b6 0x37a409a872f0086) (w 0xa24521419d813e 0x37440588231416 0x24346f881c11016 0x1cbc021875d0fe2))) (w 0xefc77d026a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965338231586822),(3,1753174),(4,174),(6,136354878382177),(10,4219236430703426800712575876210828),(11,2535548817783202240660741470543901),(12,69288159443515199456957103638206169105),(13,10671562864),(14,1794160),(17,52174531574135881825911143057186021425),(18,8117414171977224265882),(20,139104663519338),(21,9150643533480057020530),(25,68007981018575742337949837),(30,129208120254578),(34,12550856818),(35,15100510320),(36,69823841746828046554751146),(37,14564114486),(38,15503646784),(39,100065826226209),(40,68007981018575742002372745),(41,63173310847859545213141137),(42,557135888056761243597829972110),(45,623992510224929416717212721184),(48,15100477552),(60,583961764442307556406043194347505435484182),(61,6899793938074766155806),(63,5111702066741042059649330885894294),(64,69823362131477731657113715),(69,15089589791725851959306),(77,1884267),(78,123705729695889),(79,1040427731861258352),(82,29319808829438023770046493),(84,824245603696648223),(88,67),(90,1039917390181825225978125156382),(91,58654213782778251633642296189116481565),(93,103668599058188042988945439),(94,47758325767883440792018972),(95,12214255649),(96,977377337078399129),(97,123706937647249),(98,1116995523670524024),(99,123707273224246),(104,29318849468124207614500886),(105,7969808679346279465096),(116,8523359635189951357043),(120,120960977428594),(123,824256598612557921),(125,136903627563122),(126,86745666869564125003120662),(127,528139004677211781937263213393462801203217),(129,981870488190722141),(131,123155772538913),(132,41873886874213373051508871978371203086),(133,8523368639639487447063),(134,981886980864598043),(135,138550948626493),(136,1013409982253522998),(137,11806627855084101566494),(140,623988277582909994478114914452),(141,76470461755878696518033545),(142,10604134430),(143,287236849089221411387440816150),(149,27506087995559712257204246),(151,104576695600647841765367834),(155,86871888822305),(156,86871888756769),(158,284745856257174233466464870422),(159,1053966569900990614),(163,12987016787981636984849),(166,15100919922),(167,702645112270495777),(168,557128332491731543009241006112),(169,123155772473377),(171,86871620321313),(173,34760011924706101771321366),(178,12148154512),(188,32040223802813787805122570),(189,203417369329699),(190,11812552846),(191,106390084321065885076029457),(193,14905419600110310195234),(196,1013430876934185105),(198,61579160985631),(199,128652525051920),(200,12081004712),(203,1324114368224616454),(206,1013406134097035376),(208,4766908537465174155181680744464415),(209,1277980),(213,1058472918575865970),(214,7748465774756885626994),(217,102816485187738),(221,8302003200008452776086),(222,74961997971732838896312468),(223,16644907145),(225,9187464955233519714418),(228,129205167038621),(229,1058448728514576526),(230,11476983951),(231,842273745968218226),(232,130305752514731),(233,1445724207648178236),(235,284758249185828961997027688479),(236,12618117929805699014681),(237,1414190210337841178),(238,25942769225122153660669548427196984680334556897306),(239,4665404871910629251817804806357083),(240,15704965174),(241,136351656902713),(242,98967926169768),(244,10604478497),(245,562081301574764766021884788850),(247,15704752156),(248,284758249185828964745806757919),(249,7674696810111240904840),(251,1058469622054576326),(252,11806699912678475268128),(254,1499200),(255,1310879),(257,96768433111182),(267,277328793864097631546246447120),(270,100617058910266),(274,1040432130981044275),(275,117570471193471488694116358),(277,1040449723704852630),(278,12215115830),(279,10738720922),(281,8302025743848803926161),(283,6936818041063652671602),(284,12148170866),(287,12282388594),(288,12550824050),(292,1414215499172503594),(294,76473302905780356982857842),(297,1117021912754937976),(298,129207314808974),(300,11806208971939439173661),(304,123708615549073),(305,75264635128894884081279129),(307,986399382491603098),(312,1008908581581832225),(313,15436529718),(314,12987052816778924843040),(316,8265123215508995792923),(322,123617129618052973334986786),(326,1121523315976298665),(339,102815948292238),(340,9150566931048664883227),(341,15704719384),(343,87420838486059),(348,6936818032816577257612),(361,114855701297610190408613948),(364,9187537021625127215218),(367,1058472920454709362),(374,76472675473257231524511897),(376,981871590655082529),(377,1008892088773951521),(384,27506087995559712257204238),(385,127008694263950),(386,10552596076480952533023),(387,37783174906860529969782809),(388,5111781312434714832959559896899738),(389,7933059316282608001174),(390,129205167120538),(393,15436824666),(395,871585958248666644077842006032),(396,14228750536),(399,1468229558448218118),(402,8523382168583801094294),(404,1117019716349010086),(411,120410080493710),(412,121510599196814),(413,1049459124130234482),(415,129207314882761),(417,65289705903524282327285908),(419,55616786528941771532173456),(420,130869429999517199419834399),(423,1486246156249423882),(431,1032495794575179479080858001434),(432,986406528108871734),(434,309514329630138465305336471574),(436,129205166882930),(437,13758939278),(439,10671562897),(440,1135030264956944477),(443,66498631741153310279942292),(444,15906595021),(445,1135036313881780394),(446,12550840477),(447,123709487775768),(458,75264303281175034796138608),(462,68462949890891963628448042178331508792),(465,15101231313),(468,76170997447705630625464474),(469,9298001287996704522394),(475,139103993176234),(476,1522279351986061395),(477,37783101264017565484982304),(479,120410819158130),(481,14295916658),(482,120410953375858),(484,14430134386),(485,14698569842),(486,981904030141407347),(488,126035128903319903525101618),(489,1058472919313989746),(490,128658296979510),(492,931043344219167655751412285492),(493,87971601817753),(494,1058466323384975474),(495,12765583798204147130397),(497,13023964301730452537376),(498,134705946779861),(499,103367400765086945107173401),(502,1013431426891849943),(505,11474266657253639839758),(506,604181238061297173290005241992),(513,119311441748110),(514,977399326908276878),(516,129206374768782),(517,968389382297428121),(523,18136064199188913963876374),(535,118210050777247),(536,128657290354802),(541,1008925627905581208),(543,86868935581729),(546,6899789432279269908513),(548,1053921485226065969),(550,1053944579131490446),(551,117269494288334069109948482),(553,36574286156377732552253472),(554,74961665925842512922214550),(555,127008425828554),(558,240188176272891670371462545434),(563,11437526309087280939033),(564,1044962122311000233),(568,7563885732483159957646),(571,2515308503280075556285756197109812),(579,1017933926738837618),(583,12214255646),(590,139103053766856),(591,1032479775902164654429017956383),(593,846816878936697266070224044054),(594,284755831075917288663650066470),(595,2535600816705977789725482202652727),(597,129205234262170),(598,139103053611165),(599,1666456664415027250),(600,871584749322513749882908106784),(610,4464634531228745654297),(611,460560846853634004508767567904),(613,3732416480631746550397719739105311),(616,194620672491619),(617,1117019716348993711),(618,129208120270962),(619,15705358563),(620,15436898419),(621,15705333875),(623,206716307021912),(626,614089290592777470955982954560),(627,15705309280),(628,15705243863),(629,36574175444400187866800160),(631,65288783368158364753363089),(634,15033229408),(635,2332717292293651395036583345496090),(646,13872991993153287741561),(647,123615100291544634567647238),(648,13557612703),(649,54408192818277211983061025),(651,8523364152535352983654),(652,1008889887535603799),(654,623987673119901099171604856862),(658,940939013525403961419945697309),(661,309521584070535900715809177632),(662,27505276271257128777539606),(663,34155733486830477442940945),(667,1058470171004756141),(671,579393721486876025016562384936),(674,138554237534427),(675,1032495794575179479632694444058),(676,13429734148749316948012),(677,1072108970650359255324858507286),(678,33983113395040606185534513631320925081841414078496),(679,1117015867252736089),(680,1058458625931321514),(681,138554371571884),(685,156547503123621811077211596800598703620128),(689,76171477175660780352585842),(692,9150643533478245032050),(693,124807925784691),(694,75264229494205337833234615),(695,1666451723256750181),(696,1932094823784398922),(698,119311441690777),(701,127005942538415),(703,1013428127752880278),(704,1884224),(705,102815746965618),(706,7890565457472423925014783756255249),(707,134155586650226),(708,134154512908402),(709,124258908258418),(712,37222805897928568520630582733133504544),(713,136354542354552),(714,136904701657289),(715,123709622509772),(716,9150625516330419536014),(717,16711123056),(718,103916131229862),(719,11843327642267988451354),(720,11806479223652350337056),(721,136905641074802),(722,136905640812658),(723,139104664330354),(724,623991301299312499258460430386),(725,1116992772810154000),(727,11437373169657520111647),(728,1135043461982355571),(729,36574286084320138514333728),(730,1135041810500321395),(731,8670983145520625279090),(733,50478224155869445255217178),(735,8043744286519219970071),(739,117570471175457090184601610),(745,11806208973589243469849),(748,136354609979506),(749,708172733763010338040922243103),(753,113647624244424871515144248),(754,1013393482733314071),(764,1751936541212622854),(765,1139547609016713330),(766,1769950939722104838),(767,14315123789751604543522),(769,1823994135250550790),(770,128652457885712),(771,1842008533760032774),(772,15089887040847405711394),(773,3449143),(774,136355147202680),(775,1418687215110324256),(776,3547451),(777,37782916774058281973399612),(780,126458200146062),(781,16926990841650492131721238),(782,11806461178467179749408),(783,1059731987518848873676346228762),(784,9150625516330419536031),(785,130306356625550),(786,213862125977699),(787,3514649),(788,3547417),(789,10671595673),(792,3547421),(796,37783211921949166198456352),(797,3547423),(798,15503917271),(799,14647165183078376472610),(800,1013397337870090382),(801,1013428126947156118),(802,217710819360870),(803,15200680102428179562528),(804,4125806661722910743014263376384913609589063714),(806,963870386419859479),(807,136899802136609),(808,5679292590952196048860084468629521),(809,126035128862779262621941786),(810,1751958534264283146),(811,1058466322378703002),(812,136903762043084),(813,12618090910408166268950),(814,2892087),(816,8634116677871190196366),(818,3547447),(819,8634085150470546735193),(820,2810171),(823,309521584070553912365539541018),(829,129206173704365),(831,3547457),(832,3187043),(833,10552217703737335218207),(834,1058472920589443186),(835,14647165200672710262850),(837,14942313105852063088706),(838,15052993570294320398402),(839,127008761372825),(841,15436562490),(843,1013428127752511641),(844,123155503128600),(845,127007553306825),(846,29319845736440270149992480),(849,121510733349021),(850,34458075595187426402336840),(852,2398324455051618361358),(854,284755528881373903497283764246),(855,3514711),(857,1035907085977788447),(858,124259512279154),(860,3911052058432072925190),(861,859166961513258265664530341919),(862,3514715),(866,3579060201952221806617),(870,101167351930994),(871,127008022847647),(872,309521584070549411513952895005),(874,86446239720618525666967639),(875,1139539913039601778),(876,37782326473739374294351901),(879,1139528917520367730),(880,101167352111273),(882,94905288935630121780789279),(885,127008022642830),(886,1917102),(888,3416435),(889,3449203),(892,129205167079578),(898,100616052662426),(899,37783396492999085485949016),(900,1013428127685329010),(902,76171477324287816272371897),(905,1121524415823536303),(910,940940819941210074808477777952),(911,1400651923061030938),(919,1917158),(922,1121525514999652527),(926,1139526166391963754),(929,1139531116342476954),(936,101167351980146),(939,124259109585010),(952,15033262176),(955,123709286916241),(959,118761685704818),(963,9150404801458388541468),(972,123709890978001),(976,120410080764018),(983,9298001285247925452954),(995,11812520078),(996,1711489362825216060),(997,103370832332375810365915223),(998,6899906535768945041562),(999,4612122915974116933661),(1000,120960977182834),(1001,1058448728514576498),(1002,12550856816),(1004,1121520564580032626),(1005,1116992773347090489),(1009,3288653839),(1017,1135041810500395123),(1022,9150593984536695742522),(1026,123709488201878),(1027,1013430327245988043),(1030,103366643630194),(1034,134153036587122),(1038,1040449723167924288),(1051,9298276030114096889970),(1054,15235137650),(1056,968391028141899890),(1057,69823546729544850863652978),(1058,86871888371745),(1059,8634040080387332194393),(1061,1134973634403524720),(1062,1139534962686836850),(1063,9298167937122211668057),(1066,123709890977992),(1067,12654984380961251581974),(1070,134152768118898),(1074,1013431426757615773),(1082,123709890822301),(1088,4482848325663525781442146834940040),(1090,1121520563573293170),(1092,103916399558813),(1093,26296202859679909463449626),(1095,129208120205426),(1096,16375799922),(1105,118209849516146),(1106,103366643654770),(1108,14228791441),(1109,12618090910408166268998),(1110,126453434597392),(1111,126453434687504),(1112,1040451924674093198),(1113,517286689366230118061172669833153459150879),(1114,13557637262),(1115,1040449725382893742),(1116,1017932277471658098),(1117,37782916774043986778521632),(1118,129207314366606),(1119,1884334),(1120,3383583),(1121,2629919),(1122,19647258430245742634549270),(1123,118761685926041),(1124,8264979067335235330075),(1125,9150621011629736509529),(1126,11437373169657520209951),(1127,1117015863091658841),(1128,10551947470165694996502),(1129,129206576586950),(1130,112713499271313),(1132,19647110820264355939172366),(1134,3449209),(1135,36574175444400737622622240),(1136,990912328974811250),(1137,9150593986187708997784),(1138,3383611),(1139,118761685508210),(1140,1058472920589369458),(1143,87421711687822),(1144,19647221500728248306376718),(1145,136354877866097),(1146,37783211921946417352228890),(1147,15436333086),(1148,10551947470165694996494),(1149,8486484160886587252763),(1150,842273747041992818),(1151,2892091),(1152,1035914782559707169),(1153,309519467786282299260091490318),(1154,981870487184056384),(1155,711647912471961630),(1156,12617998506),(1157,702645114417717281),(1158,1035927981598785678),(1159,1040455223813529757),(1160,12802558334100885135386),(1161,12617998509),(1162,10738720910),(1163,15436873824),(1164,127008761389254),(1165,537320986753730234229943689230),(1167,122407096840658888262115334),(1168,16644882552),(1169,1121511768352768114),(1170,136904701567180),(1172,68010083947400695183999121),(1173,990895282853224588),(1174,7933018773990558343304),(1175,1121499123700424818),(1177,15705260122),(1180,13557153863),(1181,123155906691105),(1182,86441553801713007995387935),(1183,708131022280062442320593084447),(1184,85769423659067),(1185,123708346867854),(1187,123705729663121),(1188,34458075451054643992690728),(1189,11437526296992653131814),(1190,11806479192865622130736),(1191,1135043461982617785),(1193,4685689757393953241241532473016346),(1194,1058473471284396146),(1195,2629947),(1196,309514328670813196232205615135),(1197,725165861937872960),(1198,8523229028602338467990),(1202,19647258394216945615552526),(1203,1139539910891790493),(1204,1139513522008596634),(1205,968361891486441614),(1206,15503909019),(1208,127008022913138),(1211,3514721),(1212,2892097),(1213,309514329630138468605683433504),(1214,1292586425543950368),(1215,309520072249192106574746091552),(1217,3383643),(1218,1121520566325100658),(1219,2842939),(1220,3416379),(1221,2580767),(1222,37783211917454912755327005),(1223,8265136760946588352608),(1224,29319845686888028388589600),(1225,11678122033),(1226,127008023118026),(1229,3383607),(1231,2629943),(1232,19647073926779507122053142),(1235,16926990787607296603275286),(1236,3449175),(1237,1292580927314640918),(1238,26599578080260235488083990),(1239,3383639),(1240,37783396492986989851140125),(1242,16624574865262352122691598),(1243,3579078226246335963158),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,284755528844462396549617623062),(1247,3416445),(1248,3514655),(1249,1117015865104793657),(1250,123707272953910),(1253,14315123807345938333762),(1255,103366643802285),(1256,120407261962393),(1258,139100771557490),(1259,29079742750146929419105613692732178458),(1262,96217939001494),(1263,777502511240898437642916806682),(1264,18136064257745605194104854),(1265,129208119681138),(1267,3416411),(1271,1058448728716075162),(1272,129207314038848),(1274,15704768542),(1276,1040432130981970062),(1277,1139513522344140954),(1278,1134992872366907451),(1279,8486340029205837258813),(1280,100616455315570),(1281,11806208974138261200928),(1283,19647110820264355939139598),(1284,8265123215508995563547),(1285,102265051283517),(1286,14430150809),(1287,1917031),(1288,1445719259778662482),(1289,846816880043695580120248672326),(1290,1040434330542137494),(1292,1135030266030686301),(1293,129206173802669),(1295,287236849089221411937397956634),(1297,3383667),(1298,3039553),(1300,37783211921949166198521888),(1301,37783211921949165929889821),(1302,3039543),(1303,13288718417),(1304,102816753819802),(1305,309521584070553915114050027549),(1306,1950094376806252576),(1307,824254950284402785),(1308,9298275992726473170974),(1309,1121523314097250473),(1310,1040428282691272873),(1311,1116976274834137143),(1314,66498447071048940483936400),(1316,96216797241383),(1317,1058448728581857422),(1318,34758831188952601950732314),(1319,819742001720664094),(1323,309521584070535900715876286496),(1325,1121530463204606041),(1326,96218677321870),(1327,11585073225236054728730),(1328,1396207697464320022),(1329,118208171581473),(1332,118761685852310),(1333,123709488177302),(1336,127008023068814),(1341,114362766712991),(1342,118211594494102),(1344,9150593986729276547159),(1346,136351858401432),(1347,5030592235064020652215315697631264),(1349,13872496542762007986201),(1355,277331515939597768003812868140),(1356,1035928531555958934),(1357,9150598470542459920441),(1359,1040427732532715665),(1360,1058470171944370350),(1361,12987016787981636993041),(1363,129758144512187),(1366,129207314809030),(1367,29319808829440772280672285),(1368,41874454680166658051635680586850631702),(1372,12282405017),(1373,27808651527870649867649038),(1376,16926990841650492131688462),(1380,27808651491856696322809878),(1381,1139539913509396685),(1383,134702725243050),(1384,29319698112917294823981078),(1385,29319698112917294823981070),(1387,66498483964537087903039633),(1388,127008023134358),(1389,12765709902292852490266),(1391,1013413832088191132),(1392,29319845736440270149648410),(1393,11585253399457786454071),(1394,116010759012502),(1395,87421443293329),(1396,1116994974383554617),(1398,15503908953),(1401,29319808829428677921341469),(1402,1058442131310518414),(1403,26599578080272879938953242),(1405,11806208973589042167833),(1409,15772385499),(1412,129206375014545),(1413,13556654151),(1414,1693455172837998696),(1416,15975443353523980795952),(1421,10551929453568162258970),(1422,102816485294234),(1424,1117015863494377505),(1425,542278793642921171429886263318),(1431,123616834470152191827386402),(1432,1035914783297904673),(1433,73752592536779443454320793),(1434,1589803657770450970),(1435,11585118263981107462186),(1438,824254950418817166),(1442,10671497359),(1443,136354945843415),(1446,32040223946946570214768650),(1450,123617277192009961460531234),(1452,4612172457219889520669),(1455,1765467133854670854),(1457,127000640020519),(1458,1135011021960126620),(1461,93696068076206599713513494),(1462,10551929453568162258958),(1463,34458075464566542386429992),(1464,12618509773210991083542),(1469,12618482751613226860566),(1470,1135036313882026188),(1471,118207567044691),(1474,1121496924475826326),(1475,9530122315),(1478,1117015867252408409),(1483,118761685827735),(1485,111838699131638170830815282),(1487,1040432681274695830),(1495,222108463186019),(1497,13960298511),(1501,1819510327235371014),(1502,127008761258150),(1505,29319845686869884500394006),(1507,11806208973588706598929),(1509,517249969341432039186687935647780430217282),(1510,101167352111263),(1511,96718677800186443045756969),(1513,7969822188495894134929),(1514,14430118089),(1516,8301958157414907936913),(1518,9298140883638609731611),(1520,8634112174271495528607),(1521,9298167939323516395550),(1526,14765744330),(1527,11806479192865622130720),(1529,11806479192865622065184),(1530,16711868617),(1531,127008761372838),(1536,12765561280206010277919),(1537,1134992875521056829),(1538,1040455773166420142),(1539,960671696029296940649682370594),(1540,129207784661162),(1541,126456119107681),(1543,981870488190181403),(1544,87421711761553),(1545,111829918476942290041921591),(1546,76171477324280667164786838),(1547,11437499272096421175334),(1550,986376289995956369),(1551,27808651527885493341773846),(1552,127558852731046),(1554,12987052816778589241376),(1556,1035907086716248113),(1558,15772377181),(1560,120960977641626),(1563,12349530278),(1565,12617969311018801094687),(1568,26296202859679909463449614),(1570,15704997946),(1575,102815008759950),(1577,114910240571529),(1580,102816753819818),(1581,284752808613717738307371589654),(1582,101716571013289),(1584,139100771688618),(1587,1139539913509036205),(1590,1013397337601654926),(1592,309519768837001462063827255318),(1593,1008893188151312417),(1594,103366643630231),(1595,129207784521915),(1599,1053944579802652841),(1600,65289410557456870878118033),(1602,1058472916629209118),(1605,968389379210002462),(1608,8634112174271495725198),(1609,9298167934925336166493),(1611,1103511113872875695),(1613,29319845686888028321480733),(1615,1058469622188466321),(1618,1053965468711075873),(1620,11812552863),(1621,515043205641529215043431448602),(1628,27808651527870649867649046),(1629,1135036313881641130),(1632,111829881506892948957519927),(1633,129205234262191),(1645,100617059295386),(1646,1040432681274720431),(1647,120406858768467),(1648,1040418382992457758),(1649,11437499272096421175318),(1650,8375664084311025746090),(1651,1139513522210095258),(1652,128655344058510),(1653,96768767647783),(1656,7896044219949998620695),(1658,981871586695659553),(1661,10588822941716789379103),(1662,1135043461982658745),(1663,11806208974138932191257),(1664,9298212975316300472413),(1667,114910240563337),(1668,8486213926217247629345),(1669,1040455770481967273),(1670,14497276083),(1673,122407096840672632358789126),(1675,1135036313881764015),(1676,842260002139545633),(1679,123315045737123898500644930),(1681,83570400698401),(1684,8264852999535111446559),(1685,98967590600816),(1686,981883686357368922),(1688,1134992875521319005),(1690,284753715345052498618726211606),(1691,9298140900131283918875),(1695,86446239585456102966550550),(1697,963853890657984601),(1699,7896044216647773003834),(1704,1053965468308422689),(1705,8043618171438351753274),(1706,129207314751630),(1708,8486484144393913065499),(1709,138554170458236),(1710,12987070831177367224352),(1711,128658297012282),(1714,8265082709507742761102),(1717,981871590654828571),(1719,12617998487),(1721,136355146301553),(1723,15503655095),(1724,16644915320),(1725,128657893761120),(1726,86871619936289),(1727,123155504037921),(1728,2398346975798534291481),(1731,87421510402193),(1732,833266547921461360),(1733,1008926173902356513),(1734,7932928700348474990728),(1735,945838393240854617),(1737,981868287690743863),(1742,123155906789409),(1743,7969961801733878521992),(1745,127005875363897),(1748,1008892085954682913),(1749,1116992773749678110),(1752,129758144315579),(1755,1040451924875935949),(1760,118208238706830),(1761,309512515282083774287235506190),(1762,15503646777),(1763,11806956639297712128032),(1766,10551803340134145040398),(1767,100617193644201),(1770,6936818032816577216652),(1771,10588822942266880737311),(1772,547232368480420023590592848008),(1773,66498631664601462463430801),(1776,129206643695786),(1780,11745362079),(1782,128657491804302),(1783,11141234737),(1784,8671005645374336917646),(1785,26297162157928485549760526),(1787,215419400557778545337688121373),(1788,11812552870),(1789,12765664862997775466522),(1790,15772115115),(1791,1302671),(1794,127005875323022),(1795,15503646887),(1796,10671571094),(1797,128655344214185),(1798,11409866894),(1799,819738700904136727),(1800,129205166981262),(1801,12765664863547799822362),(1802,123155906756641),(1803,126456052400270),(1804,12684992654),(1805,4543799548086983461980589080707103),(1808,12618117929806504124441),(1809,10551929459065653248025),(1810,11806974655895244832800),(1811,129207314825370),(1812,8043465012764586795031),(1817,12987016787981905428497),(1822,123314123386405015691821122),(1827,1008923974476628057),(1832,7505115550092362133623752429551632),(1833,127005875388566),(1836,2535585955985303143781221217329166),(1838,7505105637502890508614596360028190),(1839,8043600154838469697559),(1840,102815948218510),(1842,136351656575033),(1843,1135043461982658740),(1844,96718677800160054364004384),(1845,37781330205429360616488985),(1846,86871082672158),(1848,1135009371148263485),(1850,1916992),(1852,284753715308100463677694885914),(1853,138553901154417),(1854,16913318012),(1859,64475265903537215234865257122017591328),(1861,981871589849776161),(1863,711654510548230177),(1865,390660774542806199975480254115423709274138),(1866,284754017687192385712879280150),(1869,4543710409148386094868209466605594),(1873,1187983),(1874,86871083188257),(1875,299616249518986732075724759071),(1876,916113412467674390415538610231),(1877,15704399936),(1878,14698143808),(1880,128658297323616),(1884,309512515282083774287235506198),(1885,12987516713378798632992),(1886,15772377239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342e580730b11 0x79e3a8823f19b6 0x162a0efc1df10b5 0x1b405686190a62) (w 0x77c07389dd00de 0x67443581e7121a 0x27c3978de90086 0x12ea04fc01b003a)) (q (w 0x220cec103029e 0x304439d409f813e 0xbfa0acc75d02b2 0xa2433f86290ca2) (w 0x196c4de88230d62 0x277466d80890fe2 0x6c3ae801d10b6 0x350c39d800901ce))) (q (q (w 0x27c07381591092 0x5660738c110036 0x17cc44f884b0989 0x1c140efc7f10bea) (w 0x56443580e702c6 0x212400e885b076a 0x56600d875d013e 0x27604e806b128d)) (q (w 0x131c04480f31b0d 0x391c081814f0d5a 0xed400d809d10d6 0x7442d809f1092) (w 0x5d4382409d82b2 0x391c263859101e6 0x216c42483b510d6 0x1d7439d814b003a)))) (q (q (q (w 0x9ea0a7c77d0036 0x79e11d85f30756 0x17cc4c1812f1141 0x208c4ee81f90cea) (w 0x79c4058a0b01ba 0x212400e885b0156 0x6c3ae873b0296 0x56404e814f0efa)) (q (w 0xed40ef41e7813e 0x2740a781e703bf 0x1d7404f884902b2 0x79e00e885b0036) (w 0xad20efc26503bd 0x19fc30882fd055e 0x1afc097804683f3 0x202c4118a0b03f2))) (q (q (w 0x53c0f380d701e6 0x1df404e873b0296 0x7442d884902b2 0x27604f801b0eba) (w 0xe2437583530e5d 0x10c45b88be829f 0x2b4402839f029e 0x5d458486588087)) (q (w 0x22fc397800d081a 0x4cc375807301ce 0x10c4358dff0262 0x56604e80ad0036) (w 0x39c0b089dd1325 0x2b42e982ff0efa 0x1fc41448135013a 0x79e00d875d02b2))))) (q (q (q (q (w 0x2b6460283af095d 0x282c52f41f9917e 0x7e44ee80d701ce 0x79c33a88e51446) (w 0xab404e80ad1046 0x5643f8809f0452 0xeb41ca88e2813f 0xb1c298899517aa)) (q (w 0x30141de80750086 0x1bb401f863d15b2 0x3cc2178133117e 0x56404e80ad0036) (w 0x202c04f81fe8037 0x1cf467e401b8036 0x10c42c4851f01f6 0xf244738751047e))) (q (q (w 0x2762a386768087 0x103204fc1df10b5 0x212405183c9087a 0x18744618b6c815b) (w 0x111402080548267 0x2dc202ac8231d4a 0xd2409986b1006a 0xebc1e183a300aa)) (q (w 0xb240c883090b12 0x176440682e5107a 0x17cc076824106fa 0x227c1328e651046) (w 0x6c3cf80970bea 0x17c028805c80ab 0x3a8c02fc3a70186 0x79e3ae8ea502b3)))) (q (q (q (w 0x4341688d81118a 0x1e7c04b80551016 0x3994411801d0036 0x17cc45082650bea) (w 0x2034184858880ab 0x202c11080ed06fa 0x7442d8dc31582 0x3994411801b0f3e)) (q (w 0x17cc45082650bea 0x704168852c83f3 0x1cbc6f8890d1016 0x240fc80350606) (w 0xf243ae85e50282 0x228402a8849015a 0x1e7c42d85f31046 0x15600e82650036))) (q (q (w 0xf24695825b0b11 0x9fc42481af150a 0x1e7c044808f04f6 0x7e63ae823f0036) (w 0x1dfc451870d0b11 0x17cc2fa823f0792 0x534168821c847b 0x1b5210ec8230b66)) (q (w 0x38840e786b10c76 0x22442c483af00e6 0x2124212821d0b1a 0x227c4508299047a) (w 0x1d740a085f50be6 0x8fc00d879f003a 0x87602a87f11046 0xb445f784750139)))))) (q (q (q (q (q (w 0x73c405810d0232 0x216c2c48ab900e6 0x8fc00d879f003a 0x2284050807d1046) (w 0x27610e80550fe2 0x2f644948c810631 0x3a942c480730786 0x2720e7c07d0036)) (q (w 0x28411f81cf0be6 0x1543f886cd0502 0x3864495409d843a 0x133400980511a0e) (w 0x399c18883ef019a 0xa6c050807d129e 0x36242f9809d053e 0x87402a87f10d9a))) (q (q (w 0x1fc410e86cd0546 0x434735405180aa 0x8f442440559016 0x1e7c16888c5011e) (w 0x227c14c80470036 0x1e7c086880b0eba 0x166a04ec01d0036 0x17d404e41cf85a2)) (q (w 0x144411816d026a 0x283c0cb409d8faa 0xe448f864b04da 0x69c460899b024e) (w 0x360467f8d2b0cea 0x6cc3e982c905ca 0x216c3db80ed101a 0xa240048135003a)))) (q (q (q (w 0x5bc39d88230eba 0x5b404e87f10bca 0x2c400d879f00a2 0x5bc02a804682df) (w 0x1d74411809d0fe2 0x1e7c00e805102da 0xe7c0a740518036 0x23e401a8805013b)) (q (w 0x6c3cf801d10b6 0x208c057861f1382 0x7400d879f021a 0x1084455416f9016) (w 0x272c5c2831d113e 0x8408c85f900e2 0x2ae423a847f0902 0x37ec04a807d02da))) (q (q (w 0x234436a88f91c26 0x187c4e086af0d7a 0x22342eb887b0f6e 0x1e7c086800912a6) (w 0x74028885b0036 0x2c4411880b05a2 0x202c168816f1092 0x280c0bc41199046)) (q (w 0x14a414a82910cea 0x4ac3ae88c1004e 0x284091852d118a 0x21241da81190112) (w 0xb44028887b02de 0x202c00d879f021a 0x1f5400e885b1046 0x4ae07689fa8233))))) (q (q (q (q (w 0x7ca023c119008d 0x9ec1d381890192 0x24ac03880ed05de 0xcc2f9807d022e) (w 0x1d7455c81350142 0x3a94411879f0282 0x3202064c01b008e 0x3a9406488750982)) (q (w 0x5043ae80a100fa 0x208c00d879f008e 0x3263788c12808f 0x3b4355884b1016) (w 0x112c4948c3b113e 0x1fc400d879f0826 0xed42f9807d008e 0x46600e885b00a2))) (q (q (w 0x1dda0b7c4c31bb1 0x6d40b784cd07ea 0xb94695800f01aa 0xcc6ea416f82da) (w 0x5bc0b6807d1ade 0x14407681b30b62 0xce2fa85f300fa 0x212423a8a0d0465)) (q (w 0xb441148a1f0cde 0x216c019880b021a 0x1fc400d879f003a 0x227c42588a1008e) (w 0x1442f9816d0bea 0x46442440339046 0x170a019c033087a 0x1c042f9884b1cca)))) (q (q (q (w 0x227c1da8c3b135e 0x104c21e844b1092 0x6c3cf801d10b6 0x46602880470fe2) (w 0x5be25483770999 0xb244e780311ba9 0x3a944258a290012 0x17d444f88231cca)) (q (w 0x228402380510036 0x5bc52284750be6 0x3b4019807d0232 0x31c4450403182da) (w 0x17cc4118e651d4a 0x25c018880b0bea 0x1fc4028801b0f3e 0x190a018c033008e))) (q (q (w 0x367c0dd8013067a 0x21240c4c0a302df 0x5b401981190062 0x34344f784e88063) (w 0x295c16480248067 0x3b4019841310ca 0x9645080550012 0x27a08cc1df1091)) (q (w 0x11c3f88051003a 0x9204fc0310eba 0x39942f9889f0282 0x27c42485f51046) (w 0x1fc400e801b0f3e 0xc43ae8051008e 0x1540768032804b 0x742f984c91142))))))) (q (q (q (q (q (q (w 0xc4411875d0012 0x1e7c01280470fe2 0x8a430d40258036 0x27e405810d0067) (w 0xc43ae80250231 0x216c02880470fe2 0x212c0304025803a 0x3a3c4258a2a8063)) (q (w 0x17d44118e65113e 0x216c2f988a1090a 0x99400e80250efa 0x4fc00440478036) (w 0x2ecc084405189b6 0xe7c028851f06a6 0x3a3c3cf8c0f100a 0x2284242801b1046))) (q (q (w 0x2bc3be801d10b6 0x14601280470fe2 0x21241da80311319 0x1df442d88a100a2) (w 0x94411801d0f3e 0x18d2018c5f30036 0x25c46240518ca6 0x23140fc87f080c3)) (q (w 0x303c05982991b02 0xc40f4801d0f3e 0x300c2fa889f0036 0x42641180250be6) (w 0x2ae441b89b91079 0x18208cc23f0142 0x18641187f11cca 0x46414081511531)))) (q (q (q (w 0x18411f80a10d9a 0x300c084875d015a 0x17d42f9882303d2 0x740128c0f0062) (w 0x2e12012c01b0f3e 0x3da056c0a1047e 0x284012886b047e 0x391c04789b681ef)) (q (w 0x23e3ae886b1092 0xee41e780fb08a9 0x1184010808b0d4e 0x1b1c31d8983024a) (w 0x6744db8ae10da6 0xf24057877f0826 0x1df4081808f07ee 0x52400e885b0f6e))) (q (q (w 0x21ac00d879f1046 0x22e07b875d004a 0x3434289b90dd9 0x2bc3bf80fb08aa) (w 0x94435823f0792 0xcbc23b408f81ee 0xa6454586c50b8a 0x18dc46e887b113e)) (q (w 0x23043638d5d0976 0x17c40a488491c46 0x2284095880b15f6 0x230433a86c71aba) (w 0x23c4248e471c46 0x52407b875d0116 0x1e7c00e885b1046 0x22e012886b0036))))) (q (q (q (q (w 0x23e42d847b0b35 0x1bec2a481810a99 0x2f2c34585210dc6 0x17c44508adb06ba) (w 0x12ec5e1841b082a 0x279c4df86c7011e 0x21ec58d86351182 0x212404b886b10b6)) (q (w 0x634047c0b10b72 0x1fc4012886b003a 0x3de00d879f0116 0x12ec6ae824708ed) (w 0xcb446e86c70b86 0x2b4444586371182 0x52404b8b1b15ee 0x1fc443d88231cca))) (q (q (w 0x4265c68103913e 0x7442d884901ee 0x94435801b0f3e 0xccc23b40f78116) (w 0x171425d8d5d048e 0x230446e86c70b86 0x48c568861b0c6e 0x93c159880a8233)) (q (w 0x162423b82210482 0x171425f858d0666 0x262446e86c70b86 0x21ec31a86371182) (w 0x11ec44f80f70792 0x7442d802510d6 0x12fc1c7814e8257 0x223209fc0350112)))) (q (q (q (w 0x88413484f10a2e 0x170c2e2858d0b12 0x1b4c365866511ba 0x4ac0928035027e) (w 0x103421c857514fa 0x2343ae83c90112 0x94435889f0232 0x1e7c43d801d10b6)) (q (w 0x3dc04587f10036 0x1a7c1ad834e8257 0x1d7430385750136 0x24c010840d15b2) (w 0x4942308089011a 0x1b1c31d89830246 0x216c3db84bb0da6 0x94435801b0f3e))) (q (q (w 0x4aa010c0b1003a 0xf243f880211cca 0x22010c08b01ee 0x634010412b91aa) (w 0x94435801b0f3e 0x104c46388ce8043 0x3dc1e480250042 0x279c1ae84608043)) (q (w 0x32e45e186350d4a 0x10a4216847b0246 0x17ec3ae88a10286 0x1034044806d0146) (w 0x1e7c42d887b0826 0xfdc012886b0036 0x8400e80f70792 0x1b1c6ae859a827f)))))) (q (q (q (q (q (w 0x50c04681231182 0x1d7422188c68287 0xf24010813f0286 0x216c04587f101ee) (w 0x21ac00d879f003a 0x2c40004021804a 0x3de05886028003 0x1a1a09fc0b10c0d)) (q (w 0x2c44e541438162 0x606058868c82a3 0x17f20c6c0b10bf1 0x2c448f41978162) (w 0x6ce058855a833b 0x2a5a0efc0b10a1d 0x2c468f41f38162 0x5e058801683f3))) (q (q (w 0x89a10ec0b10b8d 0x2c468942278162 0x8f60588e3c8467 0x3a4a0eec0b103b9) (w 0x2c42c242478162 0x3fe05880fe8497 0x1e7a058c0b1089d 0x10bc004424f8036)) (q (w 0x9a61e48ad884af 0x2a213fc1211a51 0x9fc70d40a98242 0x206217808084ff) (w 0x2c6a148cdcf043d 0x78214ac0971356 0x199a14fc9f5012e 0x38cc39342ad8aaa)))) (q (q (q (w 0x25f2157c7f10fce 0x6860d08b6d071e 0x4aa16bc3c508d9 0x283418c412b86da) (w 0xc4652580088613 0xc761458b6b0b85 0x6a60d481d516dd 0xbf2195c08912c9)) (q (w 0x23404f432f8b3e 0x1bac00343338512 0x27c445833d8112 0x27e086880b0452) (w 0x202a1a0c01f02f1 0x73e1328e65039e 0x2c2420683bd0631 0x1c044844317ea))) (q (q (w 0x19b44e08b1b0246 0x43440581cf14be 0x99473283330eba 0x1cba0e7c88d141e) (w 0xccc3ae84db0d1e 0x8a4086888b000e 0x1bac0e743339016 0x1c01a820d0e76)) (q (w 0xbec09180891636 0x49400488e50cea 0xcbc52f866d1382 0x8720e7c10d1016) (w 0x17fc10b821d806e 0xbec1438283039e 0x270433a81250246 0x297c197866d11ca))))) (q (q (q (q (w 0x43440587b710f6 0x9942f88e64839f 0x202c0e782d11142 0xff466f84ba842f) (w 0x19d433e89af12ee 0xfe01f88ee868b 0x12d470a81351bd1 0x7fa059c0090166)) (q (w 0x4d41ed434b826a 0x2cc34c81531276 0xdbc34c434f896a 0x2ce1a784b50166) (w 0xd3e3fc81490f15 0x107406782a51641 0xa9625a81350826 0xd663d281491051))) (q (q (w 0x211428982eb1bb5 0xa0408f800686b7 0x33406a80890146 0x16b467a8191001e) (w 0x16342d383eb07ca 0x21146be8087026a 0x64459e804e823f 0xd3c6be85ad023e)) (q (w 0x10457a884512ce 0x81c0cd8b30809f 0x19a415b411f8082 0x1c15282291156) (w 0x29c403589e319ea 0xe3418d81a517da 0xbb42f780d703a2 0x2fc08f819105d6)))) (q (q (q (w 0x13c2f88b21146e 0x814103843f0382 0x12d409a804115ea 0x259c1a78d7d010e) (w 0x261c709404f908a 0x224137411f856a 0x74607781a2834b 0xa3c152c08d0c35)) (q (w 0xdde4ae8b9e851f 0xe364a58a49056d 0x1872147c229051d 0xada1c9ca5f12ae) (w 0x198c336894b19d6 0x70438f8c16872b 0x205c07187f8872f 0xe7e10c893a8737))) (q (q (w 0x389a1d1c0870631 0x16221d5c3c701de 0x16221d9c2390b4a 0xf4a128c25b04a2) (w 0x10457a425b880e 0x101431e43bd8012 0xe7c00443cf8dd6 0xf860538ae687a7)) (q (w 0x1db2096c0730259 0x52e485872b0296 0x20021f2c90110cd 0x6d40f2434f869e) (w 0x24104c2070412 0x86e10d800887d3 0x24b21acc35910e1 0x22a41c443eb8022)))))))) (q (q (q (q (q (q (q (w 0x41c1f0815287df 0x52c1bf43e194c6 0x29c09686968297 0xf8453181350296) (w 0x2d1409a8dc0825b 0x6ec629412d825a 0x10f409a80a31b3e 0x33840a287388297)) (q (w 0xf942ab843e8377 0xf9427a863d07c3 0x24ec1d085750c7a 0x4e21d0c12d1c2a) (w 0x4b41d381570296 0xc845cb414b8742 0x133443a83a194d6 0x24ec09c843d07e3))) (q (q (w 0x7a21fac13502ae 0x4d426683a110ea 0xfee09683f78296 0x246528b090611) (w 0xf940a583f50ab2 0xfaa184c12d07f6 0xfec6ce8309061e 0x4b40a583f5026a)) (q (w 0x64417585f68613 0xce4007839f1256 0x24020805900ba 0x10e418c802f026a) (w 0x36740a583f50882 0x1660968309087a 0x540c3818505dd 0xbc238892b0082)))) (q (q (q (w 0xfc200ac30f0952 0x4dc2f980150b2e 0x4d41fa80591c2a 0x2b5a02cc14b025a) (w 0x2834206831900e6 0xc6409580a300fa 0x28c03e8a0d1902 0x38546ce893b0886)) (q (w 0x4b409a80590bea 0xc641b6845680b3 0x320202ec059141a 0x25b408b412b8882) (w 0x4ac18c805d005e 0x16450680a3026a 0x10f40b7405d80fa 0x4b409a805d1276))) (q (q (w 0x17609681e90146 0x4d4266890f03d1 0x16602c814b025a 0x165a095c5130011) (w 0x55c2f98059002a 0x52c02e8e15026e 0x45200ac135025a 0xc6202cc08505c2)) (q (w 0xb9415c405d8642 0x385400a8135005a 0x2202016c93b1b3a 0x6440078d8d036a) (w 0x28c03e8059022e 0x385400a813501da 0x166016893b1b3a 0xc640c882350615))))) (q (q (q (q (w 0x28c03e8c81001e 0xbc2ba892d01da 0x367449d802d00b2 0x3e00a81351c2a) (w 0x33403f801110e9 0x1cc03a8069099a 0x28c506840d0eee 0x10f42f98015026a)) (q (w 0x62409c4011801e 0x3c09a843d0022 0xb61fb800e8023 0x1a403181411915) (w 0x3b4016859717b2 0x3c09b837f002a 0x207a017c01102ae 0x18c2ab802f15b2))) (q (q (w 0xb42cb8bd900d2 0x4dc0ab80ed004a 0x3e00780150022 0x462d581451b55) (w 0x3e00a8257001d 0x5620784030821 0x35440aa83db0ef5 0x4d425a8821194a)) (q (w 0xe2c18d8c5a805b 0x3f2017c38f096e 0x12fa02cc035005a 0x7e411e83ff065a) (w 0x1413740638912 0x25c460899b16da 0x216332826a80ff 0x2e4080810514bd)))) (q (q (q (w 0x198c32f86271312 0x237c44a40b999c6 0x9ba066c821005a 0x1f3c42841018452) (w 0x4163b9881710c2 0x2208ac1c50011 0x28ec0044117846e 0x52e1298008825b)) (q (w 0x196a0aac4e51031 0xf8c6ae416f90ae 0x46446e84de8313 0x71646880e30c6e) (w 0x472129c5db0011 0x72c00441038206 0x7ac17282368397 0x6660cc800883d7))) (q (q (w 0x182c4d4831d07f9 0x6ac004423791ba 0x9ae66e80088357 0x1ffa15cc19b0011) (w 0x11ec60f42eb9562 0xbac40042ef876a 0xc26464885085d7 0x338c011c2f70045)) (q (w 0x19d403f81de85ef 0x8a45978bf3065e 0x36c65c430b85a2 0x2e3420e8d72861f) (w 0x220c0588cb8863b 0x106c04b83b501c6 0x1c4dd8a81083a 0xdb6275885a865b)))))) (q (q (q (q (q (w 0x199430882f717e5 0x25c08042f78cfe 0x10744798b8c8203 0x36ac46f879e86ff) (w 0x34d21cfc78d0f46 0x24fc40443db812e 0xf8e42c87ef1042 0x13320cbc19716bd)) (q (w 0x18ec09343e590ea 0xe4c063876887d7 0x2d321f8c2d11362 0xec420e80271106) (w 0x2b2420b833106ba 0x11f45e18cb9136e 0xcc61048b9e804f 0xec645085551135))) (q (q (w 0x16aa1fac173068d 0xfde17e82fb042a 0xcc21fdcdd716d9 0xe4a198c19f06ee) (w 0xb4452f4377859e 0xff641387f5114e 0x363a201c08912a5 0x1b92202c08915ca)) (q (w 0x18d44c48eb9044a 0xb441c9422591a2 0xb442018224880f 0x354c519422581c6) (w 0x28e05182de881b 0x64c16f825b1171 0x4644d38413109e 0x466443887109aa)))) (q (q (q (w 0x22404b82df000d 0x96c75c811884b7 0x33a08cc28b01c6 0x89400442df80de) (w 0x10465768006844b 0x1f2a20bca350ded 0x18dc1a6838f1352 0x38c47c830115a6)) (q (w 0x2343b04301876a 0x104c4378ad10aea 0x8a41458e9a8833 0xe2a211c9bb083a) (w 0x10741ed44299956 0x10be1988008885b 0x24f419ec0350679 0x19b44e088f911a2))) (q (q (w 0xff607187f507fa 0x1fda218c2391099 0xcc208cc8a70232 0x230c6e340af815e) (w 0x10e62f988608867 0x1116209863d0ff9 0x242228da311bd 0x112e407880b1002)) (q (w 0x10426d853113f1 0x24227c26109a6 0x14341da800688a3 0x19e451188dd0aee) (w 0x163c6d182ff0cea 0x133c3948811042a 0x24269844f0be6 0x1ffc407880b0896))))) (q (q (q (q (w 0x115601a8ad28897 0xcc2230c041015d 0x19d401a88c10d06 0x119607182ff11b2) (w 0x8546f780410e7d 0x67c61b828108ca 0x14b2235c89f0012 0x18fc0e082cb0806)) (q (w 0x82c10682110402 0x191461b828108ca 0x67c26984db0a3e 0x21ec3db80e309da) (w 0x2342100c73b0012 0x2240038b8d01fa 0x21ac0208331015e 0x1a057c2010012))) (q (q (w 0x806209841d0c7a 0x854399820d91be 0x1462201cda308ca 0x1c0448d350142) (w 0x100c02084610662 0x112c23580af0012 0x281c20288de815f 0x100e01a8c370502)) (q (w 0x27e410381c70521 0x216c39882150806 0x35c0294291833e 0x34fc1c4859d0106) (w 0x14c469680fd0246 0x81c57a8a810112 0x1c19889f9167a 0x134c14884610082)))) (q (q (q (w 0x21444998009033e 0x20e22580af10be 0x1d0410a8da308c9 0x894004844f0be6) (w 0x2be041844b004a 0x8842ae8b0d19b9 0x26fc46e85790bba 0x19d433b86791446)) (q (w 0x854168858f17e6 0x17cc267873110c2 0x216c00484d3089e 0x112c04180af10be) (w 0x1914108863e8107 0xd428f873b11b2 0xccc16682cb0082 0x39941c98009013e))) (q (q (w 0x1edc43d810d113e 0x20c27687f11016 0x2ba446f8800813f 0x2342057c445101e) (w 0x1bdc31d88f9043a 0x81e11485ff0c92 0x222c30d833d11b1 0xb341658207050e)) (q (w 0x38c2768215065e 0x189419642078452 0x1c1da83db03ae 0x8463fa822910de) (w 0x18f41938a2f0831 0x1cfc02084090422 0xff444c85d7040e 0x13b444187bb0fea))))))) (q (q (q (q (q (q (w 0x2bc07180090aaa 0x37ea108c083013e 0xdc23c89830d72 0xc040d986c70072) (w 0x18f400389bb184a 0x16ac3d4804b0732 0x38c276828b1386 0x104446f421d815e)) (q (w 0x1c9c39984eb0523 0x25c0a387e68603 0x22437580070846 0xd4460897711a2) (w 0xbfc46c86750cfa 0x48410e8301042a 0x13ba0a3c0af01c6 0x2244548769010e))) (q (q (w 0xed469a8429014a 0x12c1e780071376 0xa0414587db1386 0x224019421d81c6) (w 0xce31e86eb0096 0x108c1ed88df0fcd 0x10410e8033000e 0x2bc0718211028e)) (q (w 0x48404f85550012 0xa2c14840338106 0x216c42887e509d6 0xce041803310be) (w 0xff20a3c5e50c35 0x7da108c80f0be6 0x65a0fbc63d064e 0x384200800b0842)))) (q (q (q (w 0x2c6c04b85af1876 0x26bc0fb8007076a 0x311433a88c11336 0x1eac276821505fe) (w 0x25c05d84008017 0xc0c18d8007076a 0x1ca41d380410716 0x1f7457480090016)) (q (w 0x20c019809f0422 0x37ec24186b88017 0x19d433b89830032 0x2f1c05dc039006e) (w 0x1da400382cf11e2 0x784088821503ee 0x84414585ab0f52 0x51a0cbc55501c6))) (q (q (w 0x18f4025843d0452 0x23c405d8258828f 0x1c9c3b48215059e 0x2ee07187a90222) (w 0x1c05d82291115 0x38c2aa8197028e 0xa541f889c48177 0x250c003831b076a)) (q (w 0x2ec00480410606 0x27c108800b01c6 0x338a005c0330106 0x19d40fb899b0b7e) (w 0x216c10a82ff1266 0x31c421c409f8fca 0x1cc402083030b7e 0x1f941458009013e))))) (q (q (q (q (w 0xcc00587ff10be 0xa6c104400b8106 0x240cf80410af6 0xce090893b1c2a) (w 0xd34357804116f5 0x338c23186630012 0x2fc4e180970d76 0x24ec18483b50066)) (q (w 0x4841a78b211b16 0x2c0078149000e 0x20e09a81e68067 0x26e204fc4510e51) (w 0x75c11080a18142 0x134c22784cf02ae 0x20c04f85550012 0x5040a281210152))) (q (q (w 0x3c00383b50066 0x5643a5409f8016 0x28b472840bb8e52 0x1c00885f319c6) (w 0x4605f8229001e 0xe2c209832307c9 0x441d380410852 0x2f405d80e30012)) (q (w 0x27c05f8097008e 0x1c09a8121076a 0x3c0a0813b028a 0x1d4a008c0330016) (w 0x441788e8b02b2 0x2c09a81410066 0x104c22a400b8242 0x234a008c63d079e)))) (q (q (q (w 0xc9c0088575071e 0x208421680070c7a 0x1f7c147874d0aaa 0xe6c40b881903fa) (w 0x16f406440338ff2 0xf6c49e888b0c6a 0x155441081f7000e 0xcc02687df0452)) (q (w 0xce3fc839b102e 0x208204fc00b0099 0x21c2aa835b009e 0x11ec1c483ef06b2) (w 0x385449d88190082 0xa1436e404f88ea 0x75c33284d1119a 0x287c2aa86f705aa))) (q (q (w 0x17cc414858f1d52 0x37ec004834d009e 0x2fc11486bb1d4e 0x1c0f483b5013e) (w 0x209c4118033001e 0x206c40b839b0ff2 0x13b4090800b0f5a 0xce08680208017)) (q (w 0x2c027c5690011 0x237c140885c810f 0x1c4348029063a 0x35cc4b885550762) (w 0xcc0278c45044a 0xf462240338016 0xec204fc00b0066 0xf404f82250be6)))))) (q (q (q (q (q (w 0x24ca019c00b0066 0xce019800b009e 0x202a04fc0410cc1 0xf401980af815e) (w 0x2c01040bb8016 0x44605d80c981c6 0xb340a3c6090479 0x1cfc1fb84791546)) (q (w 0x21bc3dd88830962 0x5ac08d80d482b3 0xb3c08c878700fa 0x1f6c14089e305a2) (w 0x5ac16f858a8233 0xacc3c3822100fa 0x2c244748119004e 0x1f6c051800702b2))) (q (q (w 0x147c14082870506 0x262401e886f01c6 0x230436386750c6a 0x1fd412d800911a2) (w 0x135408880bb0066 0x2c2418c40278016 0x8545de87570e7e 0x186c17f81930442)) (q (w 0x19d40048027134e 0x1fd412d88d11182 0x38c005803309aa 0x16aa013c1110176) (w 0x2b4407e83990082 0xfda07ec0e311a2 0xdc33f818d180e 0xe645518ad30da6)))) (q (q (q (w 0xde3d487e90e4e 0x83c61289491669 0x2f4c3b441598ace 0xdc08c815915e6) (w 0x12c07e8089012a 0x1fa405180071376 0x1f6c4e18293052e 0xcc01e82810516)) (q (w 0x9c08880bb01c6 0x26ec46f40378016 0x23742f1404b8fce 0x64c31b822112aa) (w 0x96c4d3893d1116 0x1c07184d50096 0x25401b8008812b 0x2ec0888027168e))) (q (q (w 0xcc005803d09aa 0x9a201bcc45004f 0x18f420981c50112 0x2563f8886b113e) (w 0x399404a8109000d 0x38c019800b10d6 0xa2c0f04095806e 0x28c46f8d7a8147)) (q (w 0x35ea05dc63d0826 0x28c025810989d6 0x2546b980bb000e 0xda025c0270066) (w 0x27c22440958192 0xd446c80090aaa 0x38c19383030146 0x3ae42f9889a813f))))) (q (q (q (q (w 0x28c0f080970aaa 0x2546b9809f000e 0xcc01380370096 0x2d1c2758006804f) (w 0x216c01e84d510a2 0x9c3f2893310be 0x134013c00b0066 0x2407e81c48067)) (q (w 0x20645a38007083a 0x2c01e84d504b6 0x208c41387f9102e 0x3aac01380330fbe) (w 0x22013c0271046 0x67c226403389a6 0x2ef41d181bc806f 0x12e47484d512aa))) (q (q (w 0xde0048041006d 0x9c09080959276 0x5140c7409f810e 0x21c04f8083006e) (w 0x9c0a0812103d2 0x319c2188190806f 0x88c1a0408389aa 0x253437282b5041e)) (q (w 0x20c1ac82d1179e 0x27044c486750252 0x16bc331865f1336 0x2c2402581930336) (w 0xc2443189c30012 0x2c846c5893b10d6 0x147c01e8e15069e 0x2c09081e9026a)))) (q (q (q (w 0xdc05f80970292 0xde013800f000e 0x48443585551949 0x1040a640878292) (w 0x4d4752875d00be 0x27e0a0812103d2 0x6ec3ad804100bd 0x27c2aa80a3829a)) (q (w 0x4d40a08037010e 0x2c090802703d2 0x66c04185f6806f 0x24ec0048b090096) (w 0x7a409a803d1c2a 0x3aac013800b0242 0x7e2005c0371046 0x1c47134027827e))) (q (q (w 0xde0cf89b915ca 0xd5c025c6a317d9 0x2475e803680e3 0x682041c00b006f) (w 0x35542398035075e 0x3443c086a301de 0x11d422b8007012e 0x1fd4437822917da)) (q (w 0x8da043c357101e 0xd46aa409f812e 0x12843b48dcd093a 0x1f743f887070fee) (w 0x1b4c365863b013e 0x115c003841d04ea 0xd5c5f6835708ea 0x31c44c787748177))))))))) (q (q (q (q (q (q (q (q (w 0x115c00380971bee 0x1f9c4e1822917da 0x20c04380bb1002 0x2c447800b06ae) (w 0x42043c1fd0107 0x110432b838f01ae 0xd5c31e8327132a 0x2b445858af68023)) (q (w 0x107404b8b2301ae 0x1f7c0aa8011000e 0x20644138121010e 0x27c400583570106) (w 0x1a6a008c00b0106 0xd5c5f688550f32 0x4600580110107 0x21e19183a5070d))) (q (q (w 0x367400583570096 0x12e09080111276 0x1f4205dc4971605 0x2ec0f440c9892e) (w 0x2c008804b0242 0x21dc3da80268023 0x136c26986ec804f 0x3dc5dd81008097)) (q (w 0x19d406f899b00fe 0x1fe11482fd065e 0x17841b18543028d 0x3de38d86d3097a) (w 0x336434841d0199 0xa2c06685550039 0x7845a380071af2 0x2c00884db0096)))) (q (q (q (w 0x32940a48770819b 0x440668e7481fb 0x8fc05081ac819b 0x242bd8c7f0796) (w 0x28606680110016 0x35e2088c6a30fa1 0x197413641198022 0x308423a81930976)) (q (w 0x2244b6833b05ae 0xf14209828b15b2 0x782094c63d06c2 0x53605081478022) (w 0x1c0a684eb0039 0x33408c80a10252 0x3f400884e70016 0x39d2050c1210022))) (q (q (w 0x28605080cd8022 0x282025c0110095 0xfb442140fd8be6 0x373208cc4910926) (w 0xd462281ef0866 0x215408783230716 0x28400884970f32 0xcaa094c0fd0016)) (q (w 0xd44a985550892 0x113402080d9003a 0x311437681ef033e 0x3f40058011021e) (w 0x2c02581290fa2 0x3240544129809a 0x284005804b0252 0x2a602088b08097))))) (q (q (q (q (w 0x51a094c80711c1 0x4462241478096 0x39941458d72829b 0x56463883b082b3) (w 0x1c0a38097029a 0x3f402584db168e 0x464094414d8022 0x3640f741198c7a)) (q (w 0x4a608788c5188a 0x100434a8421063d 0x141d781df1876 0x35c2d7846d02ee) (w 0x2314099899b135e 0xec473482d10cea 0x4a424b8c451af2 0x464003809702b2))) (q (q (w 0x13b407e814d028e 0x12c05080110016 0x19d41ce40cd819a 0x266c2c782d1137e) (w 0x311467183b10cbe 0x25c0ac80471ae6 0x12c05f800f000e 0x4405080cd0be6)) (q (w 0x7a2023c0111cea 0x33402381210192 0xe52005c00b0142 0x23e446c89c10416) (w 0xadc0ca8340808f 0x12e4cd88e51296 0x11a050c00b0d25 0x8a4023c0e30516)))) (q (q (q (w 0x1f8c1cb82048193 0x12c33a82ff0416 0x21ec44680c9006a 0xb3416588bf0a3e) (w 0xc4c071828b0726 0x23941c6404b8452 0x11e40c040c99336 0xbfc2b38b2f097a)) (q (w 0xd406486750d8e 0x1ecc213842b008e 0x12c2ab88df10e6 0x8a414583930596) (w 0x38c45f8c0b04e6 0x28449089170626 0x85429740478016 0xf1c205849c8097))) (q (q (w 0x13ac465800717da 0xa2c00e855711be 0x2b2c4908c0b04e6 0x11c48b835709b2) (w 0x11e005872f0016 0x1b92064c2270bfd 0x23944c189bf1166 0x33616886750cee)) (q (w 0x7542d0829702f1 0x33451487e9003e 0x39644bf840711ea 0xb442c780e308f6) (w 0x46616884ca81fb 0xc4a0a3c00b0019 0x2c490814701fa 0x13643498e7d0a8a)))))) (q (q (q (q (q (w 0x245c28f80470016 0x11c6ad80fd8016 0x3f430640478016 0xf4401341478016) (w 0x19dc06f83350126 0x114c2958c711452 0x8a41458e69080e 0x51c2c78c0b07aa)) (q (w 0x3f46af804705a2 0x2c07e8eb10016 0x2c2f98e7c804f 0x74c17d4047804e) (w 0x17c5ac81a28127 0x5c41308041069a 0x1d6408c85611852 0xc42a285570626))) (q (q (w 0xa04145829904e6 0x22fc49085d709b2 0x36424640418e5e 0x50c0ed86c101c6) (w 0x17042ae833503e6 0x13841b388e511ba 0x24c1eb86750cf2 0x1042958bef1452)) (q (w 0x163c34982d10136 0x9c25a80471242 0x2c2c040278016 0x9f2013c0270083) (w 0x1bf41ec4047946e 0x2bd459e819081b3 0x30b413a40fd8012 0x83c10989488233)))) (q (q (q (w 0x19d43728bf3048a 0x234431a88c11312 0x6a45f941439d72 0x19d437282b517de) (w 0xb4431a88c11312 0x1f242db414781c6 0x121c2c484d70b1a 0x26244df82b30442)) (q (w 0x2dfc6ae414d878a 0x23044f386c708be 0x245a0b5c47b0c6a 0x27fa0b8c5f31816) (w 0x1720bcc9410aae 0x70400a86df076e 0xacc15a80350442 0x22446088e5024a))) (q (q (w 0x17617d88c50cea 0x2234597856501b1 0x8206cc8730f66 0x19d417f80d90aae) (w 0xa2c31b88c111ba 0x93425685ee81b3 0xd400a890d0642 0x36409181250112)) (q (w 0xb2416581790052 0x1cbc04d88bf00ba 0x56139828b01c6 0x1c1bf84eb0205) (w 0x24840908917002a 0x38c0058273004e 0x5c418985f30142 0x2c73e800b1242))))) (q (q (q (q (w 0xa606b8344802b 0x9cc1408305008d 0x18ec00e84eb11be 0x245c08c841d0da6) (w 0x1cbc36b80070be6 0x540058921117e 0x560058e7d004e 0xc62023c2510321)) (q (w 0x17da02ec57514d2 0x171206cc0150bae 0x1a9c28a83b907f2 0x63409f846302a2) (w 0x120423f801f0d72 0x23942a388dd056a 0x2fbc33a86770cf2 0x23e435e82810006))) (q (q (w 0x2240a3861f04f6 0x155c43987b30286 0xb441328021047e 0xc62001c0e30136) (w 0x1c241d08841029e 0x25c2f28007087a 0x370c75c80350112 0x36400182730516)) (q (w 0x9c00583131242 0x187a001c0150142 0x35c09189c100d6 0xa601488c4803f) (w 0x224037801f1c4d 0x26e01a88bc803f 0x30542c4410381ae 0x2fb41e5823f0922)))) (q (q (q (w 0x53200fc357003e 0x2c6a08cc3dd01ae 0x46400381330206 0x39a433a86771182) (w 0x248406c801f04e6 0x175c16880030e5e 0x9c00580a1002a 0xd945c38ac88007)) (q (w 0xc020401588f6 0x52400589168007 0x155c086401f8006 0x17a013c00b11f6) (w 0x1acc3bc8d09115a 0x4ec0a281350242 0x1042ab80308083 0x17e001800b003e))) (q (q (w 0x1042ab80270041 0xc005805f003e 0x1cbc64f8ea4803f 0x245c0208557117e) (w 0x2c0908149003e 0xe00585810006 0x84c17f401f8be2 0xa843704027850e)) (q (w 0x17e2aa87b48083 0xd472f88f90e95 0x1c31e86eb0886 0x2860448097011a) (w 0x13b431e84370a2d 0x1b4c72f83ea81b3 0x40e56984bf01c6 0x1b6208cc6650201))))))) (q (q (q (q (q (q (w 0x1a41a14121890a 0x21c7138aad18e6 0x1a8c0778323067e 0x1a675e8357026a) (w 0xea016c02d10d1 0x4fc30b81f91c66 0x11d40d040018002 0x2e5c02e403b875e)) (q (w 0x17618c83210aea 0x202a043c233175d 0x1ffc394881102fe 0x1e7c0bf87a4827f) (w 0x23820a1c7930e46 0x51e6db835106e6 0x14cc5be837514f5 0x3620a6c3571542))) (q (q (w 0x29ec004415197ea 0x5fe1c7860e82e3 0x6363b183e710c1 0x63e44c81d90eb5) (w 0x220cac1c70011 0x864004419783f6 0x67e29b80088337 0x220d0ca5d0011)) (q (w 0x28f400441a99612 0x6f662e80088377 0x220e2cbcd0011 0x339400441c797c2) (w 0x75616c800883a7 0x220ecc28d0011 0x319c00441db9986 0x7ce234800883cf)))) (q (q (q (w 0x22060c0c10011 0x325c00441fb9a16 0x81668b800883fb 0x22104c3a90011) (w 0x1240044211942a 0x31606280088093 0x22109c6210011 0x275c00442198b32)) (q (w 0x88e54f8008843b 0x22112c81d0011 0x1b3c00440818102 0x8de39a8008844f) (w 0x2211ec54b0011 0x37c400441eb83d6 0x9361ad8008848b 0x22128c7130011))) (q (q (w 0x2a400440418082 0x2623280088153 0x304a007c00f000d 0x330426a42599472) (w 0x2d8c233425b899e 0x9a60c989e084c3 0x3a136c00311ed 0x1e4c5f18a29094e)) (q (w 0x6a13ac7a505a2 0x5e41c9427d8aae 0x25ac704815f01ae 0x237c00388cb014e) (w 0x37fc13e888d09d6 0xa2c1368693122e 0x248413685810696 0x22406b8e08814f))))) (q (q (q (q (w 0x104c473800682bf 0x6c14588df09d6 0x9b42c080a7122e 0x29e490826d0696) (w 0xe4a02ec84100b9 0x1e0c4fe813d02be 0x3ac45e413d8516 0x3d445e40eb9bfe)) (q (w 0x385c0e0824882bf 0x9540bf8249917a 0x9562f980a682ff 0x62142c16303fd) (w 0x1cdc3bc8d59090a 0x7fc0b4827d1126 0x19dc47282490626 0xa14738861d0cea))) (q (q (w 0x99434985811bfe 0x29c13682550a3e 0x66490826d0696 0x310406b809b11f5) (w 0x13742bc409b9116 0x5dc06440a789c6 0x2db40808b1b000a 0x3262f88018800b)) (q (w 0xc4c06b835704cd 0x103c3728a5f0642 0x19d4044844311ca 0x2fbc63880070eb2) (w 0x224c04d82d1060e 0x8a406480190b52 0x302204dc8f70b02 0xb444ac81cf0382)))) (q (q (q (w 0x32404d85571142 0x245c349822909b2 0xcba04dc8f70b02 0xc4c47d847b0776) (w 0x39ec2c082d10aae 0x23dc04d8545042e 0x136406489170b02 0x157c4bd409b8d26)) (q (w 0xb4423d83bb1176 0x38220b4c5571126 0x19d404488e515c6 0x5de1688bef18e2) (w 0x73e18981690035 0x26c48b8581029a 0x26e26c80c90d26 0x245c2c0814911ed))) (q (q (w 0xfc394414d8136 0x20043fc827102ba 0x26c1a5814c807f 0x6204dc0190bea) (w 0x70c3ac414d8bea 0x22404b808d000e 0xeac123877882bb 0x238406b84750246)) (q (w 0x21cc3d9835707ba 0x11bc01a803a8387 0xee1ab88bd1c4e 0x2fcc1dd8b2f00c5) (w 0x26a433a86c70506 0x48c31b88c1118a 0x70c003803b01ae 0x155c3d9887302ba)))))) (q (q (q (q (q (w 0x47400c801d05a2 0x5760648e7d0136 0x1c1c7814f00b9 0x5458d84bd0112) (w 0xd431a86c90eba 0x38c481849f00aa 0x574189816908f6 0x245c08e8e7d05a2)) (q (w 0x26c06486930b02 0x122c0d1405d829a 0x26e6ff80eb02fe 0x391c3ae82890311) (w 0xb4404d81ce81d7 0x245c34985811cfa 0x17d402e82650192 0x3074083405d8032))) (q (q (w 0x26e09a89d11afe 0x16040a4834b11ed 0x642fa805d122e 0x2c6c06b803a8033) (w 0x32614482a480bb 0x18d406b898913bd 0x1e94438805d0076 0xbbc40b41079052)) (q (w 0x262c37241499032 0x14f4309414d927a 0x53e29d8535069a 0x5263c680970291) (w 0x1d2c6a3809105d5 0x2120aec801000e 0x1d8c35882890122 0x2f7427b4085831a)))) (q (q (q (w 0x214315810f0f06 0x20a44388861076a 0x107c35640858452 0x1db4315874d1c1e) (w 0x3a1c1ae865482ff 0x116c25e80a702f6 0x25dc37986750e22 0x19ac47280e50d7a)) (q (w 0x704158811f0cda 0x11ec0bf82d1029e 0x29e1da81210a3e 0x2fca042c0851021) (w 0x19d45b681010fc6 0x19ac47289c10c16 0x267c46640e58cda 0x2bc3fc410185f6))) (q (q (w 0x53e756878c815f 0x1e8c3ca841d073d 0x5ec6ff815e82f7 0xd5c5f68457000e) (w 0x89c1cf879482bf 0x26f20c4c63d0826 0x78c3a68e0f005e 0x10740d989050c56)) (q (w 0x1eb44138819102e 0x217a017cdff04ca 0x1e4251418d86da 0x22467186630d5e) (w 0x58400d80e71c12 0x18ac0f1854f03fe 0x214203cc265000e 0x159c197418d831a))))) (q (q (q (q (w 0x1e041548a87059e 0x6341da8201171a 0x13ac3c041c3800e 0xed40e184c7014a) (w 0xdda052c007031a 0x294437877504f2 0x1c0bd802f00f2 0x2bc0af84ed0a3e)) (q (w 0x62413280190022 0xbe00c801104ca 0x1e601781f70031 0x1e9412c8a251cd1) (w 0x1c05d87930be6 0xddc3b240a58f46 0x1e3405280831ad6 0x6400887a30f16))) (q (q (w 0xba052c079005e 0x103440840af8be6 0xa143b58083015e 0x203c052802f0032) (w 0x2e474a40af8ff2 0x1db40418425102e 0x58c54d874d1c1e 0x1c41381ff02ce)) (q (w 0x17cc09e40b984ca 0xa140bb859302ee 0x1e1c09088a6827b 0x217c1da862b0be6) (w 0x20c09e8a3f0516 0x29405782290172 0x1e4003802f0032 0x1a4581402f84ca)))) (q (q (q (w 0xac44ab82f880d3 0x38343e381c10416 0x12940438a4c80f3 0x1e611480790326) (w 0x46c029833901a5 0x932029c07d05da 0x35c21483a5095a 0x3c09a812b00a6)) (q (w 0xada029c07d1d46 0x13444c486db0466 0x70460b84a50cbe 0x14c3e3817d0326) (w 0x22404c80790592 0x3c1da8ea30452 0x1e8c51c827480a7 0x1a43c9816f00a6))) (q (q (w 0x38546ce8795083a 0x3c276851f1276 0x9943d18a4f005e 0x443c2878d0f16) (w 0x1bcc05a40538032 0x1e9412c82d1094e 0x1e4c03cc5f30f46 0x1e8c527800f0176)) (q (w 0xbc2043c78d04ca 0x14c043808300f2 0x1e8c527878b0f1a 0x3c00c801104ca) (w 0xbc09a81ff005e 0x12f447f8022805f 0x1d442640239936 0x84c15c81910056)))))))) (q (q (q (q (q (w 0x4464284d503ce 0x17da008c02f0032 0xbc00c8011007a 0xae221863c8023) (w 0x3243aa80110032 0x200411488190612 0xf62f88010805f 0x14e00c89250021)) (q (w 0x20043c5834f00b9 0x43c2b382fc80bb 0x19d436380ef097a 0x1e2c1a788c10076) (w 0x17640087f900ba 0x74203cc0f51c11 0x206c3c6803b002e 0x239432340878f5a))) (q (q (w 0x21c16882b10776 0xb4407282b0810f 0x41c04388190f2a 0x1a46ce40878452) (w 0x1e402e808700d3 0x2fb400e8ebd08ea 0xf41ab85390382 0x14c043c0070032)) (q (w 0x21a029c03d0aa6 0x14c1aa8bed08ae 0x14e02983790032 0x159c0c08b5505f9) (w 0x12f420d84150722 0x9e23d80270366 0x1b1c01380b3069d 0x116c35f89830cfe)))) (q (q (q (w 0x20443ff847b076a 0x200c3fc880b1002 0x64276851f0f56 0x5244144087807a) (w 0x218469b8e788133 0x1e1401340a58f4a 0x12013c79f0f26 0x1658d810d041e)) (q (w 0xa1c00280270f29 0x19d42b78bef17e6 0x27044bb860b0de6 0xac4336866b11ca) (w 0x147c04c80a505a2 0x8a401e801909da 0x205a002c007010e 0x2862013c819014e))) (q (q (w 0x8542f0831711de 0x1c445f985610ace 0x19b447289770cea 0x6c01382d10562) (w 0x90c00280851bfe 0x32ec0ec81c10322 0x8a400c803d0022 0x14c1328007010e)) (q (w 0x1e940f88860800b 0x18c1dd807e804f 0xa1c35886d30616 0x16fc08082f70506) (w 0x216c42987930f62 0xb441148265000e 0x1e7c1dd8416814b 0x2940a6847b04b6))))) (q (q (q (q (w 0x8a400384ed0a3e 0x53442840a785a2 0x26401380a70f2a 0x133c11480070a3e) (w 0x15c27f838a814f 0x245470681a1043e 0x14c40538dff1952 0x21c00c803d000a)) (q (w 0x160298007069a 0xb4422d89870561 0x39e4071878d17c6 0x15c2057c3b50452) (w 0x96c0eb86f517c6 0x2bc0e08535099e 0x147c6c58359076a 0x1409a81ff0452))) (q (q (w 0x14c01e834d010e 0x24e2002c0070032 0x26bc5b68401006a 0x12f436986c70c76) (w 0x32e40708b4d0722 0xdbc6b240af812e 0x2bc3c58dff02e2 0x5740d9841b082a)) (q (w 0x200c3d584ed0a3e 0x2044400847b1016 0x1c3ff83b5007a 0x2d60088019124a) (w 0x2d401fc03f069d 0x644928007010e 0x15c3e340b58022 0x7fc45a84ff075a)))) (q (q (q (w 0x15e2888dff02e2 0x1bdc3c68611166d 0x362c1da825b03ae 0x8a402b8027014e) (w 0x14e426781c1016a 0x249400380050a66 0x14c00c80110a3e 0x672002c03d0aa6)) (q (w 0x2845e181270072 0xb6c31581830f16 0x18ec3a582fd021e 0xa0c14482870cfe) (w 0xe6402582150da6 0x1ffc394847b027e 0x1fe440588011022 0x6413287ab1006))) (w 0x4b8022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,479138344104275398406549013151617927692294),(1,16644522015),(2,71032656962541076001742903),(3,1753174),(4,4685689732003375055817991654735903),(5,136354945515551),(6,136354878382177),(7,704545),(8,136355213951031),(10,351612753667989165536545333270),(11,309515236545769524621889232925),(12,129208052826167),(13,1302640),(14,1794160),(15,16980066335),(16,7651328026),(17,1282437145256402877394963038084279458156773405),(18,1843312),(19,41875103823744979418439135667757211698),(20,436958948710481234456654919306464085663766),(21,136904701567129),(22,128657893703713),(23,39050616175739965494661144911531999263),(24,15100436592),(25,136354945843383),(27,129208120205495),(29,581898012834786701848747442207),(30,139103993020471),(31,123157785034785),(32,16711606441),(33,118209782210674),(34,12550856818),(35,945857638117474418),(36,8523418181985845526698),(37,5111749119646574592147980481388576),(38,15503646784),(39,1117021915707793522),(40,86745039725303814443991066),(41,71032657030095070412300343),(42,539798076791228337436114542617),(44,710648308621402374773447770127),(45,623992510224929416717212721184),(46,343043676472484178250909617313098305585207),(47,15704399907),(48,614073269742803600643432112154),(49,67797768039999964398932169738355474454),(52,8671010169317412290593),(56,129207314743453),(60,14698143894),(61,6899793938074766155806),(63,1282431698577887532887232733366562950807289887),(64,1040434329803808883),(65,129208120254683),(66,5111721883151140871131090297479223),(67,4766920919889062275745259704500279),(69,100612965269530),(71,41376765168363263384443223655139500058),(73,37783211994006760236449824),(74,70730683852126443927748641),(76,41875225666765681912088449600648044576),(77,123160000454689),(78,1013428127416893582),(79,1042382087327481035551121268767),(81,318542681460315040640108562946733098934296),(82,19915346203449022451408176926439476654948282196000),(84,127008291586193),(86,136901479833714),(87,1238340963341931130894784687773971502226555804264211677215),(88,14315123814493904920648),(89,10671104033),(91,58654213782778251633642296189116481565),(94,47758325767883440792018972),(95,12214255649),(96,119307683184793),(97,123706937647249),(98,136351992594552),(99,123707273224246),(102,6510963002542203947807878729392159),(104,29318849468124207614500886),(108,1121523315238305934),(116,8523359635189951357043),(117,304928560693283888381161102029654516490272),(120,120960977428594),(123,39461938150166757315176349699717342854711643226144),(125,136903627563122),(126,1058446529826791566),(127,64470093344386203849759068954793607185),(128,215421214094086426220741001247),(129,36225154660049913781514436500005314574),(130,76170591758937146599866416),(132,579423642696077408315296374816),(133,8523368639639487447063),(134,981886980864598043),(135,138550948626493),(136,120409946300530),(137,11806627855084101566494),(138,12550774955),(139,846779545558401138),(140,130870463116266168224366623),(142,10604134430),(143,284754017687187867269845041178),(144,4612095891077415190557),(148,5111746632279412793799378370551830),(150,136904701427881),(151,104576695600647841765367834),(153,299607786041985620508739362830),(155,86871888822305),(156,86871888756769),(161,871585958027035499216826007582),(163,1040451924875911282),(165,136355213959288),(166,2535526531840143661293822783258655),(167,14697365534),(168,136904701567118),(169,123155772473377),(170,614089292142412062839660240960),(171,86871620321313),(172,9150639002932662968375),(173,34760011924706101771321366),(178,12148154512),(180,623991297203860559581059440672),(181,710642567847198789508945674266),(184,13960298655),(187,393702715667657787947958591520),(188,8486340029203354198075),(189,74961665777194030149664798),(190,11812552846),(191,30243162091989345605532921180316762140),(199,846825948905777046959218540599),(200,12081004712),(202,15772000427),(203,11879669903),(204,12282306727),(205,11879686289),(207,129207784546477),(208,11409891470),(209,1277980),(210,1396198901304148006),(212,15772262545),(213,129208119943282),(214,7748465774756885626994),(217,19109802627395240610011181250072821792),(221,127005405561001),(222,12416532649),(223,16644907145),(226,12349530271),(227,1053968771273375903),(228,129205167038621),(229,129205166882958),(230,11476983951),(233,1022419932166848682),(234,1121525515335049330),(236,136904701657257),(237,15772123323),(238,3166841946426044148029137236295895989476368410),(239,15089702383366206349318),(240,15704965174),(241,136351656902713),(242,98967926169768),(244,10604478497),(245,8375664074963968802930),(247,15704752156),(249,127558852821161),(251,129208120254679),(252,15053106169082507141192),(253,127008761004201),(254,134705946517685),(255,1310879),(257,96768433111182),(258,138554237534395),(259,1416118678538576896143515113662440446512678655508907024401),(260,9298217461877927280794),(262,69819930703770761120120864),(264,127006143864982),(268,1117019716348854414),(269,11879653521),(270,2880342351894699334834249099640858),(273,127004935708817),(274,127008022716480),(277,1040449723704852630),(278,12215115830),(279,10738720922),(283,136904970092731),(284,12148170866),(286,130872344585080843985477654),(287,12282388594),(288,12550824050),(290,1058472368820109454),(293,963203790936997240536834424849),(295,917534),(296,136904835915959),(297,86446866914381592246091807),(299,14429937823),(304,767592644287603506904402681881),(305,75264635128894884081279129),(308,50474866843942231130456086),(309,127005942538418),(310,136354878406814),(313,15436529718),(319,554663030772336848386302378015),(322,15100797085),(335,1053942378966736919),(339,102815948292238),(341,15704719384),(342,8634085150470546792537),(343,106393737087166692446355488),(348,15503532199),(361,114855701297610190408613948),(377,1008892088773951521),(379,71947000857817277339220382600986361878),(385,127008694263950),(388,8265123232001669980187),(389,37361029557394780168056576227783341733437218488351),(390,129205167120538),(391,27808651527870649867673622),(392,129205167063182),(393,15436824666),(396,14228750536),(402,8523382168583801094294),(404,1117019716349010086),(407,284745856294081232413839851546),(411,120410080493710),(412,121510599196814),(419,55616786528941771532173456),(420,130869429999517199419834399),(421,1302561),(431,1032495794575179479080858001434),(436,129205166882930),(437,13758939278),(440,1135030264956944477),(445,1135036313881780394),(446,12550840477),(472,16913350780),(473,136903292002418),(477,37783101264017565484982304),(478,15772000401),(479,120410819158130),(481,14295916658),(484,14430134386),(485,14698569842),(486,981904030141407347),(489,1008903634921177121),(493,284753715345052498620269723679),(495,12765583798204147130397),(496,1035951070201520161),(497,5801348568476083476723689440600095),(500,101716906524814),(503,116561789722766),(505,11474266657253639839758),(506,4543715363933145492492729298616464),(509,26296202859673312393682958),(535,127005875159182),(541,1008925627905581208),(543,86868935581729),(548,1053921485226065969),(552,9150625515781200420979),(553,36574286156377732552253472),(558,240188176272891670371462545434),(583,12214255646),(590,139103053766856),(597,129205234262170),(616,194620672491619),(618,129208120270962),(619,15705358563),(620,15436898419),(621,15705333875),(627,15705309280),(648,13557612703),(654,623987673119901099171604856862),(658,940939013525403961419945697309),(671,579393721486876025016562384936),(674,138554237534427),(675,1032495794575179479632694444058),(680,1058458625931321514),(681,138554371571884),(689,76171477175660780352585842),(693,124807925784691),(694,75264229494205337833234615),(703,1013428127752880278),(704,1884224),(705,102815746965618),(707,134155586650226),(708,134154512908402),(714,136904701657289),(721,136905641074802),(722,136905640812658),(730,1135041810500321395),(733,50478224155869445255217178),(748,136354609979506),(770,128652457885712),(774,136355147202680),(780,126458200146062),(782,11806461178467179749408),(785,130306356625550),(789,10671595673),(792,3547421),(796,37783211921949166198456352),(797,3547423),(798,15503917271),(800,1013397337870090382),(803,15200680102428179562528),(806,963870386419859479),(807,136899802136609),(809,126035128862779262621941786),(819,8634085150470546735193),(829,129206173704365),(831,3547457),(832,3187043),(839,127008761372825),(841,15436562490),(846,29319845736440270149992480),(852,2398324455051618361358),(854,284755528881373903497283764246),(855,3514711),(858,124259512279154),(872,309521584070549411513952895005),(892,129205167079578),(910,940940819941210074808477777952),(919,1917158),(926,1139526166391963754),(929,1139531116342476954),(976,120410080764018),(983,9298001285247925452954),(995,11812520078),(998,6899906535768945041562),(1004,1121520564580032626),(1017,1135041810500395123),(1030,103366643630194),(1034,134153036587122),(1059,8634040080387332194393),(1090,1121520563573293170),(1092,103916399558813),(1096,16375799922),(1106,103366643654770),(1111,126453434687504),(1112,1040451924674093198),(1117,37782916774043986778521632),(1120,3383583),(1122,19647258430245742634549270),(1129,129206576586950),(1134,3449209),(1138,3383611),(1144,19647221500728248306376718),(1147,15436333086),(1150,842273747041992818),(1153,309519467786282299260091490318),(1155,711647912471961630),(1156,12617998506),(1160,12802558334100885135386),(1161,12617998509),(1163,15436873824),(1164,127008761389254),(1165,537320986753730234229943689230),(1169,1121511768352768114),(1170,136904701567180),(1175,1121499123700424818),(1177,15705260122),(1181,123155906691105),(1182,86441553801713007995387935),(1185,123708346867854),(1187,123705729663121),(1197,725165861937872960),(1202,19647258394216945615552526),(1204,1139513522008596634),(1206,15503909019),(1211,3514721),(1212,2892097),(1215,309520072249192106574746091552),(1217,3383643),(1218,1121520566325100658),(1224,29319845686888028388589600),(1226,127008023118026),(1229,3383607),(1232,19647073926779507122053142),(1238,26599578080260235488083990),(1239,3383639),(1242,16624574865262352122691598),(1247,3416445),(1248,3514655),(1258,139100771557490),(1267,3416411),(1274,15704768542),(1280,100616455315570),(1283,19647110820264355939139598),(1284,8265123215508995563547),(1285,102265051283517),(1288,1445719259778662482),(1289,846816880043695580120248672326),(1292,1135030266030686301),(1293,129206173802669),(1298,3039553),(1300,37783211921949166198521888),(1301,37783211921949165929889821),(1304,102816753819802),(1306,1950094376806252576),(1308,9298275992726473170974),(1325,1121530463204606041),(1328,1396207697464320022),(1346,136351858401432),(1363,129758144512187),(1367,29319808829440772280672285),(1372,12282405017),(1373,27808651527870649867649038),(1383,134702725243050),(1388,127008023134358),(1389,12765709902292852490266),(1391,1013413832088191132),(1403,26599578080272879938953242),(1416,15975443353523980795952),(1421,10551929453568162258970),(1422,102816485294234),(1433,73752592536779443454320793),(1442,10671497359),(1443,136354945843415),(1450,123617277192009961460531234),(1458,1135011021960126620),(1462,10551929453568162258958),(1478,1117015867252408409),(1485,111838699131638170830815282),(1502,127008761258150),(1505,29319845686869884500394006),(1526,14765744330),(1527,11806479192865622130720),(1529,11806479192865622065184),(1531,127008761372838),(1536,12765561280206010277919),(1541,126456119107681),(1552,127558852731046),(1556,1035907086716248113),(1560,120960977641626),(1563,12349530278),(1568,26296202859679909463449614),(1570,15704997946),(1575,102815008759950),(1580,102816753819818),(1584,139100771688618),(1590,1013397337601654926),(1594,103366643630231),(1595,129207784521915),(1608,8634112174271495725198),(1609,9298167934925336166493),(1613,29319845686888028321480733),(1620,11812552863),(1628,27808651527870649867649046),(1648,1040418382992457758),(1651,1139513522210095258),(1652,128655344058510),(1656,7896044219949998620695),(1661,10588822941716789379103),(1664,9298212975316300472413),(1676,842260002139545633),(1681,83570400698401),(1688,1134992875521319005),(1706,129207314751630),(1723,15503655095),(1724,16644915320),(1727,123155504037921),(1737,981868287690743863),(1742,123155906789409),(1748,1008892085954682913),(1749,1116992773749678110),(1752,129758144315579),(1762,15503646777),(1776,129206643695786),(1782,128657491804302),(1785,26297162157928485549760526),(1788,11812552870),(1789,12765664862997775466522),(1790,15772115115),(1791,1302671),(1794,127005875323022),(1795,15503646887),(1796,10671571094),(1797,128655344214185),(1798,11409866894),(1800,129205166981262),(1801,12765664863547799822362),(1802,123155906756641),(1804,12684992654),(1810,11806974655895244832800),(1811,129207314825370),(1812,8043465012764586795031),(1833,127005875388566),(1836,2535585955985303143781221217329166),(1838,7505105637502890508614596360028190),(1840,102815948218510),(1844,96718677800160054364004384),(1846,86871082672158),(1850,1916992),(1854,16913318012),(1873,1187983),(1880,128658297323616),(1884,309512515282083774287235506198),(1885,12987516713378798632992),(1886,15772377239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457481 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x37ca02bc51d0f29 0xe3c08140a1876a 0xbc2098443006a 0x99431e8151132a) (w 0x2142017c0110032 0x1d02052c861014a 0x1ef444388a1040e 0x1c04c80a5029a)) (q (w 0x13b428f8057005e 0xd4c00885b90032 0x140d4804b0452 0x412053c03d00a6) (w 0x35c0878a19023e 0x104c21d80c10c56 0x5940da85b50baa 0x13fc3e3820b043e))) (q (q (w 0x378429981c109f2 0x5440b885110352 0xd4c18a8dff0c46 0x29c6ff8151000e) (w 0x14c01e80110096 0x14e00c80050352 0x29e6bf862b02a5 0x140d480531276)) (q (w 0x5c077876c800b 0x20a40a782290076 0x1fe43d6881b1032 0xf402e4053807a) (w 0x3bc068878280bb 0xee3d2803b012e 0xec45d82d10775 0x178417b871a8077)))) (q (q (q (w 0x21c43ca82d1012e 0x174114803b10c6 0x1c00e847500a6 0x14f44928ca917da) (w 0xd5c29c85510cf6 0xf400880190a3e 0x15a01dc005032a 0x6a41a9802f805e)) (q (w 0x4400c8925044a 0x14e3fc803b007a 0x2641da812102fd 0x8a423d8053000e) (w 0x1fe440c8829102e 0x14e01d803d04ca 0x106c20a834d015d 0x1c1da81b3010e))) (q (q (w 0x6a465489250f16 0x1ffc025847b0336 0x200c40588011022 0x64276851f0f56) (w 0x140ca803d0022 0xe0c017404b8076 0x24944698dff1d46 0x4400c832702a2)) (q (w 0xbe025803b007a 0x1a0465c841b0161 0x134407183db012e 0x218401387a5076a) (w 0x292013c229110e 0x1760038229029a 0x9c02e83bd0a39 0x14c003800509da))))) (q (q (q (q (w 0xec017804b0a3e 0x1e52013c019007a 0x147c013887100ba 0xec01e801909da) (w 0x9e017804b00a6 0x35c4cd81a51c11 0x64c5f9832f0cea 0x32a470682d10416)) (q (w 0x1c0138dff010a 0x14c0258229005e 0x1401e81950076 0x6404d8068804f) (w 0x64c08c402f804e 0x3a8c60082030d7e 0xed449d83d30f1a 0x20a440b81ff08f6))) (q (q (w 0x4d401e87f91032 0x6540178027001e 0x3a8c0be403b800a 0x65449d83d30097) (w 0x9a410140538166 0x1e5475180970612 0x654007893b07a6 0x21c416881ff007e)) (q (w 0xec01f822900a6 0x9c09a8005007a 0x1600885f5005e 0xc62013c3c31309) (w 0x7540138885033e 0x44013c4d50b2a 0xa002c019000a 0xc51c40118bea)))) (q (q (q (w 0x1e9416881128033 0xee002872e805f 0x6a01ec0051ce9 0x2c4fa8d790212) (w 0x1426d8b47000e 0x2e01e85f30076 0x37fc4fa86a90555 0x165434780d9006a)) (q (w 0x374488405389b6 0x31140f78a0b07be 0x17c4005405d800a 0x1a65a280a68017) (w 0x4d40ff801f13e9 0x16a005c0050016 0x1ac4369807f00c6 0x21dc43482f70616))) (q (q (w 0xa1c141805f0aaa 0x17d411482d10202 0xa7c0a68933003a 0x27d40018053000e) (w 0xec401d84ed04ca 0x39d462282290016 0x157c45d401f800a 0x7bc24583bb0046)) (q (w 0x21dc434875b0c56 0x5dc14482d10aaa 0x24cc1da805c8047 0x21ac3ae801d0c56) (w 0x14c00382890046 0xec400f817702b2 0x31141148e750016 0x17d413280050076)))))) (q (q (q (q (q (w 0x39d400f817702b2 0x1413283b1188a 0x443c5401f8016 0x18ac21f4023807e) (w 0x15544358da91a46 0x27d201fce75005a 0x33a2029c03f0022 0x8bc09880d70b76)) (q (w 0xb4411480531bfe 0x4d41d88c451cea 0x2e002800b003e 0x54200fc0051889) (w 0x2984674405d9bfe 0x83443440638112 0xf46bc85550516 0x93a03fc03b000a))) (q (q (w 0xb203fc07f0006 0x1403f802d8aaa 0x17c403fc003049e 0x111c1df8b32810b) (w 0x21e05485a30936 0x26600280850761 0xa240468eb91265 0x1743ad81470f3a)) (q (w 0x2046c02b124a 0x25dc39c8b6d0072 0x19f406f80871182 0x2fbc46281290cea) (w 0x21dc042805f05a2 0x15540468007012e 0x1fc01e803b0132 0x6002800b003e)))) (q (q (q (w 0x68c2c48221002d 0x22c404385a3077e 0x77c58d40179d46 0x19d401c81f91182) (w 0x1ce45f989651176 0xa1c29f80170892 0xb4420d84150002 0x1c04b887700be)) (q (w 0xec04c8555011a 0x2c00f807f007a 0xa45f74039800a 0x164125402985a2) (w 0x112439c896501fe 0x5e43b82d1002e 0x106c01c82830001 0x1c04b805f002e))) (q (q (w 0xec04c8555011a 0x2c00f807f007a 0xeec3234001800a 0x9941f18d011182) (w 0x5e2aa82d1000a 0x199c3ad82890051 0x21404b80170002 0x2642aa808d000e)) (q (w 0x7c03f803d0076 0x326a000c0050016 0x122c1dd88bb0abe 0x11244d0401785a2) (w 0x7fc048819302c2 0x7bc315875b19d2 0x46708dff002e 0x2c2aa808d000e))))) (q (q (q (q (w 0xec01e807f003e 0x142000c0050132 0x24cc086893d08f6 0x1fc0158007003a) (w 0x7c04c82d10076 0x140008895007a 0x1d7400e80548017 0x404c803d0016)) (q (w 0x77431880f68017 0x2fbc5f98283050e 0x194c05b8677097a 0x1df469880dd043a) (w 0xa643d87b705a2 0x24cc014862b01d5 0x37fc02e8007003a 0x444a800b0f3e))) (q (q (w 0x14042801f0132 0x139c01d803d00fe 0x6002803f000a 0x18c636400b8be6) (w 0x1712014cdff000a 0x211c3ad818f04c2 0x74499402b800e 0xa401585550a4a)) (q (w 0x26fc46e828503de 0x266c47289af1306 0xc0c33a86770cf2 0xec46bc8dff1cd2) (w 0xc01d815913ea 0xf4000801f04ca 0x42fa80050016 0x1600280530003)))) (q (q (q (w 0x6002834b0001 0x245a002cdff19d1 0x4136822d001a 0x3600082728017) (w 0x8b200fc0e71c11 0x371410640298002 0x1e7c3d1878d0f2a 0x2c00180010f12)) (q (w 0xee055842e8073 0x2c01c8dff0052 0x65411881908017 0xa04044817d04f6) (w 0x2fcc5f780150416 0x11ec72c80cd006a 0x160473e831305a2 0x151402088f70d26))) (q (q (w 0x3400585f109b2 0x3f40ba4015922e 0x7141518039853a 0x340558131003e) (w 0x5600580151bfe 0x1cba01ec5f10015 0x2ac03c4015802a 0x5a4071808a80a3)) (q (w 0x1a4c2c089170626 0x3ec30c835711ee 0x3400580150be2 0x248c13d40558e5e) (w 0x16611f8ebd0796 0x16602c84d70d69 0x160473e89030625 0x15c01a8693122e))))))) (q (q (q (q (q (q (w 0x5400685f100b2 0x3602a8ea30016 0x7c01c40558052 0x2ac05681c503fe) (w 0x10c0e3401f9bfe 0x3402a8051003e 0x1fda006c00b002a 0x1c424e8769002e)) (q (w 0x561ab8bed1aaa 0x19fc2508bf30fed 0x85447886d30ed2 0xd47518727055e) (w 0xd5c5f68475002a 0x560f087e70fe2 0x11ec1dd80cd17e5 0x1f9401e87f705a2))) (q (q (w 0x1fc43f38789002a 0x5600087df0fba 0x1f1c0f2829d1aed 0x5e70380411c0a) (w 0x281c044822b19e1 0x202c3c58729042a 0x2fdc2b68c20803f 0x38a201cce070c7a)) (q (w 0x37e41058a070012 0x1347038191032a 0x1c01b8057006a 0xa8c14e801f0072) (w 0xd47518d770502 0x381c020804d002e 0xf4005800d002a 0x136c12885028013)))) (q (q (q (w 0x547038009003f 0xa4004c00b001a 0x340048dff002e 0x9c0f040098016) (w 0x4005800d0012 0x9ac70581ac802b 0x5e11f83cb015a 0x54703802719d1)) (q (w 0xa60058009001a 0x230433a8bef0761 0x394c1408089024e 0x3a8c02b823f04d6) (w 0x1346228029006a 0x242f88027002e 0x1400680150016 0x2400a8e07004e))) (q (q (w 0x3f2004c00b001a 0x24ec70a8ea31572 0x3605581308017 0x4d4005801580d2) (w 0x1cbc0008009017e 0x3f414d8d768017 0x5449d8e151d46 0x2fc04a8015826a)) (q (w 0x1a467440178002 0x2c7038015002e 0x260008009017e 0x2e000848f0022) (w 0x4613685f50011 0x15fa00ac5f504d9 0x28d435f4017813a 0xd340188dfb1852))))) (q (q (q (q (w 0x1cc00b80070c32 0x1a4c2c0831302f2 0x251c6ff864100a2 0x2ac70480d70012) (w 0x11a00bc0110016 0x28040398a85035e 0x31b400b85f5038a 0x446ff80ab1c12)) (q (w 0x32008c0090016 0x2fc00a800d9bfe 0x240008011026a 0x566488dec8023) (w 0x1e4c01783b51421 0x643c58451099e 0xc0278033006e 0x7dc00385f3009a))) (q (q (w 0x17d4008800b0012 0x37fc01d40178012 0x5e0058011002e 0x17d400b800313e9) (w 0x381c00b80050012 0x1bda005c0110016 0x35dc2bb82811622 0x641da8e6d099e)) (q (w 0x1e4c3d284510066 0x17d4001804f0106 0x242f9800d0046 0x2fc026800f026a) (w 0xe00880010016 0x1400180530015 0x2c05f8e070006 0xeca000c0010022)))) (q (q (q (w 0xd5c3d040038792 0xd5c63b84d90002 0x8d400040058002 0x2e17180008013) (w 0x2006c2e10001 0x904000400f9bfa 0x5e07c80008023 0x200cc2bf0001)) (q (w 0x3cc00040238576 0xa60768000804f 0x2017c2c10001 0xb0c0004031858a) (w 0xe61748000806f 0x201dc2c70001 0xb9c000403d822a 0x11e17280008087))) (q (q (w 0x2026c2bd0001 0x36c4000404f959e 0x1562c1800080a7 0x202bc9090001) (w 0x205400040598fb2 0x17e708800080bb 0x2031c2a70001 0x316400040699462)) (q (w 0x1e663a800080e3 0x203fc7cd0001 0x244c000408399ce 0x21e0e98000810b) (w 0x2045c37d0001 0x3984000408d81e2 0x25618680008123 0x204ccd190001)))))) (q (q (q (q (q (w 0x45c000409b914a 0x2963d78000813b 0x2053c8fd0001 0x12ac00040ab83b6) (w 0x2be37c8000815b 0x2058c92f0001 0x2a9c00040b39112 0x2de7128000816b)) (q (w 0x2022c0450001 0x8ec00040b98622 0x2fe62780008177 0x2060cc610001) (w 0xda400040c983fa 0x3461028000819b 0x2069c2090001 0x52c00040d98422))) (q (q (w 0x37e2ec800081bb 0x2024c0490001 0x31400040e1963a 0x38e4ea8000818b) (w 0x2072c80d0001 0x20400040e784ae 0x3a607480008103 0x203dc07b0001)) (q (w 0x6ac00040eb846e 0x3be0f5800081db 0x2078c2450001 0x94c00040f38396) (w 0x3de0e4800081eb 0x642000c9690001 0x38403180f98342 0x16002872e80c7)))) (q (q (q (w 0xbf43ef8b1b0f19 0x3ac207dc67f0c76 0x2d207ec60d1816 0x1cbc26c80ad0bd2) (w 0x40e068872e81ff 0x367207fc4d901fe 0x3c397410781c6 0x3fe07f8055021b)) (q (w 0x43e092803501e1 0xa2c05b86751182 0x35c47b82730b02 0x3fc086872f018a) (w 0x436008802e816f 0x245c07f8099016d 0x40a07fc5f10133 0x43a081c0ff09b2))) (q (q (w 0x22bc1c4410f82d6 0x2b6c047834d0732 0x18d45e189e7071e 0x43c0038b1b012e) (w 0x9cc73e831308f6 0x15403580d711ee 0x40c07f8005001e 0x245c1f0872f0132)) (q (w 0x3c60580c48133 0x26407e8099122e 0x246751809081fb 0x3f426c80eb0e5d) (w 0x64414e8c3681fb 0x3fe020803d039a 0x10e0c880430109 0x26604c80fd0089))))) (q (q (q (q (w 0x71a078cdff01e1 0x1600280f101ce 0x14404c40f18132 0x3cc00a405181e2) (w 0x14404c80e71bfe 0x11b200ac099004e 0x342028c491077e 0x5439784d90be6)) (q (w 0xb2430e80c68133 0x332078c037014a 0x6c46fc40998132 0xa40f440cd836e) (w 0x1cbc04c80b701fb 0x1600280150bea 0x6440cc81bd04ed 0x3c017800b00d6))) (q (q (w 0x25401781f501a2 0x11426c80b50176 0x16397800f000a 0x7846bc81091ce9) (w 0x136c0028b47000e 0x2bc00e802d015e 0x11ec00083b0802b 0x2e3455786ad03de)) (q (w 0x24cc73a810910d6 0x5ec0f08d79053e 0x2bc26d8b47000e 0x2bc0028015007e) (w 0x24c2ae8452802b 0x35e41d8828b0b1e 0xb242f981e11cea 0xb601280af006e)))) (q (q (q (w 0xb24049c0db1189 0x6000803703de 0x2f2016c02d0029 0x86203dc07b0276) (w 0x155415c81450c0a 0x1ec045819113ea 0x136c012803d1cea 0x540168005015e)) (q (w 0x136c0028b47000e 0xa2c0004015815e 0x35e414f89331cea 0xf24003817b03c2) (w 0x179c2f58589011a 0x601b80af0bee 0x600081070bed 0xb602883cb0ac5))) (q (q (w 0x18f41e484350ac5 0x5b420980d480a3 0x6dc01583ff00fa 0x1f1c1f4899b0636) (w 0x19d4358870b1bda 0x4cc0788349006a 0xa7c73a85550516 0x22c15c811d1af2)) (q (w 0xb2405780c701de 0x144003802501be 0x24a015c0370be6 0xa7c4998e750516) (w 0x68c0f0811d1af2 0x1c16480af0056 0xae01b85f300a2 0x39d42aa81410145)))))))) (q (q (q (q (q (q (q (w 0xac09a81e9023a 0x42f98025005a 0x2bc0028015006e 0x2840f040018076) (w 0xc6c3a180159266 0x142c5de817b006a 0x2d1c00385f30432 0xae403a800f09b6)) (q (w 0xf400080090322 0x1b745cd402b800a 0x40411e8b550dee 0xa2c2c787b510ee) (w 0xa7c73a83b10aaa 0x940f08d7913ea 0x69c15c802b0bee 0x2d1c00380090322))) (q (q (w 0xf4110800509da 0xae00784db0002 0x3a8c016c0cb02ad 0x7cc10c8329037e) (w 0x2403681910572 0x136c01e800500ce 0x40158135001e 0x2592015c0010022)) (q (w 0x5cc06581550c9a 0x17cc028c00702f6 0x334105821b15b2 0xe402181bb037a) (w 0xb240798035000a 0x19c0708075015a 0xe6000802b00da 0x25c4da80db102d)))) (q (q (q (w 0x85436840438266 0x1f7c3fb87e50e4e 0x1f62428a2a80f7 0x36ac3c987a51472) (w 0x64c03d80430f1a 0x2cc0f681a31bf2 0x32a021c2c90322 0x310409981e312b6)) (q (w 0x18745128e5c811b 0x31c046878d0f4a 0x6140de80cd01a6 0x17dc25a80250086) (w 0x3a8c7138ad9000e 0x3cc01a80dd0442 0x38403a80ad0592 0x6ea012c06d00ce))) (q (q (w 0xe401240438436 0x960158001000a 0x27d40f081331ce9 0xc403182c9006a) (w 0x145a38007018a 0x9601284db0056 0x64475180470271 0x9401880e100c6)) (q (w 0x1b401640398056 0x6f4066821b00ce 0x9409a80390376 0x1540158001000a) (w 0x13f46f640018056 0x28a2012c00f0f8e 0x1e9451c8765090a 0xae3c68dab0f26))))) (q (q (q (q (w 0x39d404f81091719 0x1c0f08b1b0c6e 0x136c5a385f3005b 0xe42f9817a8073) (w 0x136c5a3800701ae 0xe60028001001e 0x24cc033c9e7025d 0x23658d86350762)) (q (w 0x68c049c9f503c2 0xa400b8039012b 0x145a380071af2 0x406b800f09b6) (w 0x17cc016817a8073 0x39d2016c0071af2 0xa40d189f50276 0xe60008039001e))) (q (q (w 0x367204bc0170001 0x155439e40998052 0xb741af8634813f 0x39d41d889331636) (w 0x1e92050c00f03c2 0x1e346d5879300fa 0x1c2c6809f0142 0x1cc010805d0346)) (q (w 0x35c04d801712da 0xe40008019009a 0x26c0f4407d800a 0x4026803900fa) (w 0x82c03280508073 0x3a8c0dd81bd019a 0x2c07c8191006a 0x1ac06080290592)))) (q (q (q (w 0x14601c80050002 0x14203ec96d0009 0x6ec0dc8c210be6 0x30400581910572) (w 0x14601c80050156 0x3a8c0f6816515bd 0x87a04fce0d1bf2 0x28605c8e191286)) (q (w 0x279c414812f102d 0x49403d86350266 0x15ac05080351d46 0xac030809f0572) (w 0x68c03e80070bee 0x2ac164805106f6 0x1406280170052 0xae01c800101ae))) (q (q (w 0xac26d8b470059 0x254002800101ae 0x145a380070052 0xac26d800101ae) (w 0x19c3b4402b812e 0xfec31a87f70fca 0x30c025402d824a 0xa46ce81370272)) (q (w 0xae01580390002 0x2c27f89430bed 0x8e4027802f0b0e 0x2447518e0d01f2) (w 0x1cc2f385888017 0xac01c8011021a 0x187473a404b8002 0x494460867503c2)))))) (q (q (q (q (q (w 0x5f402b80350592 0x406b89f5018a 0x1401c802b01da 0x4340f68ade809f) (w 0x12c2fb804f02ca 0xe400080290016 0x407e80050056 0x3c05d80488003)) (q (w 0x14000803309b6 0x27d2000c001008a 0x16c4b2400b802a 0x264443440159cea) (w 0x324c73a855500b6 0x741c783190782 0x734012838b06d6 0x17d404185010a16))) (q (q (w 0x2401b82c90116 0x165401e81d90322 0x3c26d80050002 0xc6419c8c308057) (w 0x13f41c083510baa 0xce00287c7066e 0x173406a810b0029 0x4c0b989f506e2)) (q (w 0x73475183850a06 0x3c00e8033006a 0x1a404585f50106 0xdc12f825d0592) (w 0xf40ec81910012 0x4e00280010b2a 0x12ec4fa8a091359 0x1dc4d780890d8e)))) (q (q (q (w 0x1c20983cd1426 0x9401a800a8067 0x4c50c80330baa 0xac18d8327000e) (w 0x22c03485f50106 0x2401b825f04ba 0x3c26d81d90322 0x2e01e80050002)) (q (w 0x1c72009c0db0119 0x19dc33e89bf12ee 0x155473a886905fa 0x2a41e08c930762) (w 0xdc1648083003a 0x136c0ec81910012 0xf40028001001e 0x7840098932804b))) (q (q (w 0x5944fa81a3004a 0x54400385f50116 0x7640c880090106 0x2c0cb820b007a) (w 0x1400784db0002 0x17d40458d9c8013 0x3c26d81d90322 0x24000803d000a)) (q (w 0x1a005c0170013 0x960d1896d0126 0x3c2f8800b0052 0x4002800901ae) (w 0x400485f50132 0x27d414f80148013 0x11b423a80351c4e 0xb24192800700ea))))) (q (q (q (q (w 0x17d4036801d00ea 0x17c401d803100c6 0x2e00480050002 0xc2007c01303dd) (w 0xc9c0968191008e 0x1b1c17e8eba8027 0x284c35889af0cfe 0xc543f985d50826)) (q (w 0xe1410580530aa6 0x4b428d81bb0636 0x3a8c16480b3010e 0x3cc05680f70bea) (w 0x9ba00ec5f101d6 0xd40f0829f07e6 0xae6fc817d0326 0x7ec019c0b30061))) (q (q (w 0x4c003801d09b6 0x2c00480050002 0x7667d80f48027 0x1f941da80db1575) (w 0x25e40a1401d803a 0x39b43c6879505fa 0x37e40038193003a 0xb245b28a1915b2)) (q (w 0x1d403680351d46 0x2b42fa81a30442 0x42f880af01e6 0x4c0058009000a) (w 0x18f419389188017 0x24ca00ec4db000a 0x3e4fa81e1001e 0x27d41108b650055)))) (q (q (q (w 0x1c2f8803b0062 0x2c0048001003a 0x2e00480e10026 0x1b1c6fd8d93055d) (w 0x18d446083f513ce 0x286401681250502 0xed4483845c8027 0x64c00987930f2a)) (q (w 0x1c1a68df9006a 0x286c04881ed1c32 0x1ac032896d030a 0x5c2fa82f51432) (w 0x42f8802900ae 0x2c06b8009000a 0x76014800a8027 0x744b6800f000d))) (q (q (w 0x42f88013002e 0x9fa007c00b000a 0x13ec1fa85d51236 0x2e46fc80351d46) (w 0x4e2f885f51432 0x384c27d8a5b0209 0x3ec75186bf00be 0x2864075820b043e)) (q (w 0x1e4a00ec5f10bea 0x1934209815b0026 0x3a8c27d83f50baa 0x1c00e80b91bf2) (w 0x97450c806b12da 0x2ac03885f50592 0x42f880eb0192 0x61c06b8009000a))))))) (q (q (q (q (q (w 0x3c00b80290316 0xa400b80250016 0x35c00280010be2 0x10c0c8400b8016) (w 0x17d4179893b01ee 0x3e2007c0af00da 0x193a009c0911d46 0x3c26d81fb0066)) (q (w 0x1400080090016 0x76014864e801f 0x38400780010016 0x4005801d0012) (w 0x3a8c10d87c68013 0x82c2c686388017 0xebc22c87c70b12 0x1abc5b68401006a))) (q (q (w 0x1164169400f9382 0x1f1c01a8df3075e 0x19f438c82fd0416 0x34042a3400f801e) (w 0x2c6c2aa863510d2 0xa7c73a800f011e 0x27d40f083b11266 0x44400382c90bea)) (q (w 0xae42f88323064e 0x3b4000812d0636 0x4417a80050012 0x64400485f101ca) (w 0x2402a8001007a 0xabc1568af6801f 0x193409188c10d8e 0x17244fa8a19019e)))) (q (q (q (w 0x5c01081731246 0x1ac039806500ba 0xc9c005809b000e 0x13406b85f50be2) (w 0x2407680190572 0x14000812d0636 0x2e007803d0322 0x44017802905e9)) (q (w 0x26a00cc0010be2 0x193400a401d808e 0x248c50c89f507ea 0x1cc03280170042) (w 0xb240118e19006a 0x35c07685f50be2 0x1ac004801d030a 0x214002800112da))) (q (q (w 0x3c00480130032 0x42fa803f0016 0x2e002800901da 0x1afc3ca8a0901f5) (w 0x104c082845b0d3a 0xd343e385d50416 0x37b41f784ff09f2 0xebc07685a51d46)) (q (w 0xf0c04e82c900d2 0xf2c50c8003000e 0x61c07785f50766 0x17c4004800b00b2) (w 0x24ca003c0050002 0xd1c4fa864d061e 0x1bc0038a1902e6 0x17d42f880030796))))) (q (q (q (q (w 0x1a41d983af01da 0x3bc0d1809d04ba 0x40058059030e 0x2c05880050012) (w 0x98a001c0090002 0xc0f48e15001a 0x17d400582390b4a 0x2d92001c0010012)) (q (w 0x7c05780ad00fe 0x29c2f880411bf2 0x30dc14e83e901fe 0xc00280011c0e) (w 0x403580d88003 0x17da000c0050006 0xf404080e3050a 0x3822001c001000a))) (q (q (w 0xc05285e71122 0xf4040801101ca 0xc2001c001000a 0x3a4003cdff1c32) (w 0x14000800301ce 0x3822001c00300aa 0x97c2c4800980de 0x62c0408239013a)) (q (w 0x40028003030e 0x2e01380008007 0xe00080270005 0x3a401e800b000d) (w 0x1e002800101ce 0x1554499897f10d1 0xb242c683b11cea 0x5d4105801b0222)))) (q (q (w 0x1f1c03680790b12 0x38240048323017e 0x41118dff045e 0x18ac6bf80050572) (w 0x4b411180e505ea 0xc2fa85f10322 0x4002800701da 0x241d94005807a)) (q (w 0x40038003000a 0x4013800700aa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h67 h69 h73 h95 h96 h97 h103 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457481 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4056,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3324⟩,⟨⟨(R u73 Z489 73),Z4148,(R u73 Z489 73),(R u73 Z489 73)⟩,Z1394,Z2337,Z3620⟩,⟨Z678,(R Z1632 u64 64),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R u18 Z894 18),(R u103 Z1985 103),Z2947,Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4074 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2231,Z3418⟩,⟨⟨(R u73 Z541 73),(R Z4164 u120 120),(R u73 Z541 73),(R u73 Z541 73)⟩,Z1429,Z2365,Z3690⟩,⟨Z724,(R u103 Z1777 103),(R u55 Z2703 55),Z3896⟩,⟨(R (R Z964 u67 67) u81 81),(R u103 Z2041 103),Z2992,Z3978⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4116,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u73 Z1280 73),Z2258,Z3491⟩,⟨Z598,(R (R Z1495 u95 95) u125 125),(R u128 Z2473 128),Z3745⟩,⟨Z783,(R u98 Z1837 98),Z2761,Z3917⟩,⟨Z1023,(R u73 Z2097 73),(R (R Z3093 u59 59) u64 64),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z405,Z4132,Z405,Z405⟩,(R u82 Z1334 82),(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨Z633,Z1532,(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨Z805,(R u34 Z1912 34),(R u55 Z2863 55),Z3938⟩,⟨(R u18 Z1093 18),(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1400,Z2343,Z3637⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨(R u82 Z909 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z247,(R Z4078 u96 96),Z247,Z247⟩,Z1248,Z2236,Z3439⟩,⟨Z548,(R Z1442 u96 96),Z2370,Z3716⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1796 u67 67) u97 97),(R u55 Z2716 55),Z3902⟩,⟨(R u18 Z981 18),Z2052,Z2998,Z3983⟩⟩,⟨⟨⟨Z372,(R Z4120 u120 120),Z372,Z372⟩,(R u18 Z1299 18),Z2267,Z3498⟩,⟨Z611,Z1500,(R u128 Z2480 128),Z3759⟩,⟨Z787,(R u98 Z1841 98),Z2776,Z3923⟩,⟨Z1058,(R u73 Z2106 73),(R u128 Z3109 128),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4136,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z647,Z1536,(R u98 (R u82 Z2586 82) 98),Z3821⟩,⟨Z812,(R u34 Z1924 34),Z2872,Z3944⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),(R u128 Z3218 128),Z4042⟩⟩⟩,⟨⟨⟨⟨Z185,Z4064,Z185,Z185⟩,Z1199,(R (R Z2222 u111 111) u123 123),Z3339⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1406,Z2356,Z3644⟩,⟨Z715,(R u98 Z1736 98),Z2655,Z3873⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2025,Z2968,Z3970⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4091,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u73 Z1264 73),Z2245,Z3458⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),Z2380,Z3724⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1810 34),Z2745,Z3908⟩,⟨(R u82 Z999 82),Z2065,Z3013,Z3997⟩⟩,⟨⟨⟨Z392,Z4124,Z392,Z392⟩,(R u82 Z1316 82),Z2271,Z3524⟩,⟨Z615,Z1504,Z2511,Z3763⟩,⟨Z791,(R u103 Z1880 103),Z2789,Z3929⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2119 34),(R u128 Z3116 128),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4140,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1369,(R Z2327 u125 125),Z3604⟩,⟨Z654,(R Z1549 u96 96),(R u55 Z2601 55),Z3835⟩,⟨Z821,(R u98 Z1938 98),Z2921,Z3950⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),(R u128 (R u127 Z3291 127) 128),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z4070 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1211,Z2227,Z3395⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,Z1413,Z2361,Z3663⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3878⟩,⟨Z948,Z2031,Z2978,Z3974⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,(R u73 Z1271 73),Z2253,Z3465⟩,⟨Z588,Z1478,(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨Z779,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1009 82),(R Z2088 u9 9),Z3071,Z4011⟩⟩,⟨⟨⟨Z401,Z4128,Z401,Z401⟩,(R u82 Z1328 82),Z2283,Z3559⟩,⟨Z621,Z1513,(R (R Z2538 u81 81) u97 97),Z3771⟩,⟨Z795,(R (R Z1903 u69 69) u97 97),(R u63 (R u55 Z2817 55) 63),Z3934⟩,⟨(R u18 Z1082 18),(R u34 Z2131 34),Z3194,(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4144,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R Z1389 u95 95) u123 123),Z2331,Z3616⟩,⟨(R u73 Z663 73),(R (R Z1628 u31 31) u64 64),Z2623,Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z1156,Z2174,Z3317,(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1178 u119 119),Z2198,Z3325⟩,⟨⟨(R u73 Z491 73),Z4149,(R u73 Z491 73),(R u73 Z491 73)⟩,Z1395,Z2338,Z3632⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1988 103),Z2948,Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4075 u96 96) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2232,Z3427⟩,⟨⟨(R u73 Z542 73),Z4165,(R u73 Z542 73),(R u73 Z542 73)⟩,Z1430,Z2367,Z3691⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1778 103),(R u55 Z2704 55),Z3897⟩,⟨(R (R Z966 u67 67) u81 81),(R u103 Z2042 103),Z2994,Z3979⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4117,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1288,Z2259,Z3493⟩,⟨Z599,(R (R Z1496 u95 95) u125 125),(R u128 Z2475 128),Z3746⟩,⟨Z784,(R u98 Z1838 98),Z2762,Z3918⟩,⟨(R Z1046 u23 23),(R u73 Z2100 73),(R (R Z3094 u59 59) u64 64),(R (R Z4019 u23 23) u96 96)⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4133,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,Z1337,(R (R Z2302 u47 47) u61 61),Z3578⟩,⟨Z634,Z1533,(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨Z807,(R u34 Z1917 34),(R u55 Z2865 55),Z3939⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),(R u128 Z3214 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4061 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R Z2218 u111 111),Z3333⟩,⟨⟨Z517,Z4153,Z517,Z517⟩,Z1401,Z2345,Z3639⟩,⟨Z703,(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨(R u82 Z910 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨Z262,Z4081,Z262,Z262⟩,(R Z1256 u9 9),Z2240,Z3451⟩,⟨(R u73 Z550 73),(R Z1446 u96 96),Z2371,Z3718⟩,⟨(R Z772 u111 111),Z1799,Z2732,(R Z3903 u96 96)⟩,⟨(R u18 Z985 18),Z2055,Z3001,Z3985⟩⟩,⟨⟨⟨Z377,Z4121,Z377,Z377⟩,(R u18 Z1302 18),Z2268,Z3505⟩,⟨Z612,Z1501,(R u128 Z2481 128),Z3760⟩,⟨Z788,Z1850,Z2778,Z3924⟩,⟨Z1064,(R u73 Z2109 73),(R u128 Z3110 128),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R Z4137 u120 120),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3593⟩,⟨Z648,Z1545,(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z814,(R u98 Z1932 98),Z2875,Z3945⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),(R u128 Z3219 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4065 u96 96),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1200,Z2223,Z3341⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,Z1407,Z2357,Z3647⟩,⟨Z717,(R u98 Z1737 98),Z2656,Z3874⟩,⟨Z917,Z2026,Z2969,Z3971⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4093,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1265,Z2247,Z3460⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2381,Z3726⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3909⟩,⟨(R u82 Z1000 82),Z2070,Z3015,Z4005⟩⟩,⟨⟨⟨Z395,Z4125,Z395,Z395⟩,(R u82 Z1319 82),Z2274,Z3525⟩,⟨Z616,Z1507,Z2513,Z3764⟩,⟨Z792,(R u103 Z1881 103),(R Z2805 u120 120),Z3930⟩,⟨Z1076,(R u34 Z2122 34),Z3117,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4141,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,Z1370,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨(R u73 Z656 73),(R Z1550 u96 96),(R u55 Z2606 55),Z3837⟩,⟨(R Z827 u96 96),(R u98 Z1942 98),Z2922,Z3951⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),(R u128 (R u127 Z3293 127) 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z4071 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1214,Z2228,Z3399⟩,⟨⟨(R Z533 u9 9),Z4161,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1423,Z2362,Z3665⟩,⟨Z721,Z1746,Z2682,Z3879⟩,⟨Z950,(R Z2032 u39 39),Z2989,Z3975⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4101,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u73 Z1273 73),Z2254,Z3467⟩,⟨Z590,Z1479,(R (R Z2458 u47 47) u64 64),Z3737⟩,⟨Z780,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),(R Z3914 u120 120)⟩,⟨(R u82 Z1010 82),Z2093,Z3085,Z4013⟩⟩,⟨⟨⟨Z402,(R Z4129 u120 120),Z402,Z402⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨Z622,Z1515,(R (R Z2539 u81 81) u97 97),Z3773⟩,⟨Z796,Z1905,(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3935⟩,⟨(R u18 Z1083 18),(R u34 Z2132 34),(R (R Z3198 u61 61) u64 64),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z4145 u120 120),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R Z1390 u95 95) u123 123),Z2332,Z3617⟩,⟨(R Z668 u69 69),(R (R Z1629 u31 31) u64 64),Z2624,Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z1158,(R (R Z2191 u47 47) u59 59),Z3318,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4058,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1179 u95 95) u119 119),Z2205,Z3326⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,Z1398,Z2339,Z3633⟩,⟨Z690,(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3860⟩,⟨(R u82 Z906 82),(R u103 Z1997 103),(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4076 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2233,Z3430⟩,⟨⟨Z544,Z4166,Z544,Z544⟩,Z1436,Z2368,Z3697⟩,⟨(R (R Z748 u31 31) u47 47),Z1780,Z2710,(R Z3900 u23 23)⟩,⟨(R (R Z967 u67 67) u81 81),(R u103 Z2044 103),Z2995,Z3980⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4118,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u18 Z1290 18),Z2262,Z3495⟩,⟨Z600,(R (R Z1497 u95 95) u125 125),(R u128 Z2477 128),Z3756⟩,⟨Z785,(R u98 Z1839 98),Z2767,Z3919⟩,⟨Z1051,Z2102,(R (R Z3096 u59 59) u64 64),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4134,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1341,Z2307,Z3579⟩,⟨Z638,Z1534,(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨Z808,(R u34 Z1918 34),(R u55 Z2866 55),Z3940⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),(R u128 Z3215 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4062,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1196,(R (R Z2219 u111 111) u123 123),Z3335⟩,⟨⟨Z518,(R Z4154 u120 120),Z518,Z518⟩,Z1403,Z2351,Z3641⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2647,Z3866⟩,⟨(R u82 Z912 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z2965,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,(R Z1259 u9 9),Z2241,Z3452⟩,⟨(R u73 Z551 73),Z1447,Z2374,Z3719⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1800 34),Z2733,Z3904⟩,⟨(R u82 Z997 82),(R Z2063 u120 120),Z3010,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z383,Z4122,Z383,Z383⟩,(R u18 Z1303 18),Z2269,Z3506⟩,⟨Z613,Z1502,(R Z2483 u111 111),Z3761⟩,⟨Z789,Z1852,Z2787,(R Z3925 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2111 u97 97),(R u128 Z3114 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4138,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R u73 Z650 73),Z1546,Z2594,Z3829⟩,⟨Z816,(R u98 Z1936 98),(R Z2885 u64 64),(R Z3946 u96 96)⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),Z3222,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4068 u96 96),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1202,Z2224,Z3352⟩,⟨⟨Z530,(R Z4158 u120 120),Z530,Z530⟩,Z1411,Z2358,Z3651⟩,⟨Z718,(R u98 Z1739 98),Z2664,Z3875⟩,⟨Z926,Z2028,Z2971,Z3972⟩⟩,⟨⟨⟨Z300,(R Z4095 u120 120),Z300,Z300⟩,(R u73 Z1267 73),Z2250,Z3462⟩,⟨Z572,(R (R Z1471 u31 31) u61 61),Z2435,Z3732⟩,⟨Z777,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3911⟩,⟨(R u82 Z1007 82),Z2076,Z3016,Z4007⟩⟩,⟨⟨⟨Z398,Z4126,Z398,Z398⟩,(R u82 Z1323 82),Z2275,Z3546⟩,⟨Z617,Z1509,Z2525,Z3765⟩,⟨Z793,Z1886,(R u63 (R u55 Z2808 55) 63),Z3931⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),(R Z3121 u123 123),(R (R Z4030 u23 23) u120 120)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4142,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1375,Z2329,Z3614⟩,⟨(R u73 Z657 73),(R Z1552 u96 96),(R u55 Z2613 55),Z3840⟩,⟨(R Z829 u96 96),(R u98 Z1943 98),Z2932,Z3952⟩,⟨(R u82 Z1120 82),Z2166,(R u128 (R u127 Z3296 127) 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R Z4072 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1230 u96 96) u120 120),Z2229,Z3412⟩,⟨⟨(R Z534 u9 9),(R Z4162 u120 120),(R Z534 u9 9),(R Z534 u9 9)⟩,Z1424,Z2363,Z3666⟩,⟨Z722,Z1754,(R Z2699 u120 120),Z3881⟩,⟨Z952,(R Z2034 u39 39),Z2990,Z3976⟩⟩,⟨⟨⟨Z334,Z4114,Z334,Z334⟩,Z1274,Z2256,Z3488⟩,⟨Z591,Z1481,(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z781,(R u98 Z1829 98),Z2753,Z3915⟩,⟨(R u82 Z1011 82),(R u73 Z2094 73),Z3087,Z4015⟩⟩,⟨⟨⟨Z403,Z4130,Z403,Z403⟩,(R u82 Z1331 82),(R Z2298 u47 47),Z3572⟩,⟨Z628,Z1516,(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨Z797,(R u34 Z1906 34),(R u55 Z2860 55),(R Z3936 u120 120)⟩,⟨(R u18 Z1088 18),(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨(R u73 Z486 73),(R Z4146 u120 120),(R u73 Z486 73),(R u73 Z486 73)⟩,(R (R Z1392 u95 95) u123 123),Z2333,Z3618⟩,⟨Z671,(R (R Z1630 u31 31) u64 64),Z2630,Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),(R Z3957 u120 120)⟩,⟨Z1161,(R (R Z2193 u47 47) u59 59),Z3319,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3327⟩,⟨⟨Z498,Z4151,Z498,Z498⟩,Z1399,Z2341,Z3635⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3861⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4077 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,Z2235,Z3437⟩,⟨⟨Z545,Z4167,Z545,Z545⟩,Z1440,Z2369,Z3706⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1789 103),(R u55 Z2712 55),Z3901⟩,⟨Z970,(R u103 Z2046 103),Z2997,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z353,Z4119,Z353,Z353⟩,(R u18 Z1297 18),Z2265,Z3496⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R u128 Z2478 128),Z3758⟩,⟨Z786,(R u98 Z1840 98),Z2768,(R Z3922 u23 23)⟩,⟨Z1053,(R u73 Z2103 73),(R u128 Z3108 128),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4135,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1344,Z2311,Z3589⟩,⟨(R u73 Z645 73),Z1535,(R u98 (R u82 Z2583 82) 98),Z3820⟩,⟨Z810,(R u34 Z1922 34),(R u55 Z2869 55),(R Z3943 u23 23)⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),(R u128 Z3216 128),Z4041⟩⟩⟩,⟨⟨⟨⟨Z184,Z4063,Z184,Z184⟩,Z1197,(R (R Z2221 u111 111) u123 123),Z3337⟩,⟨⟨Z519,Z4155,Z519,Z519⟩,Z1404,Z2355,Z3642⟩,⟨Z713,(R u98 Z1735 98),Z2652,Z3868⟩,⟨(R u82 Z914 82),Z2011,Z2966,Z3967⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,Z1262,Z2242,Z3456⟩,⟨(R u73 Z554 73),Z1453,Z2375,Z3722⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1802 34),Z2736,Z3907⟩,⟨(R u82 Z998 82),Z2064,Z3012,Z3995⟩⟩,⟨⟨⟨Z386,Z4123,Z386,Z386⟩,(R u18 Z1306 18),Z2270,Z3521⟩,⟨Z614,Z1503,Z2488,Z3762⟩,⟨Z790,(R Z1875 u39 39),Z2788,Z3926⟩,⟨(R (R Z1072 u69 69) u81 81),Z2117,(R u128 Z3115 128),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4139,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u73 Z651 73),(R Z1548 u96 96),(R u55 Z2600 55),Z3833⟩,⟨Z818,(R u98 Z1937 98),Z2912,Z3947⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),(R Z3228 u125 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z4069 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1205 u23 23),Z2226,Z3385⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,Z1412,Z2359,Z3661⟩,⟨Z719,(R u98 Z1740 98),Z2665,Z3876⟩,⟨(R Z940 u23 23),Z2029,Z2977,Z3973⟩⟩,⟨⟨⟨Z302,Z4097,Z302,Z302⟩,Z1268,Z2252,Z3463⟩,⟨Z581,(R (R Z1473 u31 31) u61 61),Z2446,Z3733⟩,⟨Z778,(R u98 Z1826 98),(R Z2749 u119 119),Z3912⟩,⟨(R u82 Z1008 82),(R Z2086 u9 9),Z3017,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z399,Z4127,Z399,Z399⟩,(R u82 Z1325 82),Z2276,Z3553⟩,⟨Z618,Z1510,(R (R Z2537 u81 81) u97 97),Z3769⟩,⟨Z794,(R u103 Z1892 103),(R u63 (R u55 Z2811 55) 63),Z3933⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3177,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4143,(R u73 Z455 73),(R u73 Z455 73)⟩,(R Z1388 u95 95),Z2330,Z3615⟩,⟨Z660,Z1617,(R Z2618 u59 59),Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨(R u82 Z1121 82),Z2170,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z4073 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1234 u96 96) u120 120),Z2230,Z3417⟩,⟨⟨(R u73 Z539 73),(R Z4163 u120 120),(R u73 Z539 73),(R u73 Z539 73)⟩,Z1428,Z2364,Z3670⟩,⟨Z723,(R Z1769 u39 39),Z2700,Z3895⟩,⟨Z961,(R u103 Z2039 103),Z2991,(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4115,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u73 Z1277 73),Z2257,Z3489⟩,⟨Z594,Z1490,(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z782,(R u98 Z1836 98),Z2755,Z3916⟩,⟨(R u82 Z1012 82),Z2096,(R (R Z3092 u59 59) u64 64),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z404,Z4131,Z404,Z404⟩,(R u82 Z1332 82),(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨Z632,Z1525,(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨Z804,(R u34 Z1910 34),(R u55 Z2862 55),Z3937⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),(R (R Z3200 u61 61) u64 64),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u73 Z488 73),Z4147,(R u73 Z488 73),(R u73 Z488 73)⟩,(R (R Z1393 u95 95) u123 123),Z2335,Z3619⟩,⟨Z675,(R (R Z1631 u31 31) u64 64),Z2636,Z3854⟩,⟨(R u18 Z890 18),Z1955,Z2946,Z3958⟩,⟨Z1167,(R (R Z2195 u47 47) u59 59),Z3321,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
