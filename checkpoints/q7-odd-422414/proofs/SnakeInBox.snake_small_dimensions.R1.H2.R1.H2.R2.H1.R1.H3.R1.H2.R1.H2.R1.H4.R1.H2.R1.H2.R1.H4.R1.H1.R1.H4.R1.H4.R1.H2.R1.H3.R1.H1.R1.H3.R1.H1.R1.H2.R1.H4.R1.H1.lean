import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446953) (lf 53332555817037) (lf 119857371365406)) (node (lf 113811198697611) (lf 68723839311931) (lf 68726792478765) (lf 113811198697611)) (node (lf 1269787) (lf 981897982156300426) (lf 8658067569) (lf 1269787)) (node (lf 11879653543) (lf 132506252353681) (lf 3408207) (lf 11879653543))) (node (node (lf 13355835527) (lf 8855301943827363070096) (lf 15101305037) (lf 105565599039546)) (node (lf 936828446616682632) (lf 96718788228421268288176160) (lf 1974385) (lf 936828446616682632)) (node (lf 102815008776339) (lf 14027432077) (lf 3350935) (lf 102815008776339)) (node (lf 10994736881380184383498) (lf 14564368595) (lf 3391851) (lf 10994736881380184383498))) (node (node (lf 10403045515) (lf 16443154611) (lf 123709823844560) (lf 128657893703776)) (node (lf 14161436819) (lf 13893181639) (lf 203417436438578) (lf 14161436819)) (node (lf 86441664369572614550765582) (lf 114363102478478) (lf 3326245) (lf 86441664369572614550765582)) (node (lf 11879686315) (lf 6510288981) (lf 3375481) (lf 11879686315))) (node (node (lf 43433863553039) (lf 101716906541208) (lf 860201) (lf 43433863553039)) (node (lf 10671546515) (lf 50033081294923) (lf 1693423836420833336) (lf 10671546515)) (node (lf 1417385) (lf 101553901283135817486237712) (lf 3277117) (lf 1417385)) (node (lf 97318524477583) (lf 51133398278219) (lf 83572547584016) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 106114751783081) (lf 68725987057741) (lf 138549069316126)) (node (lf 113811198828687) (lf 68723839311917) (lf 13429788191944845393964) (lf 113811198828687)) (node (lf 50029859659787) (lf 5436448843) (lf 1056865) (lf 50029859659787)) (node (lf 11879653513) (lf 1728595) (lf 3342675) (lf 11879653513))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 9298167940976811344076) (lf 131953878499386)) (node (lf 1812127763) (lf 1581240) (lf 13577380161132188991536) (lf 1812127763)) (node (lf 120409073868947) (lf 44535523139599) (lf 3383707) (lf 120409073868947)) (node (lf 102816082649227) (lf 16443449557) (lf 3309933) (lf 102816082649227))) (node (node (lf 13624369291) (lf 1515577) (lf 15101264080) (lf 138554169589866)) (node (lf 12147957909) (lf 7047028807) (lf 958549) (lf 12147957909)) (node (lf 10671538318) (lf 53331750412365) (lf 3326251) (lf 10671538318)) (node (lf 1062946280693907596) (lf 53332287234073) (lf 3219847) (lf 1062946280693907596))) (node (node (lf 43432789794823) (lf 33539064422427) (lf 1630362445917470762) (lf 43432789794823)) (node (lf 101715094462613) (lf 58829174300683) (lf 14020102025498824900668) (lf 101715094462613)) (node (lf 1368103) (lf 123709085573321) (lf 3522881) (lf 1368103)) (node (lf 96768768655502) (lf 12765570287955624935450) (lf 105562780467216) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 139103053766869) (lf 1523770)) (node (lf 79724190736521) (lf 4362592303) (lf 132507057873069) (lf 79724190736521)) (node (lf 10671579283) (lf 7315529805) (lf 8657838145) (lf 10671579283)) (node (lf 1400875) (lf 1522266157712302098) (lf 3318163) (lf 1400875))) (node (node (lf 900812294115631238) (lf 12081062034) (lf 6376087631) (lf 131954281152576)) (node (lf 5570453523) (lf 1679561) (lf 132506990739664) (lf 5570453523)) (node (lf 10335977612) (lf 12322848423588720623630) (lf 3473695) (lf 10335977612)) (node (lf 837765199746654346) (lf 14564352199) (lf 3408241) (lf 837765199746654346))) (node (node (lf 11611021453) (lf 4362543145) (lf 6644359207) (lf 11611021453)) (node (lf 17044108140563) (lf 14564270279) (lf 16913440948) (lf 17044108140563)) (node (lf 35736342749201) (lf 62128917192783) (lf 3162419) (lf 35736342749201)) (node (lf 26941189316623) (lf 14564368537) (lf 3473789) (lf 26941189316623))) (node (node (lf 113809185431691) (lf 11584834534455803985946) (lf 15839617226) (lf 113809185431691)) (node (lf 101715094446217) (lf 12175328519691929477130) (lf 16980541660) (lf 101715094446217)) (node (lf 11678318759) (lf 123709085573265) (lf 3260741) (lf 11678318759)) (node (lf 35737416622121) (lf 120410684874907) (lf 86871619387416) (lf 35737416622121)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 16980353243) (lf 1835104)) (node (lf 114910844559503) (lf 4228243487) (lf 139104396091565) (lf 114910844559503)) (node (lf 12550627475) (lf 15906480331) (lf 3227907) (lf 12550627475)) (node (lf 58827831894059) (lf 1744981) (lf 3514795) (lf 58827831894059))) (node (node (lf 5033287691) (lf 7852236853) (lf 106390194929471084095537184) (lf 128656685744206)) (node (lf 10403111059) (lf 1630279) (lf 7852417075) (lf 10403111059)) (node (lf 14765162636) (lf 114912858300559) (lf 3195173) (lf 14765162636)) (node (lf 7315234859) (lf 1728711) (lf 3506545) (lf 7315234859))) (node (node (lf 1171471) (lf 106115288703129) (lf 1908841) (lf 1171471)) (node (lf 10268893331) (lf 14027399305) (lf 7852466233) (lf 10268893331)) (node (lf 53328528744465) (lf 53331750395921) (lf 3391797) (lf 53328528744465)) (node (lf 11142112670088899641358) (lf 123709622493337) (lf 3441023) (lf 11142112670088899641358))) (node (node (lf 113810124972175) (lf 12550815898) (lf 68727060930667) (lf 113810124972175)) (node (lf 972861642219094152) (lf 129207314800843) (lf 1056831) (lf 972861642219094152)) (node (lf 3825541159) (lf 132505178579089) (lf 3162443) (lf 3825541159)) (node (lf 35737416605713) (lf 120960977551514) (lf 1294366) (lf 35737416605713))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 68725987057755) (lf 123155906297886)) (node (lf 96217938911367) (lf 68723570860085) (lf 68727060930637) (lf 96217938911367)) (node (lf 32437673615379) (lf 1053955576194228362) (lf 8658067553) (lf 32437673615379)) (node (lf 12416524455) (lf 8265082710607389065360) (lf 3490127) (lf 12416524455))) (node (node (lf 11208417415) (lf 1466419) (lf 16980386013) (lf 113262180548666)) (node (lf 936845489248256136) (lf 96718788228421268019740704) (lf 62129722695729) (lf 936845489248256136)) (node (lf 120407194820755) (lf 15906611405) (lf 3482023) (lf 120407194820755)) (node (lf 102816082665643) (lf 14832804051) (lf 3457387) (lf 102816082665643))) (node (node (lf 11476787339) (lf 12416622741) (lf 123709823844560) (lf 131956428636256)) (node (lf 46732801122323) (lf 113812943986823) (lf 203416228479026) (lf 46732801122323)) (node (lf 87421510402190) (lf 114363102445710) (lf 3162407) (lf 87421510402190)) (node (lf 15906218155) (lf 53332287332377) (lf 3424633) (lf 15906218155))) (node (node (lf 25840603750411) (lf 1531963) (lf 15638003880) (lf 25840603750411)) (node (lf 10671546503) (lf 58829979623499) (lf 1693423835615526968) (lf 10671546503)) (node (lf 1482921) (lf 123709085573325) (lf 3309885) (lf 1482921)) (node (lf 792729753094504590) (lf 51133398212635) (lf 86871082516496) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 123709890978005) (lf 1425454)) (node (lf 7600842271574581174410) (lf 11658900734477227950124) (lf 13429788193594314162220) (lf 7600842271574581174410)) (node (lf 50031738740763) (lf 6241755211) (lf 1056833) (lf 50031738740763)) (node (lf 15637815465) (lf 6107603027) (lf 3359067) (lf 15637815465))) (node (node (lf 84122371432583) (lf 3959840787) (lf 6510338139) (lf 138550948364346)) (node (lf 3422740499) (lf 1581232) (lf 13577380161132188794928) (lf 3422740499)) (node (lf 10403094669) (lf 44535523106831) (lf 3211535) (lf 10403094669)) (node (lf 129205167055019) (lf 14564368533) (lf 3342701) (lf 129205167055019))) (node (node (lf 13624500363) (lf 35737953542169) (lf 876643) (lf 138554572243056)) (node (lf 14295441557) (lf 5973352521) (lf 958517) (lf 14295441557)) (node (lf 87421510402190) (lf 62127843434573) (lf 3408175) (lf 87421510402190)) (node (lf 1433647) (lf 6510288921) (lf 3375485) (lf 1433647))) (node (node (lf 43433863667727) (lf 32439015923739) (lf 1630362445917274154) (lf 43433863667727)) (node (lf 119307280507029) (lf 58829979607051) (lf 14020102025498824769596) (lf 119307280507029)) (node (lf 3154452519) (lf 132505178595529) (lf 3178821) (lf 3154452519)) (node (lf 96218677297294) (lf 12765570287405265141786) (lf 113259361976336) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 106114751766673) (lf 14832853205) (lf 1572928)) (node (lf 114908697059469) (lf 4362592287) (lf 139104127639757) (lf 114908697059469)) (node (lf 10671579275) (lf 7315628109) (lf 3162371) (lf 10671579275)) (node (lf 58827026571307) (lf 14698586323) (lf 3375457) (lf 58827026571307))) (node (node (lf 900812294652559497) (lf 1482805) (lf 6376087583) (lf 138551351017536)) (node (lf 10403094675) (lf 1745097) (lf 132506990739632) (lf 10403094675)) (node (lf 120956615032972) (lf 12322848423588720590862) (lf 3490079) (lf 120956615032972)) (node (lf 1053937981860438154) (lf 1777875) (lf 3441009) (lf 1053937981860438154))) (node (node (lf 13758505101) (lf 4362543129) (lf 196819561496646) (lf 13758505101)) (node (lf 17044108140551) (lf 15638012103) (lf 16443408564) (lf 17044108140551)) (node (lf 53328528793617) (lf 53331750412305) (lf 3277107) (lf 53328528793617)) (node (lf 25841409253391) (lf 15101272265) (lf 3359103) (lf 25841409253391))) (node (node (lf 87420906365063) (lf 11584834533905444192282) (lf 15839617194) (lf 87420906365063)) (node (lf 119307280490633) (lf 120410416455883) (lf 16980476124) (lf 119307280490633)) (node (lf 11275657350) (lf 132505178595473) (lf 3293509) (lf 11275657350)) (node (lf 35737416622097) (lf 120960977617098) (lf 1245208) (lf 35737416622097)))) (node (node (node (lf 10134560903) (lf 132504104607889) (lf 139103322218709) (lf 1917034)) (node (lf 97316510998665) (lf 1581121) (lf 1080994218401956012) (lf 97316510998665)) (node (lf 14698111123) (lf 13758980237) (lf 3260675) (lf 14698111123)) (node (lf 58827026554891) (lf 6241820755) (lf 3424615) (lf 58827026554891))) (node (node (lf 2885902347) (lf 93091568025198314593337364) (lf 106390194929471084095471648) (lf 131955220676686)) (node (lf 12013723795) (lf 5302198343) (lf 6644457523) (lf 12013723795)) (node (lf 1302559) (lf 113813078204559) (lf 3227941) (lf 1302559)) (node (lf 4094042157) (lf 1630359) (lf 3391859) (lf 4094042157))) (node (node (lf 17043571204107) (lf 106115288604825) (lf 925801) (lf 17043571204107)) (node (lf 87421443301511) (lf 15638143177) (lf 7047159865) (lf 87421443301511)) (node (lf 53330676293657) (lf 62128917192777) (lf 3211577) (lf 53330676293657)) (node (lf 11142112669538808283150) (lf 123709622395033) (lf 3473791) (lf 11142112669538808283150))) (node (node (lf 113811198713999) (lf 12550750362) (lf 62129722712141) (lf 113811198713999)) (node (lf 972878684850667668) (lf 120410416439435) (lf 778303) (lf 972878684850667668)) (node (lf 3825606697) (lf 132506252353737) (lf 3195211) (lf 3825606697)) (node (lf 62126769446957) (lf 120410617757850) (lf 102265185058846) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 106114751783085) (lf 68725718605901) (lf 128653464518686)) (node (lf 113810124955783) (lf 68723570860077) (lf 68727060930605) (lf 113810124955783)) (node (lf 50029859659795) (lf 1053962173263995018) (lf 8658067521) (lf 50029859659795)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 3260753) (lf 15637749927))) (node (node (lf 13355901063) (lf 32439150206995) (lf 16980353237) (lf 123157785346106)) (node (lf 936845489248239752) (lf 12953518256) (lf 62129722499121) (lf 936845489248239752)) (node (lf 102815008776331) (lf 14832738445) (lf 3514795) (lf 102815008776331)) (node (lf 129204361732267) (lf 16443416787) (lf 3178861) (lf 129204361732267))) (node (node (lf 13624270987) (lf 16443187381) (lf 15101296856) (lf 138553498501216)) (node (lf 10268876947) (lf 13893165191) (lf 2007157) (lf 10268876947)) (node (lf 10671571094) (lf 113813011087502) (lf 3211559) (lf 10671571094)) (node (lf 11879686285) (lf 5973385241) (lf 3449251) (lf 11879686285))) (node (node (lf 43432789794827) (lf 33539064487979) (lf 1925227) (lf 43432789794827)) (node (lf 1253401) (lf 58829979639883) (lf 2072701) (lf 1253401)) (node (lf 1482925) (lf 132505178595533) (lf 3350935) (lf 1482925)) (node (lf 96768768688294) (lf 50033349713947) (lf 1179664) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 106114751783057) (lf 123709890977997) (lf 113261375242286)) (node (lf 7600842271574581174406) (lf 11658900736126696718380) (lf 139104396091627) (lf 7600842271574581174406)) (node (lf 50031738707987) (lf 7315497035) (lf 8657969249) (lf 50031738707987)) (node (lf 12416524425) (lf 5704933395) (lf 3391835) (lf 12416524425))) (node (node (lf 92919001391241) (lf 1378133375302656018) (lf 6510338127) (lf 123158187999296)) (node (lf 5570224147) (lf 12953518256) (lf 13577380161131920359472) (lf 5570224147)) (node (lf 14832328853) (lf 43435743043599) (lf 3244303) (lf 14832328853)) (node (lf 129204361715851) (lf 16443482325) (lf 3285391) (lf 129204361715851))) (node (node (lf 7453250302387237781643) (lf 4362543157) (lf 7047241767) (lf 7453250302387237781643)) (node (lf 954862087250813074) (lf 7047094345) (lf 7852433461) (lf 954862087250813074)) (node (lf 18144022437905) (lf 53331750412361) (lf 3457327) (lf 18144022437905)) (node (lf 26941189349415) (lf 5973286937) (lf 3391869) (lf 26941189349415))) (node (node (lf 81605370723237347941498886) (lf 11584834534455804051498) (lf 1630361895557480490) (lf 81605370723237347941498886)) (node (lf 101715094462601) (lf 12175256455500821782538) (lf 14020102025498287898684) (lf 101715094462601)) (node (lf 3154436103) (lf 114912858284177) (lf 3195205) (lf 3154436103)) (node (lf 1450033) (lf 121510733439131) (lf 123154966773776) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 132504104607917) (lf 139103053766861) (lf 1687630)) (node (lf 97316511015049) (lf 4228341807) (lf 139104127639725) (lf 97316511015049)) (node (lf 12550660251) (lf 14027432139) (lf 3187075) (lf 12550660251)) (node (lf 58827831877675) (lf 14698569875) (lf 3440993) (lf 58827831877675))) (node (node (lf 1138699) (lf 4094074931) (lf 6375989279) (lf 119860592590926)) (node (lf 12013707411) (lf 1745101) (lf 132506990543024) (lf 12013707411)) (node (lf 14765211796) (lf 12322848423038629232654) (lf 3522847) (lf 14765211796)) (node (lf 1053944578930204810) (lf 1777863) (lf 3457393) (lf 1053944578930204810))) (node (node (lf 13758734477) (lf 3825541145) (lf 196819561496614) (lf 13758734477)) (node (lf 1252013892092182534) (lf 14564335817) (lf 7852597337) (lf 1252013892092182534)) (node (lf 53330676293663) (lf 62127843434513) (lf 3309875) (lf 53330676293663)) (node (lf 11142112670088899674150) (lf 15101272217) (lf 3383707) (lf 11142112670088899674150))) (node (node (lf 113809185431687) (lf 102816351084699) (lf 15772237994) (lf 113809185431687)) (node (lf 119309428007061) (lf 129206509478091) (lf 139104597410012) (lf 119309428007061)) (node (lf 1384489) (lf 132506252353741) (lf 3342661) (lf 1384489)) (node (lf 62126769446959) (lf 990912328639266970) (lf 123155503644696) (lf 62126769446959)))) (node (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 15101305045) (lf 1966192)) (node (lf 114910844559501) (lf 35738222010417) (lf 1135037413930401964) (lf 114910844559501)) (node (lf 14698111115) (lf 14832771277) (lf 3293443) (lf 14698111115)) (node (lf 58827831861259) (lf 7852433491) (lf 3457383) (lf 58827831861259))) (node (node (lf 5033385995) (lf 12416622771) (lf 106390194929471083827036192) (lf 123159932829786)) (node (lf 12013756563) (lf 5302181895) (lf 203417436569682) (lf 12013756563)) (node (lf 86441664369572614550798358) (lf 114363102478534) (lf 3260709) (lf 86441664369572614550798358)) (node (lf 7315267629) (lf 118761350283414) (lf 3424627) (lf 7315267629))) (node (node (lf 25840603766799) (lf 105565532881064) (lf 7584161833) (lf 25840603766799)) (node (lf 10671562903) (lf 14564270217) (lf 1693423836420964440) (lf 10671562903)) (node (lf 53330676293649) (lf 53331750363153) (lf 3391803) (lf 53330676293649)) (node (lf 97318524510375) (lf 1008925627771322520) (lf 3506559) (lf 97318524510375))) (node (node (lf 96217938911371) (lf 35738222026805) (lf 62129722712109) (lf 96217938911371)) (node (lf 972878684850667656) (lf 129206509461643) (lf 210015311609918) (lf 972878684850667656)) (node (lf 7046832169) (lf 123709085524113) (lf 3244363) (lf 7046832169)) (node (lf 62125695672337) (lf 1810525) (lf 105563719991326) (lf 62125695672337))))) (node (node (node (node (lf 1204363) (lf 132503030849709) (lf 68725987057749) (lf 131951999451166)) (node (lf 113811198697607) (lf 68723839311925) (lf 13429734148749316948012) (lf 113811198697607)) (node (lf 32437673615371) (lf 1679437) (lf 1056881) (lf 32437673615371)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 3277139) (lf 12416589993))) (node (node (lf 13356032135) (lf 3959857203) (lf 16980353229) (lf 128655343566906)) (node (lf 1204243) (lf 12953518256) (lf 13577380161132188991568) (lf 1204243)) (node (lf 120407194820747) (lf 1695823) (lf 3547567) (lf 120407194820747)) (node (lf 129205167038635) (lf 14832836821) (lf 3244397) (lf 129205167038635))) (node (node (lf 11476885643) (lf 16443154581) (lf 15101296848) (lf 131957099724906)) (node (lf 12147925139) (lf 5973286983) (lf 1024117) (lf 12147925139)) (node (lf 10671571086) (lf 1712209) (lf 3162411) (lf 10671571086)) (node (lf 15906250925) (lf 6510288969) (lf 3187075) (lf 15906250925))) (node (node (lf 25840603750407) (lf 33539064487963) (lf 1630362445917470794) (lf 25840603750407)) (node (lf 84122774184073) (lf 50033081278475) (lf 14020102025498824900700) (lf 84122774184073)) (node (lf 12081004712) (lf 114912858316945) (lf 3375425) (lf 12081004712)) (node (lf 96768768688270) (lf 12765570287955625000986) (lf 102264245534736) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 15101305051) (lf 119858445107246)) (node (lf 1187857) (lf 4362592315) (lf 132507057873101) (lf 1187857)) (node (lf 50031738707979) (lf 6241787981) (lf 8657969217) (lf 50031738707979)) (node (lf 15637881001) (lf 6107586579) (lf 3490139) (lf 15637881001))) (node (node (lf 110511187435657) (lf 102816485367955) (lf 6510338079) (lf 128655746220096)) (node (lf 5570256915) (lf 178126521466952) (lf 132507057660081) (lf 5570256915)) (node (lf 14832279693) (lf 12322848423588720623686) (lf 3211543) (lf 14832279693)) (node (lf 129205167022219) (lf 14832803989) (lf 3375473) (lf 129205167022219))) (node (node (lf 9731940491) (lf 3825639449) (lf 7047012391) (lf 9731940491)) (node (lf 1237015) (lf 14027399367) (lf 139104664330421) (lf 1237015)) (node (lf 53328528793625) (lf 62127843434569) (lf 3522863) (lf 53328528793625)) (node (lf 26941189349391) (lf 15101272277) (lf 3416479) (lf 26941189349391))) (node (node (lf 87420906365067) (lf 11584834534455804051482) (lf 130307900137643) (lf 87420906365067)) (node (lf 119309428007063) (lf 12175328513094859710474) (lf 16980541676) (lf 119309428007063)) (node (lf 1324083581899038726) (lf 132506252353743) (lf 3227973) (lf 1324083581899038726)) (node (lf 35737416622125) (lf 121510733373595) (lf 131951059927056) (lf 35737416622125)))) (node (node (node (lf 4765048839) (lf 106114751733905) (lf 14832853197) (lf 1785946)) (node (lf 114908697059465) (lf 4228341791) (lf 139104396091597) (lf 114908697059465)) (node (lf 14698143899) (lf 14832738507) (lf 3195139) (lf 14698143899)) (node (lf 32438747488267) (lf 119860996235410) (lf 3490145) (lf 32438747488267))) (node (node (lf 2885804043) (lf 4094107701) (lf 106390194929471084095537232) (lf 123159127523406)) (node (lf 14161191059) (lf 14228750536) (lf 132506722107568) (lf 14161191059)) (node (lf 14765211788) (lf 114912858300615) (lf 3178789) (lf 14765211788)) (node (lf 4094009387) (lf 1777815) (lf 3482023) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 11511056563710483300376) (lf 196819158614054) (lf 918828891648401546)) (node (lf 87421443301523) (lf 15638077641) (lf 7852597305) (lf 87421443301523)) (node (lf 35736342700049) (lf 62128917192781) (lf 3326259) (lf 35736342700049)) (node (lf 11142112670088899674126) (lf 14564270233) (lf 3408255) (lf 11142112670088899674126))) (node (node (lf 96217938927759) (lf 12550815914) (lf 1941613) (lf 96217938927759)) (node (lf 828746454143238280) (lf 129207314784459) (lf 139104597410012) (lf 828746454143238280)) (node (lf 3288670247) (lf 123709085556881) (lf 3211591) (lf 3288670247)) (node (lf 62125695688721) (lf 120960977617050) (lf 95668115193886) (lf 62125695688721)))) (node (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 139103322218701) (lf 2064508)) (node (lf 792713258540826760) (lf 96718788228421268288241696) (lf 1135039063399170220) (lf 792713258540826760)) (node (lf 14698373275) (lf 15906513101) (lf 3326211) (lf 14698373275)) (node (lf 10994520702001000833034) (lf 6241853525) (lf 3359083) (lf 10994520702001000833034))) (node (node (lf 10403029131) (lf 12148170901) (lf 123709890961617) (lf 131956025983066)) (node (lf 14161240211) (lf 1468216364308684806) (lf 203417436569650) (lf 14161240211)) (node (lf 86441664369572614550798350) (lf 936862535504150670) (lf 3309861) (lf 86441664369572614550798350)) (node (lf 7315365933) (lf 1777753) (lf 3252619) (lf 7315365933))) (node (node (lf 43432789811215) (lf 105565532881048) (lf 860233) (lf 43432789811215)) (node (lf 10268893319) (lf 1663051) (lf 1693423836420964408) (lf 10268893319)) (node (lf 160532187676712) (lf 62128917192721) (lf 3522875) (lf 160532187676712)) (node (lf 97318524510351) (lf 1794139) (lf 3539327) (lf 97318524510351))) (node (node (lf 113810124955787) (lf 35738222026797) (lf 68726792478797) (lf 113810124955787)) (node (lf 972878684850651272) (lf 129207314768011) (lf 1056893) (lf 972878684850651272)) (node (lf 7046897705) (lf 132505178546321) (lf 3342667) (lf 7046897705)) (node (lf 35737416572945) (lf 53332555817045) (lf 113260301500446) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19361a8842d065d 0xd02327c2d5056d 0x159a328c345059e 0xd9c1a046538baa) (w 0x15a629385688cab 0x16ca32bc5c50b85 0x18922d9c5c30b8a 0xf5c15b46598216)) (q (w 0x170c2e285948cb7 0x554217843c8b2b 0x197622d84dc8b87 0x14a629485d309f9) (w 0x164c32fc5d50ba5 0x198e21e866189fa 0x1996303835f0bc5 0x57c2b985910a7d))) (q (q (w 0x148c2ce4667855e 0x1702334c4570b3b 0x19ae27e865f8cbe 0x193a336c2f907e5) (w 0x17542d7466f862a 0xdb415b46718ba6 0x149c29a436786ce 0x19ce2df85a686db)) (q (w 0x15ba33ac4890a76 0x122615784890ce6 0x13f2339c1f50545 0x149c2ef45dd8bba) (w 0x14c229ac53509fa 0x17ea298c54d0b6e 0x5222fbc5f70356 0x42c09f467781b6)))) (q (q (q (w 0x19ee0cc81d68cf3 0x19f60aa81510bd9 0x10f433fc4db0959 0x159c2c985af0546) (w 0x15462e385508d03 0x12a2341c2d308c5 0x11e422d84e30b66 0x123425845b389fe)) (q (w 0x1a1e24684708d0b 0x1122344c25902cd 0x3740a2468b87b6 0x1a3e06e81488d1b) (w 0x22348c089028d 0x3e2349c60b00fa 0xa8234ac0dd07ae 0x16642cb4697851e))) (q (q (w 0x1a6e1bd84488d33 0x222c1c5990b05 0x162a34ec11b023a 0x173c2ae458b8baa) (w 0x1a861b482b68d3f 0x1114224841f0836 0x1a8620686a08d47 0x13f2352c3d50889)) (q (w 0xd8c22345d98bb2 0xf6c1ec82b7083e 0x106c15b46a38d46 0x71c15546a7883e) (w 0x96c34446a989e6 0x196e1e8865a8d13 0x183e30780890c69 0xada2a6c5230a99))))) (q (q (q (q (w 0x149c2a746ab86c6 0x1ab610282aa8a9f 0x1732357c415056d 0x149429946b18b9e) (w 0x14942cb843a8a67 0x1ace03f81468a4b 0xaba35ac20502cd 0x14842a046b78ad6)) (q (w 0xbec1fc452182be 0x1ae606b81448a83 0x82435a46bb8242 0x1afe03f80088d7b) (w 0x57a360c20f054d 0x173c2c646758cea 0x1b0e16083428b1b 0x1b1628585090c59))) (q (q (w 0xaaa363c5090c31 0x194c2e946c9842a 0x18122e9c4fd0542 0x112c32046538896) (w 0x12cc16b84628d97 0x14d40a046cd896a 0x141c28486428a6b 0xb5416d84b68d9f)) (q (w 0x148e29185b485b7 0x97c13081870555 0x17542cf425f848a 0xae41c483bc8b3f) (w 0x9ec05e82308b6b 0x17142de45d584ee 0xd1418a83048b7b 0xc7c24e46d18686)))) (q (q (q (w 0x63e0c784b70966 0xc7c369c463096d 0x63c366849d0562 0x5840b2825c831f) (w 0xfec18b83028dab 0xee41a246d787ee 0x3740a546d987f6 0x1b7604280088db7)) (q (w 0xada36fc0e10289 0x10bc2fc44138826 0x21435f46e18c32 0x512371c6e10d7f) (w 0x1b8c372c0e10222 0x170427146e38dc2 0x10b437186148dcf 0x38400446e38c32))) (q (q (w 0x22375c0e30dd3 0x51c05c812701c6 0x8f413c46ed8292 0x1b8437186ec8ddf) (w 0x1b8630c842b0c2e 0x14dc371c5c70a25 0x66c378c15f0002 0x173c2dd46f38326)) (q (w 0x1bd60cc81da8b77 0x182237bc1ed054d 0x144c00046f9898e 0x1ac42d845138a2a) (w 0x16c626384c08a2b 0x152a37dc1c10369 0x7a22a5c55d0b9e 0xada2aec1eb0df6)))))) (q (q (q (q (q (w 0xcf424f86fb86d6 0xfe41dc83930646 0x2e400446fd87f6 0x149c2af46ff803a) (w 0x157e26384ea8a4f 0x522380c0e30291 0x12423a4703810a 0x4440044705808e)) (q (w 0x11c40e186fc8e0f 0x11d237ec2f908ea 0x11ca022c043008a 0x13142784709891a) (w 0xb740c480328e17 0x22019c3b50052 0x92415441898106 0xed626a84bc85bb))) (q (q (w 0xfcc208c4110d5d 0x4a41ca83fa89ab 0xe561d484d28253 0xfda357c24109e1) (w 0xb04208470d823e 0x168a387c34507e6 0x6040f345a38b6e 0x16de12084d28303)) (q (w 0x1c3e1a283b90e1d 0x1c462ae804703d5 0xd0a2d0c5cf0b41 0x12bc24d471386d6) (w 0x1c5e23b84f28e2b 0x12da38cc52704d9 0xeb4279471b83da 0x15e62e385788e3b)))) (q (q (q (w 0x1102350c40b0d41 0x624306471f86de 0x10430781230dba 0x19da306c149028a) (w 0x7b4255460f810a 0x13b623c84ec8cef 0xd022cdc5c50b35 0x103415b45c58082)) (q (w 0x1b76160833c881b 0x118a110c1650441 0x62e25884b50316 0xada1d4c3a9056d) (w 0xada390c3cf07a6 0x1c8422442d185a2 0x102e205840c8e47 0x1b82206c44b0c5d))) (q (q (w 0xda43554725881e 0x1c9e04483448d57 0xabc00086e30ad5 0xaa40c382608ad7) (w 0xdec15b46e38556 0x1cae03781468e53 0x1cb630b84310c29 0x1112397c0b90291)) (q (w 0x10f216ac44705aa 0x16642dc473186be 0x1cce02e85e48b73 0xddc22347358c16) (w 0x13f432f84e08e6f 0x10e239cc4c70cbf 0xb9c2b546618cc2 0x12418142e185c2))))) (q (q (q (q (w 0x130a173c3f707e6 0x119a39dc46d04d6 0xa0430f473d88f2 0xf6c1ec82b68e7f) (w 0x7b422c84b68e83 0x1d0e12982a309c6 0xfa21bac3750e51 0x6040f547298806)) (q (w 0x171602485c48303 0x124e17a849308e1 0x10f22cbc5b90b2d 0x175c27e45b9869a) (w 0x1d1e20186608e8b 0x13f42e685cf0bad 0xaba2ebc4e70b9b 0x149c2ef45758aea))) (q (q (w 0xcf23a4c4fd04e6 0xab23a5c3410042 0x19ac32e474d8492 0x19ae33884fc8cbb) (w 0xaba338c45b08a5 0x1454273456f8ade 0x42c1394515894e 0x1d4608583e88e9f)) (q (w 0x12222b9c573055d 0x165426e4753837a 0x1d5e03980088eab 0xc022c7c5990b1d) (w 0x166623984710096 0x170a3acc05f027d 0x10ac39445c38a22 0x1cc628687308e53)))) (q (q (q (w 0x1d1a019c3b70065 0x142c34043b78856 0x147628e80008d03 0x228fc51f0001) (w 0x146400045178a2e 0x628d80008a33 0x57a28dc53702bd 0x14ec0af45378a72)) (q (w 0x14ee29e815e8a73 0x8ea0afc53f02bd 0x15b4157423b8ab2 0xabe2b882ae8a7b) (w 0x13f229fc5df09f9 0x173c11d44fd8bb6 0x150e2e385428477 0x15ea2a3c5c70a8d))) (q (q (w 0x172428b45598b92 0x14de2e485368a2f 0x146229ec5c90a79 0x16fc29c45198b7e) (w 0x15b62df856e8a73 0x22b7c5ad0b09 0x16b429d40018b5a 0xabe2d682ae8a77)) (q (w 0x15ca28ec5910a39 0x15942a445718b22 0x155e2b285568a93 0x1a0a28fc5650a3d) (w 0xe942db4185830a 0x159618f8714874b 0x16021dbc503076d 0x58436945738b1a))))))) (q (q (q (q (q (q (w 0x199a2bdc49d038e 0x11c0d945818596 0x164629485668b0b 0x62a2d6c66b0955) (w 0x71c24e45b7892e 0x1cda24ec4b1096e 0x5f429045bf8842 0x172610a81668b8f)) (q (w 0x173e155825b04b2 0x11e42d645db8552 0x177e1c483f68b5b 0x4f218ac31507e5) (w 0xaaa09ec5dd0a66 0xe3c170468383da 0xe3e20e82b685c3 0xa7a369c569053d))) (q (q (w 0x11dc33b47158b22 0x1d1e0e1849e8cef 0x11123adc47108ea 0x7c004475d871e) (w 0xadc1e7875c8ebf 0x16a62b885a88ebb 0x5223b0c1bf090e 0x1d2c004476380e6)) (q (w 0x223b2c3f10b8a 0xf3c22240df81be 0x121424186668ecf 0x1da623c84a6890b) (w 0x62a3b5c2f90eb5 0x2cc066476d8646 0x13ca3b7c139026e 0xc5c2384771863e)))) (q (q (q (w 0x119c0dc848a8ee7 0x1dde1fe84f28eeb 0x10962128427056d 0x14842d5477989e6) (w 0x1dee0ad829e8b57 0x139a3bec45b09bd 0x169c243477f88f2 0x1e0610d82aa890f)) (q (w 0x1e0e16982cf0961 0xb5e25a82d70965 0x12ce187830b065d 0xfda181c3190605) (w 0x2c41c84785822e 0x11c23c3c4bf097a 0xab217bc48f05ee 0xe417847898436))) (q (q (w 0x1d4a178c333065e 0x116c25384ad0626 0x1e2e24684f28ea7 0x1e36189830b08cd) (w 0xfe23bfc4c70efd 0x47c13c42ff85fe 0x1e462b382a28f1f 0x1a5a3c9c375088d)) (q (w 0x13aa2c8c2810b22 0x120c25344d989b2 0x1d9e3b387928f2b 0xfe23cbc5cd09d5) (w 0x1dc43ae479985be 0x1e6e21182d5088e 0x104a24bc49709e5 0xc8c3a34413882e))))) (q (q (q (q (w 0x17723a3c47108ea 0x1640a345258a4a 0x1e7e24784708f3b 0x193e1d3831d0c9d) (w 0xa7a247c48f0961 0x151c0cf47a18502 0x16f425e47a38a36 0xad43ae47a58bb2)) (q (w 0x11dc3bb47a78566 0xb861c582e08eef 0x123a3d4c347096d 0xd443b4448f86ea) (w 0x1eae24c84ee8ed3 0x6c23d6c079028d 0x1c400447af8386 0x15e4177407180ea))) (q (q (w 0x125427745798d6e 0x165e2cb84aa892b 0x1afa209c41307f1 0xe9427a46bf81ae) (w 0x13d617a879e874b 0x19b41fc80bf0ec9 0x165421c466d85f2 0x5c2bb82be8b2b)) (q (w 0x15da3b2c4550a7a 0x80429045778a7a 0xae4229479f83f6 0xaac10986888f63) (w 0xd023dac2a90f67 0xbd432a47b780b2 0x12c618c84b085eb 0x1b7232ac3650df5)))) (q (q (q (w 0xc642bd46fb86d6 0x12c6258849c8af7 0x8b22bdc57b0315 0x67423647b98aa6) (w 0x1d563aa843c8f77 0x111a3dec2b50935 0x1e9e3d387bf8d56 0x9c23e0c3d30d4d)) (q (w 0x71c27747c38a4e 0xd7c2cb87308f8b 0x1f1e14086108b2f 0x17ca3e4c0410e0d) (w 0x1f361e587cb81ba 0x147a383c1130e0d 0xa7a3e7c103020e 0x146a3e8c24d050e))) (q (q (w 0x14723e9c1ef03e2 0xe3a3eac1050212 0xc44245438f8842 0x7bc0f8815e8faf) (w 0x1f6608f827a83e3 0x7aa3edc1ab04f5 0x6060c087dd82e6 0xfca3efc02703d5)) (q (w 0x51a3f0c3f9017e 0xc6418047e3822a 0x111a3f2c47508e6 0x96c156437186e2) (w 0x1fa612c82a88fcf 0x171405c80250011 0x1e40a381490686 0xd0c18b82d0804b)))))) (q (q (q (q (q (w 0x46409a42d18682 0x2cc09c40c7818e 0x71c27940b3826e 0x9ec05e82768fd7) (w 0x1fbe0b481ea8fdb 0x1d616280750685 0x15f23f8c2410461 0x7400447f38a72)) (q (w 0x2ec00447f58176 0x1fde24084e88177 0x9ea3fcc1b70de1 0x152c13847fb8352) (w 0x11d43d784708a97 0x1ff609381468f5f 0x1ffe0b6816b0de1 0x130215fc577057d))) (q (q (w 0x153c0ea44c18b76 0x7cc14082a08aef 0x45c20c83f89003 0x1c4e16187129007) (w 0x1274169c2d30685 0x1074355449d86d6 0x11d2403c449100b 0x12b2404c4730632)) (q (w 0xa642fc480b86aa 0x203e0358534901b 0x18b42fe81530bd1 0x17f61a883308bd3) (w 0x5ca38cc7190a7d 0x7e0f381e5003e 0x1043af48118346 0x18420f2c1e703ca)))) (q (q (q (w 0x814305475f852e 0x1ad2409c2950d12 0x1ad6155825b04b2 0x9da406c80d0c15) (w 0x59c0e086bb0462 0x204c30886b5101a 0x1ad612d82590556 0x79235dc75f0bf1)) (q (w 0x17e20f2c27b0fda 0xe5a409c6130526 0x204a1cbc3ed0746 0x1f40c443ed8d6a) (w 0x13862ca84e08313 0x9da2cac71d09a5 0x60c0f146b5847a 0x16542684183830e))) (q (q (w 0xd4c1af863a89a3 0x124624886cc8b2b 0x2402381830fb9 0x5240a380e101c6) (w 0x5120c1c2950c16 0x20c34980e10f92 0x60e14a860b0306 0x108422383210271)) (q (w 0x60e0c18610852b 0x1f8a366c1210dbd 0x9ea0c4c6cd0312 0x1b7e09281470086) (w 0x1b7c0a387f504f1 0x203236fc80d028a 0x1c0236fc6df022a 0x1c7636f87018106))))) (q (q (q (q (w 0x6ac3e4c3230935 0x1f7635a84f109de 0xfb415447e3848a 0x1c741f6c8130be6) (w 0x2409281468e3b 0x1f43668008824b 0x1b3638e83ed0dbe 0xfb2090c121028d)) (q (w 0x484366871d024a 0x15a090c3ed0d9a 0x4960988135064a 0x1f920c4c1890dbd) (w 0xaac40943258356 0x46409243ed8312 0x8141068243000e 0x81410481670552))) (q (q (w 0x62436f881307da 0x13bc3e484f08233 0x204a366c245024b 0x165a38ec1890552) (w 0x116c28a47c98796 0x11141a383fd098e 0x18642d983bf0892 0x6ac30d84790f92)) (q (w 0x48427d84f90d6a 0x8342f281ed0492 0x1b7c409820f0c3a 0x1f7430f45158312) (w 0x83c2f2814d0a2a 0x59409086df041a 0x624409871d048a 0x14560c488130556)))) (q (q (q (w 0x1b7c28a86bd07d9 0xaa21f6c1891026 0x1d2c2ff45158fc6 0x12ac16f834706aa) (w 0x17442cf852308d6 0xff43bf459f8b96 0x165a2d9c60509f2 0x11122cbc3cb02b2)) (q (w 0x180c07285b30066 0x77c27d81210b2e 0x464004859f03ba 0x182423c81910352) (w 0x8240b386050a2a 0x178c107861d040a 0x7b436f8813041a 0x9dc27c818907da))) (q (q (w 0x8240b382a9047a 0x62440986df040a 0xcc2fb82768067 0x72c13182a9047a) (w 0x814104816707da 0xaac0c488130dbe 0xada019c1891026 0x7a2072c37706fa)) (q (w 0x160208cc01d0046 0x6ec0bd8237061e 0x12a427484e7094e 0xd4421d41218a02) (w 0x12a622d84a88313 0x123427744f983ea 0x160617283e889f7 0x18021bfc37f056d)))))))) (q (q (q (q (q (q (q (w 0xbe41a045978806 0x13fc28486448b3f 0x112c33484fc8b67 0x1aec0c182a88ba3) (w 0x60e14782630c26 0x1a6a2fbc2d90061 0x1722334c2b10e82 0xac424e45c98432)) (q (w 0xac41828650893b 0x178c0ae86028d77 0x196c07f467d8cfa 0x18741a886148dbf) (w 0x84c10b81668e3b 0xdd4072821e8427 0xdd60358614842f 0x223bfc4cf056d))) (q (q (w 0x159206bc0d701b6 0xfb43af4565838e 0x2fe05f839687db 0x1d421cbc67d0bd1) (w 0x13fc2af45e98866 0x13b628084ec8abf 0x1d6233ec0db0ec5 0x10cc33c4751886a)) (q (w 0x1d6627f87d08cf3 0x13e20c4c50d0311 0x14443bd44f98a0e 0x1da628687688ebf) (w 0xb423bdc2911001 0x59428a42d1874e 0x12460b084908a2b 0x1ce232ec5070cb9)))) (q (q (q (w 0xa3c2c8473989fe 0x16462848754851f 0x2323a1c50b0e85 0x19e2045c08b0006) (w 0x10b42fe408d852e 0x6262168188852f 0xa3a2fec5050ef5 0x141c3a9428f8a0a)) (q (w 0x126e0e1849a8cf3 0x1d4e28c852d00d9 0x1d5602483ef0609 0x1872011c0230291) (w 0x112c22a477b88b6 0x1f4617c86d88f93 0x95e29b855b04ad 0x11cc238804b0361))) (q (q (w 0x156e04287128363 0x1f762f683550c6d 0x127a03bc0770291 0x11b224fc4731012) (w 0xcc2fd47e385ca 0x6141a147e58306 0xfb43f2418583d2 0x95612a866687db)) (q (w 0x126624c84d10f55 0x192a3d5c4210e41 0x6dc3d147f5898e 0x14ee29d85609003) (w 0x7922b0c2f30e41 0xd1c1a048098356 0x34e069851e901b 0x15d240ac11f07f1))))) (q (q (q (q (w 0x594366479f8f3e 0x134626884ee8d9b 0x49426887bd09a5 0x127c0e384728f7b) (w 0x206616f83fa902f 0x173627f85cd0abd 0x18f240dc4490dc1 0x184240ec63705ca)) (q (w 0x66430d481f8306 0x142429248218c22 0x4d401f80569047 0x1424331403f8272) (w 0x10c421985fe80af 0x5340a785ec904b 0x75c298808c904f 0xb7c23545318306))) (q (q (w 0x174298482988ee 0x15de2bb853e8a63 0x13f2415c373096d 0xa82416c1830a02) (w 0x36406f482f83ea 0x20c6035863681bf 0xc616c80970061 0x87204bc67b0c35)) (q (w 0x834155421d830e 0x14c60cc85309067 0x1d7a41ac4070ae1 0xd5c3ca475f84a6) (w 0x102420385748f2b 0x16e61e385b8906f 0x4c241ac4091069 0x44435c4839809e)))) (q (q (q (w 0x1ae603d859e8223 0x11a2244c3130911 0x100c21d483b8b46 0x20fe17c87e0907b) (w 0x21061e083c70909 0x1d2a395c1130e55 0x14e4243484385f2 0x11e441d882c890f)) (q (w 0xe061c084b4905b 0x1c523e1c7c30a7d 0x392217c42f02aa 0x1c562248445083a) (w 0x202a41dc5bf0e82 0x83c15548458406 0x14041af883c908f 0xd5e1ab879e907b))) (q (q (w 0x3923cfc1830a51 0x2126222844707b2 0xada3bec5070ef9 0xb6e25a82db0646) (w 0x10da415c21b1055 0x66438c4437878e 0x18c28e47198306 0xe9c16d484b80ce)) (q (w 0x2136353844485b7 0x11d402280470db1 0xde61bc837e909f 0x19d2136c19904d9) (w 0x16ac245437f84a2 0x214616f833e8b57 0x19ea429c1f5051d 0x4e22a5c1990a96)))))) (q (q (q (q (q (w 0x21c0f4485580a2 0xcfe15c833e90af 0xa2a0ffc1ff0545 0x21c0f5428b8a76) (w 0x17ac1a885ee8a77 0x100c3cb45958b2a 0xdd61ba85f88bd7 0x174a3cbc2530be5)) (q (w 0x19ac256485983ea 0xa840f985e48cd7 0x1ea622c87a890b7 0xc0e025846f0605) (w 0x16922cbc5970c11 0x42c09e485d8a26 0x13ac188876090bf 0xc241f4476189ce))) (q (q (w 0x10043a285250b1a 0x218602881368b1b 0x1842431c3b70c3d 0x7cc29848658216) (w 0x219e06481348a63 0x216206ac52f01a9 0xd3421b452f8a1e 0xfa417083e6886f)) (q (w 0xe9c1d780f887cf 0x21a606580fe90b3 0x436086810f0a39 0x59a087c1990e9d) (w 0x59409241c18382 0x58c0b2821e8e9f 0x207e019881e90d7 0x17c60a981590be1)))) (q (q (q (w 0x17c42f1814f0bc1 0x6c624681b08bc3 0xf722f8c3510cc5 0x14a437343dd856a) (w 0x1f163e281248dcf 0x175a335c45b0cd5 0x1bc3fe486d88f2 0x1d5618b87548ffb)) (q (w 0x9ba00cc0190061 0x60c13840318306 0x9c60c1827284df 0x2112139c1830cf5) (w 0x96c154467b8a1e 0x19ce2878672908b 0x16e23cac5010f29 0x141c25445b9885a))) (q (q (w 0x20f6215883c8953 0x10da2a5c1830a95 0x59424c44378a12 0x1d260c187488933) (w 0x10ba04bc183012d 0x140c2f5442f8a22 0x17ae21a880e8a07 0x19ca3e1c1830f85)) (q (w 0x14242dc46738522 0x10b621684368b73 0x9b221bc4310b01 0x60c087426d8306) (w 0x160628085ac821f 0x140a217c293085d 0xa642f5442b8856 0xf9e21883e68533))))) (q (q (q (q (w 0x18fa218c3530661 0x125c3bf45038952 0x9ca208c41109e2 0x1122139c1010f3a) (w 0xf643c945ad8e82 0xe5427843d9888a 0x43dc45eb888a 0x11242fb80fe8c7f)) (q (w 0x192622586488bef 0xab2090c4850241 0x108c2f542ad8412 0x17ae0a98730890b) (w 0xcfa398c2b90ce1 0x31407b433f868e 0x1e7617c87ae8eff 0x14823dcc41907ed))) (q (q (w 0x9440ff480f84fe 0x126624c81b083ff 0x18d2437c44b0fc5 0x18d64128601086a) (w 0x11143b8c7710e41 0x17e421a8614904b 0xc5618a82e6886b 0xcf22b0c5610dc1)) (q (w 0x10d42b083f30762 0x1b821d8c6e10882 0xfce1b184450e42 0xec637084350762) (w 0x10ce2fc84330c2d 0xfcc21ac4470dc1 0xec431a83f38dc2 0x1d8a1d8c4330e4a)))) (q (q (q (w 0x1eac21a443381c6 0x1da21ac81b0dc2 0x2fc0a2444181ba 0xb1407183bc8ac3) (w 0x49c17f46358762 0x179433d861c85ff 0x15841de467b8c2a 0x10d4370843f0762)) (q (w 0x1d8e37583b08ac3 0x1d723d5c4450dc1 0x10d4370836906c6 0x108c222475d8e5a) (w 0x21c60d481809037 0x1c9422283b30629 0xc563ae84350dc2 0xfcc21a86a10dc1))) (q (q (w 0x1cb218ac75d062a 0x1e121f9c6e1081e 0xec43d583b38766 0x16c21f9c3f30e5a) (w 0x1140a345b18bbe 0x52a2efc705008b 0x5220a5c0e3010a 0x18d419c82fd0dd2)) (q (w 0x111435583a30e8e 0x1b841b783150762 0x10d41b18721086a 0x1c0a17ec3f30dc2) (w 0x12342cc433981c6 0xe8e18f847086c7 0xbf437088250869 0x15842ef876287e7))))))) (q (q (q (q (q (q (w 0x1b841f986a7059e 0xc5417e84350762 0x192a18ac52905fb 0x180a1d8c50709fe) (w 0xfce2f085f5104e 0xe3a21ac1830f41 0xacc21445298d36 0x1ac426c42b38562)) (q (w 0xbf43a28661085e 0x10be18e876c8853 0x1122156c25b0559 0x142c318437d86fa) (w 0x123416b44d98a0e 0x15863cb82a285af 0x177e27f850b0c65 0x222f0c291105d))) (q (q (w 0x7b40f245f58352 0x18d60a887508c67 0xa8a145c2390515 0x5542fc46338c66) (w 0x12343bc464b8c32 0x1a54096868c8d63 0x138617e84e08dc3 0x10f20a0c2fd0281)) (q (w 0xbf421c443d85fa 0x4fe17e813e8873 0x10ea1f4c2fd07d1 0xbf41f5443b85fa) (w 0x1a0617e868087d7 0xcca198c2fd0661 0xbf4197433385fa 0xcd617e8334865f)))) (q (q (q (w 0x198229ac2fd0a69 0xbf439c466185fa 0x197e17e865e8dd3 0x176229fc2fd0a7d) (w 0xbf43a245d985fa 0x177617e85dc8e07 0xbc227ec2fd09f9 0xbf43a442f185fa)) (q (w 0x4f617e813c8e4b 0x1e7a259c2fd0965 0xbf4147472d85fa 0x198e17e8662851f) (w 0x1e922e8c2fd0ba1 0xbf42c8473985fa 0x149617e85248b23 0x175a32ec2fd0cb9))) (q (q (w 0xbf42e645d785fa 0x15e17e80568b9b 0x20b23a2c2fd1045 0xbf438c474985fa) (w 0x160617e85808e33 0x174a3aec2fd10a5 0xbf42bb45d385fa 0x163617e858c8aef)) (q (w 0x14ba3b1c2fd0f85 0xbf4436452f85fa 0x10c617e84308edb 0x17c2373c2fd0dcd) (w 0xbf433545f185fa 0x1e1617e885e8cd7 0x177217ec2fd0bd5 0xf242ba45eb8b1e))))) (q (q (q (q (w 0x100421d43c38786 0x34428f43c98692 0xe6c057856a8f3f 0x4c0bc87f8815f) (w 0x7640eb80a90076 0xdb42a78141027e 0x15a415182a1046e 0x4cc32780fe8027)) (q (w 0x15ae06481308547 0x1e8607c864f0149 0x14fa3d2c09d0271 0x1c8438a47ab86da) (w 0xa4429745bf8b7e 0x1c560cc87248a5f 0x14ee29d80810011 0xef22b9c5730661))) (q (q (w 0xcc31047c3817e 0x217424540338306 0xc0618b83008c43 0x188235ac6b50ba9) (w 0x9ba310c19d032a 0x184a3fcc1bf0372 0x1c8436247978f2e 0x209620f84969047)) (q (w 0x208e36285df1046 0x1362413c0e5088d 0x1a6c42648239046 0x208c26c86c50d37) (w 0xc543c844d98bbe 0x1b1602e813e8bbf 0x19fa3c8c52309f9 0x19fe27e85df0a46)))) (q (q (q (w 0x12d2260c4c10e05 0x1b4c29f44b586e6 0x208e17c83fa8da7 0x20b6334838f07b1) (w 0x4ca417c24504b9 0x8140f2484d818a 0x168c27e48538346 0x217e1af843a90bb)) (q (w 0x1a9c1bec3db06f9 0xd4421e43db9092 0x217c3bb84aa8d4f 0x9043de477786be) (w 0x13ba436c1a3024a 0x161413b4873899e 0x19ec309458584f2 0x21d617283ea8cf7))) (q (q (w 0x1bc238fc7210e3d 0x9bc01b800d032a 0x1774299813d027e 0x9be0c187030d3e) (w 0x1a7e2b385c10e85 0x1d0e1a7834b0ae9 0xaac15481870381 0xdac0ef83428383)) (q (w 0x4fa160c2c105ae 0x5840b9436b8f56 0x1c820b9c1b50aba 0x1a4a0dac69b104a) (w 0x1c1c0a3814501c2 0x175a349c7010396 0xdec205469b898e 0x1b3636687bc86f7)))))) (q (q (q (q (q (w 0x1c0626c88130e05 0x121a409c85d08d9 0x6bc13d48258626 0x21de0b285d490bb) (w 0x20920eac1f503a9 0xbe44274825837a 0x205620c8814909f 0xcd216bc2d70d61)) (q (w 0x193c16d433580d6 0x21e6103816685b7 0x177443dc2910065 0x1f74321487d89b2) (w 0x1eac04645958b2a 0x2243978690811b 0xd042b287788e5f 0xc6424d45658ca2))) (q (q (w 0x9e42b2875509e6 0x4940f486bd0482 0xd0a18cc8530356 0x105424b449b80f6) (w 0x123e15a848e882b 0x178221ac5050869 0x143442f45058a1e 0x159628686a68a1f)) (q (w 0x7fa0eac29103a9 0x60c3c241ff8a16 0x138628484e08307 0x1db2217c2b1085d) (w 0x141c33545018a02 0xa46148885a8a0f 0x4a214c5110851 0x6ac43640138526)))) (q (q (q (w 0xa6c26c82a08a13 0x142e27f869a8543 0x1dc2286c50d0be1 0xa4c214443f887e) (w 0x10a608b81448527 0x1446029865b01f1 0x1fda2f0c7e90381 0x15cc1f445f1850a)) (q (w 0xaac26987c48ae7 0x21d2328c6a90836 0x69400f466b8216 0x54c1a98524803f) (w 0x13cc33b82a6834b 0x36606c877e8a4b 0x21e233bc8310c05 0x14ec0f5420b8416))) (q (q (w 0xfce3f483f28a77 0xf141e6824f04a9 0x956254861c849f 0x10e421e834d106d) (w 0x109424b82b6869b 0xf36213865a878b 0x108c40d82d50751 0x10e600186d08753)) (q (w 0x71c0b284d309dd 0x10da0e3c7eb0836 0x90c07c44378bd6 0x6643b1443d81fa) (w 0x184c0a885e489a7 0x17ae432861682a3 0x114a34dc1f50955 0x91427846a78eca))))) (q (q (q (q (w 0xc2418884668d7b 0x1d5622586268613 0x10e23b2c44b0c35 0x2240f58181004e) (w 0x12343b983628873 0x5460a885f886c7 0x50a089c1130d19 0x198a3b6c07301b6)) (q (w 0x1ec2331c35302b2 0x1e44256477188b2 0x6fc3f982ec8ee7 0x174009477f861a) (w 0x1e1629f805d83e6 0x1540e48323026d 0xc040887080ab 0x7260fa85de8103))) (q (q (w 0x15a110c1630441 0x7d414d887b0cfe 0x94426d81208647 0x5844084121849a) (w 0x190421b863689b7 0x12944208590886f 0xdec39144a58946 0x205c404437b8ece)) (q (w 0x8f415445918356 0x213c3ce423d8462 0x1e7602c86ec8f23 0x1e661fe8799052d) (w 0xfaa3d5c12f01fd 0x163c082813d015a 0xb7c39441058bba 0x6b400181808f63)))) (q (q (q (w 0xc4433a400380fa 0xb7c38b846a80fb 0xb4422441ad87f2 0xc461b4872285a3) (w 0x12e1a2804b0da1 0xf0a0f1c19103c5 0xf0433043698f3e 0xd640af88350ae2)) (q (w 0x1d640ff81f906ba 0xd121aec3150ace 0x11ae17c82c5010e 0x14a20c2c185096d) (w 0xac42db467585b6 0x136426b86d28b6f 0xb7c39d47178536 0x1ee420c838907f2))) (q (q (w 0x8a41c684c28e77 0x16942d385130ada 0x5f4251848b0b56 0xb2401c8011037a) (w 0x153c3e481db0aee 0x16ec27e859d0a7e 0x112c409830d0e06 0xe3640f865c8453)) (q (w 0x1d9a21fc43f088d 0x7dc283448b8a52 0xffc20086b68947 0x10cc37280088a53) (w 0x164c3bb45a58e56 0x17c30a45ab8b5e 0xb7c1a245bb8bca 0x13fe27f861e8eef))))))))) (q (q (q (q (q (q (q (q (w 0xd023cfc2ab09b1 0x6d427f47dd86de 0x20aa27fc6c7036b 0x1b242c247eb88b2) (w 0x168c22584688fe7 0x59c12282a88fef 0x121240bc4d91023 0x121627f86cf02c6)) (q (w 0xaa440b82450ca1 0xaac3e286cf09b2 0xec427f848509b2 0x12bc2cc448589fe) (w 0x10bc1bd872306de 0xaac24283b10ece 0x85c391437b89b2 0x59420f841b042f))) (q (q (w 0xdee1bd879f0396 0xdec22287370e41 0x1e7c0e581b510d6 0x136410d8380836b) (w 0x59c0e382a686f7 0x71e26c81b504c2 0xec40b382150921 0x121426c81b5038e)) (q (w 0x71e33a8766836b 0x6d40b186e309b1 0x85621186a4836b 0xaaa130c1b50762) (w 0xe0626c85ad095e 0x17da10cc2190fcd 0x96407d80ff0036 0xdec1d784d902ce)))) (q (q (q (w 0xe041ec8741056e 0x1b2426c86690432 0x12143348463091e 0x13640da82610432) (w 0x6d610d84b48037 0x204200dc01b0d8d 0x182c3cf82050412 0x13c210cc4d90036)) (q (w 0x86636382190846 0xec410781c70b65 0x136400d860b0432 0x6c035836a8037) (w 0x86600d8772838f 0x175a130c1bd090d 0x15fc17884b3061a 0xccc01c80690a3e))) (q (q (w 0x6c2ee8583065e 0x101424185d685e3 0x19c4318432f8036 0xdae00d84e28667) (w 0x137a1bdc01b09b9 0x6c25543818036 0xf6600d84a68763 0x13a2202c01b09cd)) (q (w 0x6c21d441b8036 0x10ee00d84ea885f 0x12b214fc01b053d 0x6c34b44838036) (w 0x121e00d8534890b 0xc52247c01b0cc1 0x6c32f43158036 0x129e00d853e8923))))) (q (q (q (q (w 0x1c0a255c01b0bb1 0x6c2ee44ad8036 0x12ce00d84fc895f 0x4f225ac01b0e49) (w 0x6c396413d8036 0x137600d85d089b3 0x202a26fc01b0e71 0x6c38c44e38036)) (q (w 0x13a600d85d289cf 0x1d82275c01b0aed 0x6c14c44fd8036 0x13fe00d858c8533) (w 0x1b9a29ac01b0ec5 0x6c0c1453f8036 0x158600d85608307 0xf222bbc01b0c65))) (q (q (w 0x6c00943c98036 0x163600d85de8027 0xa42137c01b04dd 0x6c33f42918036) (w 0x16ce00d88128b33 0x17c2260c01b0981 0x6c36945d18036 0x175e00d87148ba7)) (q (w 0xd32046c01b0119 0x6c292434d8036 0x176600d87848a4b 0x10da269c01b09a5) (w 0x6c0e444378036 0x69600d81a48393 0x172191c01b0645 0x6c34d405d8036)))) (q (q (q (w 0x177e00d86628bbb 0xd72082c01b0209 0x6c114435d8036 0x6e00d85aa8453) (w 0x1b022d5c7f70965 0x8e426045f18492 0x129c293822704da 0x17de22d87c884db)) (q (w 0x1a221abc35b06ad 0x84383463390aa 0x1792010c3bd0292 0x207c2ef87070866) (w 0xf4c1eb85f30c32 0xaa43cb43d3877e 0x187c37482490867 0x207c20f83d50ca3))) (q (q (w 0x10b41f3441f877e 0x2c257858f0d32 0x185c20f86190e0e 0x40440f82b7022e) (w 0x841d383fd0c2a 0x185401083d3017e 0xff42474021817e 0x1f0430c83bf017f)) (q (w 0xe9e15883dc822f 0x10ca1e9c50d0c39 0xefc374824907aa 0x108c21f43dd87da) (w 0x4da1eec3dd0c3e 0x186a1f3c2b70642 0x182c0fb854b08e2 0x19bc0a480590106)))))) (q (q (q (q (q (w 0x179416a82b7063e 0xf3c3c9861d104e 0x4543088101088e 0x20e1ee870701c6) (w 0x91c30984f70e7d 0xa543b782430552 0xf5408a86110106 0xf3c15b8321063e)) (q (w 0xf9c1ee844705aa 0x20e16a8447079e 0xf5404184230ca1 0x9e2041c81f077e) (w 0x2dc06680e3847e 0x1c341d0811f026a 0xefc2f9814f017e 0x2de40f80830c32))) (q (q (w 0x105c209831b026d 0x2dc08f865b07ae 0x2fe3da85e4816f 0x55409bc1530c26) (w 0x2820fbc0830c32 0x2cc09c807101e6 0xbf430a85e500a6 0xff424b861d0aca)) (q (w 0x15c247861f068e 0x12bc34c81f7076e 0x20c30c83bf0cb6 0x1c630b85f9103e) (w 0xeac066824709e1 0x38a059c0b30272 0x1d430a40cd8256 0x4fc068851300ca)))) (q (q (q (w 0x33409a8101027a 0x13c06380090016 0xd1c253836d0166 0x17cc0a783bf00ae) (w 0x2e0418619103e 0xdec00582cd0a51 0x170427884c5072a 0x207c1df8057062a)) (q (w 0x17cc0a780b70c2e 0x123c1fe80830c32 0x207c2f9814f077e 0xfa005c0830c32) (w 0x13c41ca824702ca 0x53c00583a7022e 0x20c30c881f0be6 0x1c42f9814f10c6))) (q (q (w 0x18641df80b70c2e 0x2e2fc881f0106 0x5fc142828304ad 0x131c37485cd06f6) (w 0xf3430f4071877e 0x53c0aa85f300e2 0xff418a848f0b82 0x207c0418619077e)) (q (w 0x1c600586110bf2 0xaa4124870b0921 0x197430e40b3877e 0x187c16e86e8816f) (w 0x207c1df86130166 0x135c1df80b6818f 0x15d440782a0816f 0x196a066c35b06ae))))) (q (q (q (q (w 0x187c066861d0b6e 0x93412884c9098e 0x18441b5837b0f2e 0xd1c14d85c10ace) (w 0xefc2e1848f061e 0x17e40aa83150b26 0x1632066c0830c32 0x135c2ba827f0b8e)) (q (w 0x38e26484cb0e2e 0x187c26f86850ec9 0x14842ba88370736 0x1212079c0830c32) (w 0x2dc079827f0e36 0x38c248824d04a2 0xc3c0668459059a 0x5542e1848f068e))) (q (q (w 0xc542b38593018e 0x207c0418619077e 0x1c400586110bf2 0xddc0a685e48017) (w 0x111439083d50be6 0x184c05f85f2816f 0x1864325814f02a6 0x4da05bc5f9016e)) (q (w 0x108c2fc86190c96 0xb3c3e1868c817f 0x1a3a063c0dd0c9e 0x216407d818d0032) (w 0x37406382b7075e 0x6618e864f017e 0x17e405fc5a50bc9 0x1862063c14f02b2)))) (q (q (q (w 0x3362f980c70846 0x7b430e835f0a0d 0xaa434482ab0d92 0x33440f815d0c26) (w 0x1b8206ec4230c32 0x13c06b40f3805e 0x109208bc1430142 0x6405240f381e6)) (q (w 0x964344821300a2 0x3cc32586130552 0x108c06e85e5005e 0x29200cc0cd084a) (w 0x84c0788051016e 0xaa412c86330d12 0xf6c00c864b0c26 0x1c1c4268008816f))) (q (q (w 0x1b6c049806f00e6 0x33633e87068127 0x61c41740938126 0x4ac06b80f709e2) (w 0x28c0508117009e 0x4ca049c0930f6a 0x1c1c00480c50a22 0x24c037807301ae)) (q (w 0x2184433816680e7 0x1cc015802d0e0e 0x24e00c80b700e7 0xaa415586bd0425) (w 0x56c3cd8618816f 0x17cc00c80b70c26 0xea427840938126 0x91407a86e2816f))))))) (q (q (q (q (q (q (w 0x37622284f1052a 0x3ce2f986a90d11 0x3cc0ac80dd0c31 0xaa404985e50032) (w 0x18640ac80f281bb 0x6415480dd016e 0x17ca00cc0930bca 0x5740ab8619042a)) (q (w 0x24c2f280190c26 0x24e35286188033 0x2de3a087ab0885 0x84c08b864b0c25) (w 0x2dc36f80c90256 0x28e05080a300a6 0x24309876d0c95 0x13c09580c5054a))) (q (q (w 0x27419086df01bb 0x1d0443480e4813b 0x1e9204ec321013a 0x1b6a079c0ff0c9e) (w 0x84c309864b019a 0x27c41d80f30192 0x1d5a051c0a3013a 0xa9430940cd80de)) (q (w 0x26406280cd0c96 0x1bfa04cc83b0146 0xa8c07b80f38082 0x266051809d0132) (w 0x3dc00e80d90011 0x1c4099409d8146 0x274037804f0082 0x1732037c0a301fe)))) (q (q (q (w 0x110c1fe827b0f8e 0x29410986130c96 0x2402780430082 0x187c40f801d01d6) (w 0x33406480990032 0x276051806f018a 0x84c30983d50c95 0x14c05b80dc81b3)) (q (w 0x3640378099014a 0x314066809d01fa 0x1be051806f0192 0x96410987a10271) (w 0x87204cc0f501de 0x27604f80a106f2 0x1dc04e86e50199 0x26430986d50c96))) (q (q (w 0xf541e8865b00a6 0x22029c06f01de 0x3e4062812b0eda 0x1de027805301ae) (w 0x32c09780e50885 0x3e402780de8133 0x184c03b864b0132 0x14c03780510d12)) (q (w 0x1de20e8138809f 0x1dc325872b01ad 0x1de03780e9009e 0x84c04f80f30261) (w 0x4c204cc0e904b2 0x13c07480090172 0x104098409d80de 0x13c074801d013a))))) (q (q (q (q (w 0x1c1c098404180de 0x284072864b01b6 0x26430980770082 0x106027806f01d2) (w 0x28407281490c95 0x10407c80cb009e 0x61c052407780a6 0x33432580e504ba)) (q (w 0x13c037829b00ee 0x3e406280cb087a 0x184a020c0530082 0x10603780410f66) (w 0xadc004804300a9 0x13e09880cb018a 0x13e027856b02cd 0x192c30987b30549))) (q (q (w 0xac017804f0e0e 0x1040488095005a 0x20e406b402d9076 0xac383814301ce) (w 0xaa2015c02d0082 0xac325861301da 0x3ea016c0411076 0x192c30980710f66)) (q (w 0xb6016883b0056 0x32407882130549 0x26c34482a4805f 0xbc016813900a2) (w 0x20ec015864b0c26 0x714155402b8082 0xb615486890272 0xbe309815d0125)))) (q (q (q (w 0xb601585e5005a 0xe3c34582d90d29 0x184c0a8815d0c32 0x106016802b0bca) (w 0x1a2435684a30c15 0x18741c282d901fe 0xac2f28041103e 0xb418e864f068e)) (q (w 0xb642e780fe809f 0xac027882d0706 0xb418e864f0082 0x3e435f86ec809f) (w 0x54c16c82b30bf2 0xc7400c8619070e 0x20142f2864f0bb6 0x104016802b009e))) (q (q (w 0x10621085ac8033 0x183c38386b30011 0x54c2fc8111009f 0xb400c80410c32) (w 0x17e2028c02b0bca 0x10430c81530226 0xac2f2802d0032 0x35c010814480a7)) (q (w 0x54c2fc805100a6 0xb400c80410c32 0x141a00cc02b0bca 0x1724222861d0b2a) (w 0xaa415580f503da 0x4b4064802b103e 0xbc06b81450032 0x179406b8145025a)))))) (q (q (q (q (q (w 0x8608980190056 0x13408582df0ae5 0x1ab413d808b0c22 0x103c0b385e10c2e) (w 0x21141fe812f025a 0x16ec00c80c9088a 0x20b430e835502a2 0x842fc81530c32)) (q (w 0xf5401585e50c2a 0x842fc81530c32 0xa2016c02b0bca 0x96c356808b02e2) (w 0xb3c16c868901d2 0x1114224838f0552 0x17e40a9861902a2 0x2401585e50042))) (q (q (w 0xf5400c80c5005a 0x842fc81530c32 0x1efa010c02b0bca 0x10401080190196) (w 0x8400c80cb0d56 0x54c02785f88053 0x31401080290c32 0x6601585e50032)) (q (w 0x17940ab86e30c25 0x8600c85f30b7e 0x84014c0c70c31 0x1792010c0190be6) (w 0xa42f9402b8b7e 0x1a4c10b40298032 0xa542d2803f083a 0x5940b182a90486)))) (q (q (q (w 0xaa010c0290042 0x84016c61302ae 0x8601480190be6 0xa400c802d0be5) (w 0xa2010c0210556 0x17e40a685e50b7e 0x6600c85f30042 0x1e9c1c784210621)) (q (w 0x138c37b867a8043 0xa6047861d064e 0xa430a88070889 0x1df4124845b0b5e) (w 0x187440f83150b82 0x187c04184c70056 0x20c24580831036 0xae20187448053))) (q (q (w 0x1d1429183fd0a49 0x2342fc402d8966 0xe5a017c6110c2e 0xab40b3403f87e6) (w 0x123c1fe80b28083 0x186440f83b70c3e 0x641df86170106 0xb34071828a809b)) (q (w 0x14fc248817d0376 0x17cc3cb85610ebe 0x159c02686130cb6 0xc5402b83b70802) (w 0xefc30b881f091e 0x13604186190032 0x123c1fe83b30015 0x20c30c8019077e))))) (q (q (q (q (w 0x2a026c81f009a 0x20c1d3842700e6 0x15c1af85e5009a 0x187c1e2861d103e) (w 0x20c30c8019077e 0x2e02682b50562 0xabc2c3844b0f0d 0x15c32b837b059a)) (q (w 0x101c25585bd060e 0x18641db84c7091e 0x20c0268019077e 0x186c17b877a809f) (w 0x185c32b837b009e 0x131c40f83b70956 0x20c30c8019077e 0x8c2005c00b009a))) (q (q (w 0x9e409a823f016a 0x18541e98618809b 0x11e42d5404f8032 0x165c280860880a3) (w 0x12e02581ea80a7 0x10202ac7450c31 0x1812020c6ad0fd2 0x1f9430485810b22)) (q (w 0x6a037c5fb0c0e 0x178c037803f062a 0x814303866502ce 0x7b41078209041a) (w 0x4fa00dc6030fca 0x34a01fc0650212 0x10342d9406f81a2 0x130a019c4650066)))) (q (q (q (w 0x210a038c4530b6a 0x1ce3b582f90746 0x135203bc2f90e1d 0x1d2041c2b70726) (w 0x58400f407586e6 0x159c282861c803f 0x4a045c87b062a 0xada035c4a700d6)) (q (w 0x18641be88490842 0xd4433d808f8732 0x1484283845b0e86 0x7640eb8179036e) (w 0x8dc259854d0a46 0x1e5c30a81f50116 0x15c2048c29b0392 0xd2c1a8834f011e))) (q (q (w 0x6fc128850702be 0x7d4259852304aa 0x179414d8797046e 0x22c0e4809100c2) (w 0x18630e829b0c2a 0x117c22982c706f5 0x2461b1878a811f 0x10c2049c1af0e11)) (q (w 0x12bc2c181a507c6 0x112c3234095903e 0x26e40f83148133 0x1f8a04ec81f091d) (w 0x76204fc2e50eea 0x207c0eb40a1903e 0x29640f81da8147 0x4fa059c81f0281)))))))) (q (q (q (q (q (q (q (w 0x207c14f40b5903e 0x2e640f8680816f 0xeda062c81f090d 0x207c25340c7903e) (w 0x32e40f84aa8193 0x12ba066c81f0959 0x207c25940d1903e 0x35e40f813c81a7)) (q (w 0x1d6206cc81f0ea1 0x207c02b40db903e 0x37640f84dc80af 0x1d1206fc81f09bd) (w 0x207c2e640e3903e 0x39e40f84e881cb 0x10aa074c81f09d5 0x207c27f40eb903e))) (q (q (w 0x3be40f853e81db 0x141a078c81f0a19 0x207c2bb40f3903e 0x3de40f858c81eb) (w 0x142a07cc81f0d3d 0x207c2cc40fb903e 0x3fe40f81fe81fb 0x1302084c81f0b65)) (q (w 0x207c2e94113903e 0x23640f808c822f 0x10da095c81f0bb1 0x207c0e4412d903e) (w 0x4c640f86c4825f 0x177a099c81f0431 0x207c0824135903e 0x4de40f832e820b)))) (q (q (q (w 0xd7209cc81f0451 0x207c0e3413d903e 0x50640f82f0827f 0x1420a6c81f0c69) (w 0x207c0294051903e 0xbe40f802e80a7 0xb202ac81f00a9 0x207c015402d903e)) (q (w 0x53e40f85aa8057 0x9b20a8c81f0de9 0x207c0274153903e 0xfe40f803e809f) (w 0x182035c81f00d5 0x8ac2eb4061903e 0x186428785e482ab 0x1a8436e41578c3a))) (q (q (w 0x56617d85410816 0xff419e834700a9 0x640ac82fb07f2 0x15617d83fb0772) (w 0x34429987350169 0x15608e805482b3 0x47602a883f0011 0x34a04ac0950299)) (q (w 0x111a0a6c7c90b3a 0x94428d415b85a2 0x36c07380f70512 0x1eea07bc09b0ace) (w 0x89411d415d85d2 0x9f412684cd0186 0x151428b853d0a6e 0x8c00440c382de))))) (q (q (q (q (w 0x586220860a8047 0x3ea09cc139029d 0xc2c07141718806 0x3442c183490662) (w 0x92c11a80b682f3 0x145c06a40b7845a 0x5fe2e482aa82fb 0xfda0c6c55d0c15)) (q (w 0x1bac214411b8236 0x6be108860a834b 0x6ee0fa80130191 0x12602483f10609) (w 0x3ba0e2c8470c15 0x372077c0570f52 0x422007c00f0022 0x182a008c03b007a))) (q (q (w 0x3d430541a38346 0x71e3ed860a81eb 0x7a0e4c0110169 0x196431e401f840a) (w 0x76610384da83af 0xfa20edc35b00ad 0x144a0f5c0e30652 0x186c35b82e5020a)) (q (w 0x16e40688533007e 0x1a641e481eb07fe 0x34429980b500d2 0x8ac129817c83d7) (w 0x7fe177810483ef 0x2e6101835f0171 0x80e1a48409085d 0x1894314835101c5)))) (q (q (q (w 0x19dc0dd42058c46 0x15d41e0834c840f 0x18f2101c2030b72 0x17ac0f5412d825a) (w 0x163c30b86190c2a 0x1e2a048c09101a2 0x12f20f5c0910832 0x106417383890e16)) (q (w 0x7ac06585bd0eca 0x1092048c091082a 0x1264384878b0582 0x1bec04141eb8122) (w 0x1882104c2df0107 0x340848467020a 0xc4c108c183011a 0x1ada109c4670bd2))) (q (q (w 0x3fc22f816f0a86 0xe6406e84530a62 0xdcc32a82b90bda 0xb7c1718341068a) (w 0x342cd85a10426 0x1c042c7856900b2 0x32404681830196 0x1b2c31e864101a2)) (q (w 0xed20b7c4a10276 0x38c02b845307c2 0xd041a283470572 0x16f42d0821105be) (w 0x32c38080ed0b36 0x186c3b2802f00b2 0x4ec0b786170bd6 0x7ac04884a109ca)))))) (q (q (q (q (q (w 0x1064279416f8c22 0x1d94233821188ee 0x168420a82090c36 0x7ac0b7813b0e02) (w 0x40439d40918122 0xf041a8867882df 0x13c30e81890b72 0x164c04884e50c2a)) (q (w 0x7ae30c809b0b5e 0x12ec25c808f0d4d 0x17a41f584b507fe 0x26c2e08039006e) (w 0x32c2cd80d10b1e 0x14ac2ac82ee806f 0x84e3a9806d020a 0x13e413e827f06fd))) (q (q (w 0xdc109808b025e 0x60c07680b9001a 0x17ac30e845b011a 0xc9c04d85af0c2e) (w 0x24427281eb0c32 0x19e210ac61108ca 0x85e2d783c1078e 0xd4404d820501e2)) (q (w 0x119427286290c46 0xd1c35c42058122 0x16bc05c83d90bce 0xbe423884770136) (w 0x18a422d82050f22 0x19e2102c091042a 0x3c40c485b90782 0x87630a821986a2)))) (q (q (q (w 0x24423284e50c3a 0x81426c85af0b26 0xd1c20c866c844b 0x11dc30e845b07b2) (w 0x16bc11282f908e2 0x24410a820509b2 0x81e09d8206840b 0x1872102c2050c31)) (q (w 0xaf406142158122 0x8040ae84530f1a 0x3f422d844b03f6 0xd4407881890bee) (w 0x16e430881eb042a 0x26c2c980610c2a 0x1c042d080cb0b36 0x1d4a061c0910276))) (q (q (w 0xd1401a82df020a 0x16419381cb0da2 0x43c03181f6806b 0xae401a860b025e) (w 0xbc0c18671001e 0x4ec30d86170eca 0x32429380cb0b36 0x30c308861d0172)) (q (w 0x3e04882050136 0x414289838b0d6d 0x57433582bb0f1a 0x163c31b812d103a) (w 0x3f6320863d01a2 0x11f413e822b0ffd 0x13e4297810f00c6 0x4b4025860a825b))))) (q (q (q (q (w 0x5c02c816901fa 0x19c404685f70572 0x75c32086250c86 0x16bc00786cb0c7a) (w 0x149c065859b0136 0x4ec38085a10192 0xafa007c091040a 0x38c1cc83c70f1a)) (q (w 0xc9c1a3836700ae 0x9f4031877e8097 0x13e407ec16b0212 0x182c410808b0376) (w 0xae400b804b0936 0x17943b285f70ce2 0x1c042d085af0c36 0x26c05c83270276))) (q (q (w 0x184430e80cb0b36 0xf7c04882050186 0x7b40f14017801e 0xcb4305848308da) (w 0x16bc31b82070656 0x14ba025c0590136 0x16bc27c819901fa 0xc9c02a818d0136)) (q (w 0x2d40b480590096 0x5bc33885f708b6 0x1b2c32086250c86 0x168400783df002e) (w 0x1c04299859b0b7a 0x24410280d10196 0x944130400f8276 0x94441240178836)))) (q (q (q (w 0xa3c06d843b0836 0x19142638281086a 0xf1c27e404b8c4a 0x100c01580c70782) (w 0x982048c09b0b96 0xa4c20d82510812 0xa04147843501b6 0x172c2b3861f098e)) (q (w 0x12c23286110136 0x3c04d85670b96 0xe02025c4a108ca 0x172c1e083c70242) (w 0x26c1c685af0b82 0x18a4315845b098e 0xe341e381208187 0x16bc2e584070c3a))) (q (q (w 0xa0404d8293022e 0x3c061861f098e 0xd82025c6190096 0x3ec071847f027a) (w 0x15bc41a820301ee 0x154c2aa85570aa2 0x23c25f80b1045a 0x17042cd85bd01b6)) (q (w 0x32c25085690d32 0x131c06880df0136 0x18ac3aa80c30192 0x3c30f40c38c4e) (w 0x654240846881fb 0x102412680168243 0xa3c14981170b96 0x199a00bc2810136))))))) (q (q (q (q (q (q (w 0x9442e88765011e 0x166c2048407049a 0x45c00b85c10b96 0xa0404d80cb0526) (w 0x30c25080fd098e 0x191a00bc00f0096 0x112c04740fd894a 0x101c0de80fd0cce)) (q (w 0x36c149841b0812 0xa3c21a817b098e 0x172c2cd861f0502 0x26c06585670b82) (w 0x12c00780c3002e 0x1e341cd8666802f 0x36c04785d102f6 0x166c2d0811701ca))) (q (q (w 0x37c2b385c10b96 0x32c3808281051e 0x189432284c709b2 0x12c00b86cb0c82) (w 0x11a2007c13b001e 0x3a00bc195037a 0x6fc03e400f8052 0x94414e84a90906)) (q (w 0xf62025c45b049a 0x184a03ec30908f6 0xf042d4400f801e 0x27418482cb0fae) (w 0x1fbc0a640c381c6 0x45e1ff856c81fb 0x106c1fe82670b61 0x3ee08084c701f6)))) (q (q (q (w 0xada096c6550685 0x1f7209ec3670d86 0x5361b7849d0af6 0x212c28981f101ed) (w 0x26c2b380db00c6 0x3c410b80e281ef 0x6400740f18136 0x1bc03480b2801f)) (q (w 0xfd2059c1070f9e 0x1d1c1fc415d87fa 0x5ee16f833482df 0x4fc2dd88330c15) (w 0x17ac30a8617011a 0x1d2430f408d8c22 0x1d9430d861d1042 0x664108814e831b))) (q (q (w 0x158a0dec61b031a 0x2ac113828d0a3a 0x134c3fc806700c6 0xbc0a78183021e) (w 0x4ec14d86170bd6 0x6406485270332 0x186c0c684e5037a 0x63620c81ac821f)) (q (w 0x572087c10f0c15 0xb7c26184ed0712 0x14439e826b04d2 0x187430d81010eca) (w 0x32c2de809b0b96 0x57630f80cd0b42 0x6061a287df0301 0x60430a845b0ed1))))) (q (q (q (q (w 0x14439e819105be 0x43c30c861b0eca 0x168404d85af0c3a 0x57405a8059019a) (w 0x57606885330c3e 0xe2413584c50225 0x10643dc818d09e2 0x60606685a10202)) (q (w 0x5f41fe83690139 0xc34055803909e6 0x53c25a846d08ee 0x2d400680cd0b42) (w 0x27606b80d10a66 0x2b411c845d0de1 0xc426184bf00e2 0x149c06585bd0b36))) (q (q (w 0x3f2018c0cf0192 0x89c132826f08ba 0x6740ca80310156 0x1d94005809d0322) (w 0x14cc05a800d00b2 0x5740c080d701a2 0x187408786190c36 0x27602085f28063)) (q (w 0x179417e805b06d2 0x3b42c9800d1066 0x4ec04d802f0306 0x185c30e810f0c32) (w 0xe42017c0310bd6 0xc626184bf073a 0x20dc0c4850f00d9 0x1b628c851f0a5a)))) (q (q (q (w 0xba067c30d05d9 0xb1c036402f8032 0x13c14b80690c9a 0x5bc16f82f90c2a) (w 0x160c30e85eb0c3e 0x72c26c80d10b26 0x40c0838101005e 0x1b61e086a680d3)) (q (w 0xd7c30a85bb0661 0xfe42f282df05f2 0x40430e84191066 0xbc03480d10b06) (w 0x1a630c810b0c2e 0x93c1e3853d01a9 0xdec3be87950782 0x2ac14284c708b6))) (q (q (w 0x187c0c884b50a6a 0x17042d7801f093e 0x2d430e800d09b2 0x1a406b80d10a66) (w 0x1dc10e401f805e 0x187400f84e508ca 0x16bc29980b500b2 0xbc26c80d10b26)) (q (w 0x122200fc61900d2 0xf641ff83c703fa 0x20f428782fd0906 0xc9c01b821306be) (w 0x16bc2c9808d08b6 0x185c076800d09b2 0x34429980b50c32 0x187423281cb01ae)))))) (q (q (q (q (q (w 0x7e00f8069005e 0x18541ba87990311 0x4ec08085eb0f22 0xf1c0ed40378c16) (w 0x15e4082851e80d3 0x4f41cc80690aea 0xbd43c8861701da 0x179402c806700c6)) (q (w 0x4fc09880b50c2a 0x164c2998583006e 0x182c23284d901a2 0xff40ab40378c3a) (w 0x7c01b861880ef 0xf0a00fc019005e 0x16ec0bc81350166 0x34429985e50c2a))) (q (q (w 0x53c0678108805f 0x15fc2c4803104d6 0x42c06585bd00de 0x422018c103020e) (w 0x5cc0c880270eee 0x31402c81e703d2 0xbc19380550062 0x83c2f580410be6)) (q (w 0xb2415f40318eca 0x3743e48399061a 0x5a432a814f0212 0x79c0f481850322) (w 0x36402c800d0b76 0x166c01880d7016a 0x179406880cb0a66 0x7c107861b0eca)))) (q (q (q (w 0xdcc03d81848063 0xc64198030806f 0x1be113828309cd 0x1f241ba87eb0e69) (w 0x1ee305813b02a2 0xa641a6836902f9 0x15fc0c682ed0c3e 0x41c08185eb0f9e)) (q (w 0x13642c981010216 0x16840cc814f061a 0x6d430a408d819a 0x5b4046813f02b2) (w 0x11dc2cd854f00f6 0x53c06580c90212 0xc430581990eca 0x1e22018c01f0c36))) (q (q (w 0x20c37e407b8492 0x3ba041c2f705f2 0x83c041802f00f6 0x1042f983cb0202) (w 0xbe00f80310bd6 0x147c16b82030c3d 0x79c0c884b50156 0x2d402c800d00ca)) (q (w 0x26c06885930a66 0x20c235869c8083 0x185402080d680cb 0x1382020c20f00ca) (w 0xf2c04e40658be2 0x187c20184c700ca 0x19410782d680cb 0xc400f80410c2e))))) (q (q (q (q (w 0x5ec238402f805e 0x3ec3e78477002a 0x1e4430a82990406 0x13642e585930bd6) (w 0x3442c184990c3e 0x10630580cb0b7a 0xdcc30b87b10681 0x18542f280590f22)) (q (w 0x10409f8131016a 0x34430f85330b1e 0x7c017860b0932 0x184400c86190062) (w 0xbe360860a803f 0x38a00fc029003d 0xeec393403187fa 0x106193860b0c1a))) (q (q (w 0xbe402081cb0f21 0x8c388404187be 0x8e34880890e5e 0x8a032c4c70121) (w 0x11e3488439008e 0x1ee0cc868301d1 0xe39780030011 0xc10781190291)) (q (w 0x1eb403b40038112 0x2203bc1230fc2 0x7c2fc80770672 0x1d94084407780aa) (w 0x34434c807705be 0x8c30588210c36 0x7c2fc804100aa 0x1054104846c80ef)))) (q (q (q (w 0x8c30588210eca 0x10406685a100aa 0x25a041c01f0bf2 0x15f417680390d06) (w 0x484236853908fe 0x153c3b2806f029e 0x187c06685a10192 0xf7c193816b0106)) (q (w 0x8c305807b1042 0x17e4020861100aa 0x10430d8077003e 0x87a011c01f0bf2) (w 0x97c3d68187092a 0xaa438381110556 0x7c2fc86930012 0x1fc38281468073))) (q (q (w 0x10419c80388083 0x9201cc01f0bf2 0x100c0158157068e 0x7c2fc80390c3e) (w 0x34434c86170c32 0x54c1f28270804b 0xe60648527044e 0x57c3ff810d02a9)) (q (w 0x11f417580390083 0x16843b2814f08da 0x1ec0b6816b019a 0x186c023860b1042) (w 0x7c2fc8611004a 0x187a012c61d0c2e 0x128430b849900ca 0x17e430c800308ca)))))))))) (q (q (q (q (q (w 0x1fe2001c025003e 0xe4020801704e6 0x153c29385a105d6 0x334084816b02da) (w 0x1d940a7807b0192 0x186c023860b1042 0x17e430886170006 0xc2001c023003e)) (q (w 0x8e3fe82ff0b2a 0x3c2012c1270089 0x1854272861d08ca 0xe600186190e3a) (w 0x8e30c80230349 0x187c011802b0c2d 0x1c7400f85f90072 0x6c2011c0030c32))) (q (q (w 0x7c2fc86c90d26 0x160c3ce83308073 0x1e042f2404181a2 0x1ebc16f804106a6) (w 0x7c2fc8693004a 0x119403240258c32 0x186401286170942 0x8c01c861f0c2a)) (q (w 0x5c0af40238006 0x4cc2b8822702ee 0x116c03485f700e2 0x166c30e800b0f9a) (w 0x13c1cf80cb0b7a 0x38c06685a10f1a 0x186c3b286190e3a 0x2e00f85f90c22)))) (q (q (q (w 0x17cc2f283cb0269 0x1b2415486890f02 0x8c30a86190016 0x206408440038006) (w 0x32c2de84c30712 0x5e106860a8017 0x182a00fc1ab0c15 0x83c3054023810e)) (q (w 0xe60e581b2804b 0x182a020c1a90c15 0x77c305404583c2 0x1560ee860a808f) (w 0x182a037c7fb0c15 0x79430540718a2a 0x1ee192860a80ef 0x182a041c1cb0931))) (q (q (w 0x202430540878d26 0x236284860a8113 0x182a04bc3190c15 0x82c305409d8a76) (w 0x206040860a8167 0x182a067c5910c15 0x72c3f940d590ae 0x3a60c2860a81c7)) (q (w 0x182a076c1cb0b09 0x76430540ef8bea 0x6e00d860a81e3 0x182a01bc0370c15) (w 0x126c3054035806a 0xa400c800281f7 0x1cc3a3811c8007 0x6bc01b407385f2))))) (q (w 0x191c10c8638806f 0x26c2d785930c82 0xdb402d81c881fb 0x3c2fc405b8192) (w 0x41e04381038006 0x12a085c36f02b5 0x22c097809b0b5e 0x21b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,1581242),(5,8080367517457847828522),(7,12886425631),(8,58830448975883),(9,130868618266211813188427790),(11,106114751537198),(12,33),(13,67706967138855685026332702),(15,129205167022126),(16,1843407),(17,113809051148334),(18,132504104607790),(20,225),(21,563003285842821152),(22,76471679362562207540445216),(23,132504104665134),(24,121502545084448),(25,864749957293801514),(26,318540521099832580475467690464295337975814),(27,132505043869742),(28,1053936882281431087),(31,10551947481160811274251),(32,102815813951534),(34,97317987409966),(35,97318255845422),(36,1053958324973297819),(37,111225750706041200413483065),(38,14765482138),(39,131956429406296),(40,68727060914218),(41,623987672086694262817761796126),(42,97318256042030),(43,53332220182560),(45,3948044602131592912907),(46,15975173127648921772049),(48,1080977164629041184),(50,4612190479866279976992),(52,62128917127200),(53,2914878324013321682975),(54,886396503815640993730744909896),(55,102814673100846),(56,9335133471323024957486),(57,1135039063265075407),(58,132505043869831),(59,102816149749806),(61,8670951612624504176686),(62,111234531356220838533414989),(64,113812003971118),(65,1139543212647989295),(67,1302574),(68,129205167063086),(69,8855301882247194730528),(70,9335133468023953121326),(71,1693550280258109513),(72,37783212012043701217615904),(73,1139543212647997579),(74,708131022280026413521694760974),(75,5132043903511762050327267536650286),(76,131957099724899),(77,413),(78,932338592495321134),(79,7383693401798483610300884095459404),(80,1360113478899384334),(81,1360113478899417102),(82,1360112928808026126),(87,28110587807869520008265734),(89,132503232192558),(90,1288047087694594062),(91,792374110366181861467627921426),(92,15200626076825239683089),(93,98416425255046),(95,1302544),(97,60150082105389812032584157029074305056),(98,17594266599438),(99,563003285842886688),(100,432),(101,420),(102,416),(103,1135039063264813102),(104,428),(105,424),(106,932341891030114350),(107,17594266632214),(108,10551893412126692425745),(109,1441220604597805088),(110,7181221926),(111,7785431122),(113,8892384591956231471151),(114,8389361724),(115,35738154827808),(116,8892267506061762740270),(117,563013731606028348),(118,1053945129088679983),(119,842267148361449518),(120,132503701921838),(121,7583957040),(122,96720965417101575888158752),(123,309504656600051881609282052102),(124,124528251687747438365638681),(125,936862535235280942),(126,72544183262023821103546400),(127,1441187617638187025),(129,1523870),(130,409868250168680467),(131,1523758),(132,58830449360938),(133,132506252337294),(134,594269251871625529468305924128),(137,7785300018),(139,14647151694822637142088),(141,120960977617043),(146,1139544862251368620),(148,120410080764051),(149,292759816450072593),(150,1085484072321990798),(151,508942495779250208),(152,10551749296938616569873),(155,563013732679770189),(156,4575274454475914690598),(158,954876934147416206),(159,355810211233259546),(160,2535588434585428005269529453387794),(165,113810125045895),(166,9298244509317771944078),(167,7248633898),(175,222104838832168),(176,87421443252270),(184,68726725288027),(190,108099036648652806),(191,16174817460),(197,132506990543048),(199,9298244509315087335596),(209,102815948431406),(215,132503030603822),(221,4169256920474808737806),(224,12953485483),(226,16174817326),(227,129205166882862),(234,11142342363015744405542),(248,1819489987075645487),(255,6693457639999320171120349900070922),(257,15054128499941815476256),(272,1080969475833340048),(286,12953477266),(327,562985691509030944),(328,11806564761258609205280),(361,1049453076279795854),(363,139104396075184),(365,132505983983792),(368,3357681263619953197062),(378,1058459725644046478),(384,995415378242396298),(385,130305953980587),(401,4169401053807041175584),(409,13208949726246301384768),(410,12322780866295170981919),(415,932356183070220359),(438,3547423),(440,123709823770769),(442,113260301246479),(448,206715971502136),(459,1008911880251637793),(466,1139540462862491827),(472,1657386792527724592),(484,12986944727088460570656),(492,1657386792527921232),(500,1558296054712582170),(514,1711436585663037532),(518,128655746162752),(520,1139543211574362293),(525,1711436585663037500),(530,16980353224),(585,139103993192653),(600,9298244509318241714379),(616,16980476084),(620,3383355),(634,132506923425997),(637,139104597450987),(641,13577884622014814830640),(654,222652312666118),(655,224851335921670),(656,224853617901608),(663,508942496047685664),(665,3514655),(675,3186987),(676,3350827),(678,3481903),(679,3547439),(680,3186995),(685,1085481323139948679),(687,208915598639164),(692,3547457),(698,224306009833544),(705,3514703),(709,3383643),(711,3514715),(714,1080987069696835665),(717,3449191),(718,3481959),(719,1058466322915647630),(720,3416427),(721,3481963),(731,139104395854029),(732,1585320400450560032),(734,3449203),(738,114363102093451),(740,132504104632497),(746,12550832298),(750,13577312604387119996975),(763,196820165550118),(766,96718677547955175890878481),(799,2140056527769685803014),(804,138554169589859),(809,128653464461342),(810,132505379938511),(824,196820165476422),(825,11806425149669892284448),(835,139104396075210),(846,14698111110),(849,139103322103961),(855,139102986346675),(856,139104396075208),(858,12550873258),(861,8634058125027780444298),(868,16174817453),(869,128657893646432),(870,1139542662825058476),(872,8634058125027579117706),(875,8634062630277010899082),(876,986402131404865678),(882,1302675),(887,102816753819802),(889,32340684347767820887670790),(892,138549069258782),(893,132505044336841),(894,1135036313412165786),(898,15771852939),(899,10671579270),(900,139104396075178),(905,1085481323139809415),(910,131955220553809),(911,1085491220020060364),(916,12765709902292852490266),(920,196825936961634),(921,79167991570447),(926,13356005721448725102666),(933,114363102478471),(934,12953452601),(935,1139544862251368629),(941,1135039063264952522),(942,4612194960923368480800),(946,1917027),(952,196828219367522),(956,16980476104),(960,16174817425),(961,132506990485703),(967,14698373298),(971,12886147129),(977,17531343052985563827470346),(978,990906828866093201),(987,114363102478351),(988,139102919475354),(990,1139542662825017516),(997,10671546392),(998,87421308641369),(1000,1058466322848104590),(1001,1747432393037717551),(1002,1824007878944710662),(1004,14698373290),(1014,12550750355),(1016,16443138194),(1018,138554572185712),(1023,1918673077040152985610),(1024,18438258805648117498970122),(1025,139102919409823),(1030,113813010628689),(1034,139102919409851),(1040,128655343083563),(1041,1058466323049865370),(1044,1630433370859986986),(1045,1085495067438227601),(1050,1824026575072108616),(1051,1837537373954220104),(1061,1823983689688825871),(1064,936862535235256395),(1070,129205166882955),(1079,1630361895087759402),(1081,139104060350645),(1083,12550774954),(1086,28724166703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1a8c30c80b9017d 0x4bc04d861f0f2e 0x6430e85f90eba 0xc00786130c22) (w 0x1c1c0a1400f820e 0xd1c07c87ca817f 0x3e604d87cd00ae 0x2fc07c810b0c31)) (q (w 0xc3098103001e 0x2840cb87fe817f 0x9f413f80a70146 0x1794148800903e6) (w 0x2fc02c807900fe 0x26c06485670a9e 0x184400186130206 0x1ac430f4079820e))) (q (q (w 0x159c03a85e50bfa 0x62a03ac55b0136 0xd1203fc74b1052 0x52c16283bd0092) (w 0x21407c8057077e 0x1241b786188093 0x186c03f834706ca 0x16842ad80751042)) (q (w 0x184c30880cd00f2 0x40c00781070006 0xd1c3db400f8032 0x1d625883408093) (w 0x17ca03cc0030c25 0x2e41e585e502c2 0x3c30e809b009e 0x13e30c80790206)))) (q (q (q (w 0x3c027871d0645 0x186430e80030c26 0x7c2027c0190052 0x36c140855f106a) (w 0x200c30b4079851e 0x2084236886f05be 0x187c04187650c36 0x172c2d185b900f2)) (q (w 0x136406985670b26 0x184c30886190c2a 0x41c007804f0006 0xe00c80290206) (w 0x7c3ec400f84c6 0x3642f7404f8006 0x6c2ca802d0c76 0x11c00b8055012e))) (q (q (w 0x1b3413c82a70202 0x6430c81a3011a 0x49200bc003001e 0x9dc3f6801b8fe2) (w 0x5e001801710ee 0xcf41a3806d00ad 0x116c16f82b900fa 0x1034019833300d2)) (q (w 0x16bc31786310c5a 0x34c2d1859d0136 0x1abc3de402d864e 0x68c001878f0832) (w 0xe92019c003009e 0x1e3c20c87b90606 0x156001811f102a 0xce00180330fb1))))) (q (q (q (q (w 0xd1409480230011 0x42433882df0572 0x644069859d0896 0x186c30e80030082) (w 0x146028861e80af 0x14404c87f501bd 0x186c08f86d70712 0x64402080570006)) (q (w 0x1f6400140518006 0x13c019805100af 0x13e13d80028067 0xa028c22f0005) (w 0x7c0014069834e 0x1b608f8002803f 0xa03cc2750005 0x9dc001407d822a))) (q (q (w 0x20e13c800280ff 0x8b2042c00f0341 0x3c0cf408d801e 0x2660d18002812f) (w 0xa020c0410005 0x1fb400140a78dde 0x1be0378002817f 0xa038c0710005)) (q (w 0x1ec001407780ee 0x36600787a280f7 0xa07cc00f1001 0x3d400141038252) (w 0x41e35a800281eb 0xa085c5d50005 0x224001410f838e 0x44642e80028113)))) (q (q (q (w 0xa08ac8770005 0x3c31f40818102 0x33e06780028233 0xa071c0e30005) (w 0x3bc00140ed81da 0x136026800281df 0xa078c0f10005 0x3c05b40038126)) (q (w 0x2b43b284c2801f 0xd1c01840938156 0xb141c9834307ee 0x1c4c36c82f3056e) (w 0x131c25e40318046 0x20a055c7650c3e 0xcdc074406d80da 0x2cc16d83bd0676))) (q (q (w 0x144081811b0dae 0xcc07780bb0182 0x7c03680790082 0xcc03680790062) (w 0x1904365800a8063 0x15426386488017 0x32c08985bd0986 0x2c01886d70712)) (q (w 0x88c020801f0322 0x6402b806d00f2 0xc602887bc8017 0x3bc08780990106) (w 0x10601386d08067 0x1bc019802301aa 0x3ba011c00b021e 0x132018c0990062)))))) (q (q (q (q (q (w 0x8c02386bb084a 0x13c005810f00de 0x1ec01880828047 0xc6005802300de) (w 0x26401880050035 0x8c037807b0106 0x187a002c04f0016 0x186c0a7861d08f2)) (q (w 0x1406781910047 0xac30f4005809e 0xd2018c71d0c2e 0x35c338800d0572) (w 0x17e430b8765016a 0x34c2ce80c906da 0x7c04d81010172 0x2c00b802d0c3a))) (q (q (w 0x14064836d0322 0x1cc4368400d803e 0xdb405a80590896 0x5e069859d0192) (w 0x5a016c6f900a5 0x186c30e802d0102 0x14080800b001a 0x42a006c019003e)) (q (w 0xff43d2401780e2 0x140c01383e901f6 0x2740048221047e 0x1fc05f810b03da) (w 0x3442d7858f0112 0x11cc23b80810136 0x33c23a801705be 0x11402040178202)))) (q (q (q (w 0x2fc03b809d0012 0x1400580170102 0x21bc30a400d801a 0x139407e80178c2e) (w 0x168c0c8801f0046 0x9e006800b01a6 0x1fa016c70500f5 0x9c08a80bf0036)) (q (w 0x2c002800d005a 0x64006800b0062 0x40408740058c32 0x6e00f8708801b) (w 0x162c16f800d07d1 0x131c20184050b96 0x11d423b86170c3e 0x1400f801b08e6))) (q (q (w 0x12006c6190016 0x1bec3bc401b838a 0x11a423682df08ee 0x39a00fc0d30b46) (w 0x93406c80f903f2 0x3fc00f819101ea 0x179402d80c90ad2 0xdc30d87650c26)) (q (w 0x14006801b0bf2 0x940c7802e8037 0x36c07f8520803f 0xf1c1e085750ad2) (w 0xd6406486130902 0x7c0b880c70056 0x186c30b861f0bca 0x6c00280f1006e))))) (q (q (q (q (w 0x6e30c800b001a 0xdc00d81c5072d 0x64403b401b800a 0x34c2d1861b002e) (w 0x7e006801b0016 0x18542f2805f0129 0x940d786130c2e 0x3241b68005003e)) (q (w 0x30a00fc01b0016 0x27c0dc85a7022e 0x16e417283c908ce 0x18042ff865310de) (w 0x164c2d1801f0c0a 0x1284005809b01a6 0x1394006801b000a 0x6dc2a48096800b))) (q (q (w 0x5c01f820301d6 0x186c30a861f098e 0x164c064836d0c2e 0x17e406985a30136) (w 0x3400d800b000a 0xd0a002c0190c32 0x12005c0750ee2 0x29c1534005810e)) (q (w 0x160148004801b 0x184a00bc1c1009d 0x7e002801b80c2 0x1842ee80490025) (w 0x11dc237861303ea 0x26c2d780c909a2 0x187400b80050bf2 0x70c3de40258032)))) (q (q (q (w 0x96012802789a2 0x7e0398019003d 0x15fc425813703fd 0x14840af8063098e) (w 0xa2414380a30c2e 0x184c045810d03ea 0xc9c30e80d30a9a 0x7c00c85f90036)) (q (w 0x1194034816702ea 0x8c0c88017000a 0x5e02780250322 0x8c416b80070071) (w 0x13c04186c90b92 0x5c24684d0800f 0x53c23b84d08037 0x74c0e68012803f))) (q (q (w 0x154c00784be804b 0x1bcc000817d0996 0x73c0628093002a 0x32c2de809b0ace) (w 0x118422b861b0336 0x1d94064802508aa 0xd0a000c0d30b3a 0x4c30a805906e6)) (q (w 0x115c15c800100d6 0x1742f2801f004a 0x167406487650c36 0x17e4000c00501a6) (w 0x5c003801b0c26 0x6440274007800a 0x2440108618801f 0x131c23286fd0c2e))))))) (q (q (q (q (q (q (w 0xd1c0a0401b8c3e 0x119422c844f096e 0x863a68380803f 0x7c06f82e10669) (w 0x8422f844d089e 0x1704068858302da 0x29430a80a90136 0x128406280b50036)) (q (w 0x344299861f098e 0x1cca00dc0d30a9a 0x13c0c8801b0f02 0x5c00380050b92) (w 0x208c30a401b8bf2 0x1f5401e8617066a 0x7e0b687ff08a2 0x7c052803b0109))) (q (q (w 0x23408984bf0712 0x7c43e985470aa2 0x2d400980a903de 0x3243098465018a) (w 0x153406885830a66 0x4e06585bd01a6 0x185c1a082df0209 0x3dc00fc7d106e6)) (q (w 0x4c02c806706ea 0x4ac2b385e501b6 0x187c30984c70136 0x5c002801b0bf2) (w 0xc4c057401b800e 0x46411a80e50836 0x5406e40218162 0x2d4008802102da)))) (q (q (q (w 0x172c0688533018a 0x23c06585bd097e 0x26c2e080d30b3a 0x8d441b80e48043) (w 0x53408c851f0c32 0x164033806306ea 0x12fc04780b10042 0x187c3b284c70c36)) (q (w 0x16742de85f90156 0x26c06980cb0b82 0x5c002801b0043 0xaa2003c019000e) (w 0x13940254017814e 0x75408287fe8037 0x1d6c144819105be 0x185c00d861f009e))) (q (q (w 0xdd439987d105ea 0x6ec339805900c6 0x187400b86130a5e 0x1c11984650bf2) (w 0x153404d85af0ace 0x1d3a00bc00501a6 0x6e0b280ed0482 0x3e00d800f0045)) (q (w 0xae41a388510211 0x17dc33880f303a6 0xae02c80d30b3a 0x1c0028017001d) (w 0x34c2a680a2801f 0x86c39980a2802f 0x13c0538191054e 0x1943e88616805b))))) (q (q (q (q (w 0x4c30c805906ea 0x1284119802d0052 0x34c2a685f908ca 0xa630f84c7000a) (w 0xdd4399801f1095 0x184c00981f100b2 0x131c01481ed001a 0x3c00382330c3e)) (q (w 0x4b2009c0050bf2 0x1ac402c83750f06 0x6440f684cf0146 0x1c2424682d709f6) (w 0x14069854d0026 0x1ffa009c00f000e 0x3140cd81930126 0x34c2a680170142))) (q (q (w 0x37200fc0cb0b7a 0xb7c15c846d004a 0x184c1b983410686 0xb402c83750e66) (w 0x15340648233003e 0x1d942fc80d30b46 0x5422b401f8c36 0x24c008851d0ffe)) (q (w 0x34429980c5016a 0x32c2de80d30b3a 0x73c09c84568023 0x7bc0f8801103a2) (w 0x7c0f6800d0c26 0x1d9430d802109ca 0x4c069859d0bf2 0x1c1198005001e)))) (q (q (q (w 0xb4c23140078032 0x179402c882b06e6 0x18542998131016a 0x142fc813f01a2) (w 0x5fc0b180070202 0xff41b88618801b 0x1d6c16f83e90e52 0x3e03982f50c2e)) (q (w 0x16430f86150bca 0x14cc2c78131016a 0x1c08080d1027e 0x362fc8005001a) (w 0x1ca41fe871f0c31 0xd0430b82df07d2 0xdcc05a80590b3e 0x1794299858f09ea))) (q (q (w 0x4fc095887d0c2a 0x142fc861f0c26 0x4600680070202 0x1641ba800f0e65) (w 0x187c30e86130376 0x4443e858f0bf2 0x340038101000a 0xd0c02c8016801b)) (q (w 0x7b415b86550f06 0xfbc18b8301075a 0x64427984ef05ae 0x1c2424680030d0e) (w 0x41c1544003800a 0x4643984d0801f 0x11dc237880d07b1 0x4f4007845b0022)))))) (q (q (q (q (w 0x124c00380030c3a 0x4bc025852e801f 0x179402c800f0c26 0x14cc2d78131016a) (w 0x4fc068809b0c2a 0x17e427284650202 0x34001861d000a 0x2f411e4003800e)) (q (w 0x7d4015400d81c6 0x1044161869c801f 0x16dc1a18341060a 0x18741b980010b8a) (w 0x186c3b28613001e 0x4fc30a81310bca 0x1c08080b500b2 0xc00280c906da))) (q (q (w 0x9c08540018bf2 0x14000800d0036 0x115a000c003000e 0x73c1d882df067e) (w 0x8c23c873d03a6 0x166c04d85af0c3a 0x1d9406685a10196 0x3630f80590c36)) (q (w 0x400683730015 0x2d42f2861500b2 0x1d942fc8131027e 0x324065836d0b36) (w 0x1400380030202 0x59401c40018032 0xe041804f0462 0x13a003c1110011)))) (q (w 0x1a001c0030086 0x5140a3801d0dca 0x38400140078002 0x40a28147000a) (w 0x807d000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h51 h55 h60 h61 h78 h80 h94 h95 h97 h107 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1200,Z2331,Z3971⟩,⟨Z342,Z1504,Z2762,Z342⟩,⟨Z618,(R Z1900 u97 97),(R u63 Z3266 63),Z618⟩,⟨(R u82 Z997 82),Z2057,Z3682,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1234,(R u78 Z2370 78),Z4050⟩,⟨(R Z401 u80 80),Z1630,Z2859,(R Z401 u80 80)⟩,⟨Z656,(R u98 Z1944 98),Z3328,Z656⟩,⟨(R Z1048 u17 17),(R u98 Z2145 98),Z3803,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R Z2482 u111 111) u128 128),Z4136⟩,⟨(R u65 Z452 65),(R u107 Z1777 107),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z452 65)⟩,⟨Z749,(R (R Z2008 u111 111) u119 119),Z3496,Z749⟩,⟨(R u82 Z1103 82),(R u60 Z2235 60),Z3858,(R u82 Z1103 82)⟩⟩,⟨⟨Z310,(R (R Z1444 u91 91) u124 124),(R u60 (R u51 Z2656 51) 60),Z310⟩,⟨(R u107 Z551 107),Z1854,(R u60 (R Z3094 u59 59) 60),(R u107 Z551 107)⟩,⟨(R u82 Z906 82),Z2034,Z3602,(R u82 Z906 82)⟩,⟨Z1161,Z2281,Z3895,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1213,Z2343,Z3980⟩,⟨Z346,Z1515,(R Z2778 u50 50),Z346⟩,⟨Z633,(R u34 Z1906 34),(R u63 (R u60 Z3270 60) 63),Z633⟩,⟨(R u82 Z1008 82),Z2064,Z3706,(R u82 Z1008 82)⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2376,Z4061⟩,⟨(R u1 Z417 1),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R Z2881 u55 55),(R u1 Z417 1)⟩,⟨Z663,Z1962,Z3341,Z663⟩,⟨Z1063,(R u98 Z2157 98),Z3816,Z1063⟩⟩,⟨⟨(R u65 Z238 65),Z1394,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4161⟩,⟨(R u78 Z497 78),(R u34 Z1802 34),(R u60 (R u57 Z2968 57) 60),(R u78 Z497 78)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2013,Z3525,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1126 u94 94),Z2241,Z3868,(R Z1126 u94 94)⟩⟩,⟨⟨Z318,Z1455,(R (R Z2722 u55 55) u61 61),Z318⟩,⟨Z594,Z1868,(R Z3199 u61 61),Z594⟩,⟨Z917,Z2042,Z3619,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2300 u61 61),Z3903,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,Z2361,(R (R Z4034 u27 27) u91 91)⟩,⟨Z380,(R u63 Z1562 63),Z2783,Z380⟩,⟨(R u78 Z645 78),(R u34 Z1917 34),(R u63 Z3274 63),(R u78 Z645 78)⟩,⟨Z1023,(R (R Z2086 u33 33) u43 43),Z3756,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1285 u81 81) u91 91) u121 121),(R u63 Z2396 63),Z4075⟩,⟨(R u1 Z426 1),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),(R u1 Z426 1)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z1982 u55 55),Z3464,(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R Z1070 u81 81),(R u107 Z2198 107),Z3827,(R Z1070 u81 81)⟩⟩,⟨⟨(R u78 Z287 78),(R u60 Z1412 60),(R u51 Z2610 51),(R u78 Z287 78)⟩,⟨Z513,(R u98 Z1827 98),(R (R (R Z3013 u114 114) u121 121) u124 124),Z513⟩,⟨Z785,Z2019,Z3553,Z785⟩,⟨Z1135,(R u107 Z2253 107),Z3877,Z1135⟩⟩,⟨⟨Z330,(R Z1471 u61 61),(R (R (R Z2747 u113 113) u119 119) u125 125),Z330⟩,⟨Z605,(R Z1877 u33 33),(R (R (R Z3226 u94 94) u125 125) u128 128),Z605⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2046,Z3637,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1187,Z2320,Z3919,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,(R u78 Z2365 78),(R (R Z4041 u27 27) u91 91)⟩,⟨Z389,(R u63 Z1573 63),Z2794,Z389⟩,⟨(R u78 Z650 78),(R u98 Z1937 98),Z3321,(R u78 Z650 78)⟩,⟨Z1038,Z2117,Z3763,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),Z2458,Z4109⟩,⟨(R u65 Z443 65),Z1746,(R u57 Z2922 57),(R u65 Z443 65)⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z1988,Z3489,(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u18 Z1083 18),(R u123 (R u107 Z2210 107) 123),Z3831,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1432,Z2647,Z300⟩,⟨(R u107 Z542 107),(R u98 Z1838 98),(R u60 Z3087 60),(R u107 Z542 107)⟩,⟨Z795,Z2026,Z3564,Z795⟩,⟨(R Z1154 u55 55),Z2262,Z3883,(R Z1154 u55 55)⟩⟩,⟨⟨Z335,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2755,Z335⟩,⟨(R Z613 u80 80),Z1892,(R u63 Z3236 63),(R Z613 u80 80)⟩,⟨(R u18 Z972 18),Z2053,Z3661,(R u18 Z972 18)⟩,⟨Z1196,(R (R Z2326 u111 111) u125 125),(R (R Z3964 u27 27) u91 91),Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,Z2332,Z3972⟩,⟨Z343,Z1507,Z2767,Z343⟩,⟨Z630,(R Z1901 u97 97),(R u63 Z3267 63),Z630⟩,⟨(R u82 Z998 82),Z2059,Z3686,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u78 Z2371 78),Z4053⟩,⟨(R Z404 u80 80),Z1631,Z2872,(R Z404 u80 80)⟩,⟨Z657,(R u98 Z1948 98),Z3335,Z657⟩,⟨Z1051,(R u98 Z2148 98),Z3806,Z1051⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),(R (R Z2483 u80 80) u111 111),Z4137⟩,⟨Z469,Z1779,(R (R (R u57 Z2938 57) u59 59) u61 61),Z469⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z2009 u111 111) u119 119),Z3498,(R (R Z772 u80 80) u111 111)⟩,⟨(R u82 Z1109 82),Z2236,Z3860,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,Z1447,(R (R (R Z2697 u114 114) u115 115) u124 124),Z314⟩,⟨(R u107 Z556 107),Z1860,(R u60 (R Z3096 u59 59) 60),(R u107 Z556 107)⟩,⟨(R u82 Z907 82),Z2039,Z3603,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),Z2285,Z3897,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1215,Z2356,(R (R Z4017 u27 27) u91 91)⟩,⟨Z350,(R Z1525 u14 14),(R Z2779 u50 50),Z350⟩,⟨Z634,(R u34 Z1910 34),(R u63 (R u60 Z3271 60) 63),Z634⟩,⟨(R u82 Z1009 82),(R u57 Z2070 57),Z3733,(R u82 Z1009 82)⟩⟩,⟨⟨Z172,(R u57 Z1254 57),(R u63 Z2385 63),Z4064⟩,⟨(R u1 Z420 1),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z2883 u55 55),(R u1 Z420 1)⟩,⟨(R u78 Z702 78),Z1965,Z3384,(R u78 Z702 78)⟩,⟨Z1064,(R u98 Z2158 98),Z3817,Z1064⟩⟩,⟨⟨(R u65 Z239 65),Z1406,(R u57 (R u51 Z2499 51) 57),Z4164⟩,⟨(R u78 Z498 78),(R u34 Z1810 34),(R u60 (R u57 Z2969 57) 60),(R u78 Z498 78)⟩,⟨(R (R Z776 u95 95) u111 111),Z2014,Z3538,(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,(R u60 Z2242 60),Z3873,Z1129⟩⟩,⟨⟨Z320,Z1464,(R (R Z2724 u55 55) u61 61),Z320⟩,⟨Z595,Z1872,(R Z3200 u61 61),Z595⟩,⟨(R u51 Z924 51),Z2043,Z3632,(R u51 Z924 51)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2302 u61 61),Z3906,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1222,(R u78 Z2362 78),(R (R Z4035 u27 27) u91 91)⟩,⟨Z383,(R u63 Z1563 63),Z2787,Z383⟩,⟨(R u78 Z646 78),(R u34 Z1922 34),Z3317,(R u78 Z646 78)⟩,⟨Z1027,(R u107 Z2091 107),Z3758,Z1027⟩⟩,⟨⟨(R Z193 u66 66),Z1288,(R u63 Z2398 63),Z4078⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),(R u65 Z437 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1983 u55 55),Z3465,(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1072 u81 81),(R u123 (R u107 Z2199 107) 123),Z3828,(R Z1072 u81 81)⟩⟩,⟨⟨(R u78 Z288 78),(R u60 Z1413 60),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u78 Z288 78)⟩,⟨Z517,(R u98 Z1828 98),(R (R (R Z3015 u114 114) u121 121) u124 124),Z517⟩,⟨Z786,Z2020,Z3559,Z786⟩,⟨Z1141,(R u107 Z2254 107),Z3880,Z1141⟩⟩,⟨⟨Z331,(R Z1473 u61 61),(R (R (R Z2748 u113 113) u119 119) u125 125),Z331⟩,⟨Z606,Z1880,(R (R (R Z3227 u94 94) u125 125) u128 128),Z606⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2047,Z3639,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1190,(R (R Z2323 u111 111) u125 125),(R (R Z3923 u27 27) u91 91),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1228,Z2367,(R (R Z4045 u27 27) u91 91)⟩,⟨Z391,Z1606,(R Z2802 u114 114),Z391⟩,⟨(R u78 Z651 78),(R u98 Z1938 98),Z3323,(R u78 Z651 78)⟩,⟨Z1039,(R u34 Z2122 34),Z3787,Z1039⟩⟩,⟨⟨(R u1 Z211 1),Z1311,Z2459,Z4110⟩,⟨(R u65 Z446 65),(R u51 Z1752 51),(R u57 Z2932 57),(R u65 Z446 65)⟩,⟨Z724,Z1997,Z3491,Z724⟩,⟨(R u18 Z1087 18),(R u123 (R u107 Z2216 107) 123),Z3835,(R u18 Z1087 18)⟩⟩,⟨⟨Z302,Z1437,(R u60 (R u51 Z2652 51) 60),Z302⟩,⟨Z543,(R u98 Z1839 98),(R u60 Z3091 60),Z543⟩,⟨Z796,Z2028,Z3582,Z796⟩,⟨(R Z1155 u55 55),Z2267,Z3884,(R Z1155 u55 55)⟩⟩,⟨⟨Z336,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2756,Z336⟩,⟨(R Z614 u80 80),Z1893,(R u63 Z3246 63),(R Z614 u80 80)⟩,⟨(R u18 Z981 18),Z2054,Z3663,(R u18 Z981 18)⟩,⟨Z1197,(R (R Z2328 u111 111) u125 125),Z3965,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1210,Z2337,Z3976⟩,⟨Z344,Z1509,Z2768,Z344⟩,⟨Z631,(R Z1903 u97 97),(R u63 Z3268 63),Z631⟩,⟨(R u82 Z1000 82),Z2060,Z3692,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1241,(R u78 Z2374 78),Z4056⟩,⟨(R Z405 u80 80),(R (R (R Z1653 u80 80) u94 94) u95 95),Z2875,(R Z405 u80 80)⟩,⟨Z658,(R u98 Z1949 98),Z3337,Z658⟩,⟨Z1053,(R u98 Z2151 98),Z3810,Z1053⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4140⟩,⟨(R u78 Z486 78),(R u107 Z1790 107),Z2965,(R u78 Z486 78)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3500,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u60 Z2239 60),Z3861,(R u82 Z1114 82)⟩⟩,⟨⟨Z315,Z1452,Z2700,Z315⟩,⟨Z565,Z1866,Z3177,Z565⟩,⟨(R u82 Z910 82),Z2040,Z3613,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2294,(R (R Z3901 u27 27) u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1216,Z2357,Z4022⟩,⟨Z351,(R Z1526 u14 14),Z2781,Z351⟩,⟨Z637,(R u34 Z1911 34),(R u63 Z3272 63),Z637⟩,⟨(R u82 Z1010 82),(R u57 Z2074 57),Z3735,(R u82 Z1010 82)⟩⟩,⟨⟨Z184,(R (R Z1256 u17 17) u27 27),(R u63 Z2390 63),Z4070⟩,⟨(R u1 Z421 1),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2884 u55 55),(R u1 Z421 1)⟩,⟨(R u78 Z704 78),Z1971,Z3385,(R u78 Z704 78)⟩,⟨Z1065,(R u98 Z2160 98),Z3823,Z1065⟩⟩,⟨⟨Z244,(R u60 Z1407 60),(R u51 Z2598 51),Z244⟩,⟨(R Z509 u66 66),(R u34 Z1811 34),(R u60 Z2981 60),(R Z509 u66 66)⟩,⟨Z782,Z2016,Z3540,Z782⟩,⟨Z1130,(R u60 Z2243 60),Z3874,Z1130⟩⟩,⟨⟨Z323,(R Z1469 u61 61),(R (R Z2726 u55 55) u61 61),Z323⟩,⟨Z599,(R Z1874 u33 33),(R Z3201 u61 61),Z599⟩,⟨(R u51 Z936 51),Z2044,Z3633,(R u51 Z936 51)⟩,⟨Z1182,Z2309,Z3909,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1223,Z2363,(R (R Z4038 u27 27) u91 91)⟩,⟨Z385,(R u63 Z1568 63),Z2788,Z385⟩,⟨(R u78 Z647 78),(R u98 Z1932 98),Z3318,(R u78 Z647 78)⟩,⟨Z1032,(R u107 Z2103 107),Z3760,Z1032⟩⟩,⟨⟨Z194,(R u18 Z1293 18),(R u63 Z2402 63),Z4104⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),(R u65 Z440 65)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z1984 u55 55),Z3467,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1074 u81 81),(R u123 (R u107 Z2204 107) 123),Z3829,(R Z1074 u81 81)⟩⟩,⟨⟨(R u78 Z293 78),(R u60 Z1414 60),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u78 Z293 78)⟩,⟨(R (R Z536 u27 27) u43 43),(R u98 Z1836 98),(R u60 Z3085 60),(R (R Z536 u27 27) u43 43)⟩,⟨Z787,Z2021,Z3560,Z787⟩,⟨(R Z1151 u55 55),(R u107 Z2256 107),Z3881,(R Z1151 u55 55)⟩⟩,⟨⟨Z333,Z1490,(R (R (R Z2752 u113 113) u119 119) u125 125),Z333⟩,⟨Z607,Z1881,(R (R Z3228 u94 94) u125 125),Z607⟩,⟨Z970,Z2051,Z3641,Z970⟩,⟨Z1191,(R Z2324 u111 111),Z3931,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1230,(R u78 Z2368 78),(R (R Z4046 u27 27) u91 91)⟩,⟨Z395,Z1617,(R Z2804 u114 114),Z395⟩,⟨(R u78 Z653 78),(R u98 Z1942 98),Z3325,(R u78 Z653 78)⟩,⟨Z1043,(R u34 Z2125 34),Z3789,Z1043⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2460,Z4124⟩,⟨(R u65 Z449 65),(R u51 Z1765 51),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z449 65)⟩,⟨Z747,(R (R Z2005 u111 111) u119 119),Z3493,Z747⟩,⟨(R u18 Z1089 18),(R (R u107 Z2218 107) u111 111),Z3837,(R u18 Z1089 18)⟩⟩,⟨⟨Z308,(R (R Z1442 u91 91) u124 124),(R u51 Z2654 51),Z308⟩,⟨(R u107 Z545 107),(R u98 Z1840 98),(R u60 (R Z3092 u59 59) 60),(R u107 Z545 107)⟩,⟨Z797,Z2029,Z3591,Z797⟩,⟨Z1156,(R Z2275 u124 124),Z3885,Z1156⟩⟩,⟨⟨Z340,Z1501,Z2757,Z340⟩,⟨(R Z616 u80 80),Z1894,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z616 u80 80)⟩,⟨(R u18 Z983 18),Z2055,Z3665,(R u18 Z983 18)⟩,⟨Z1198,Z2329,Z3966,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1212,Z2341,Z3977⟩,⟨Z345,Z1513,(R Z2776 u50 50),Z345⟩,⟨Z632,Z1905,(R u63 (R u60 Z3269 60) 63),Z632⟩,⟨(R u82 Z1007 82),Z2063,Z3703,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R u78 Z2375 78),Z4060⟩,⟨Z406,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2880 u55 55),Z406⟩,⟨Z659,Z1958,Z3339,Z659⟩,⟨Z1058,(R u98 Z2154 98),Z3813,Z1058⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4158⟩,⟨(R u78 Z491 78),(R u34 Z1801 34),(R u60 (R u57 Z2966 57) 60),(R u78 Z491 78)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2011,Z3517,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u60 Z2240 60),Z3866,(R u82 Z1115 82)⟩⟩,⟨⟨Z317,Z1453,(R (R Z2721 u55 55) u61 61),Z317⟩,⟨Z593,Z1867,(R Z3198 u61 61),Z593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2041,Z3614,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2299 u61 61),Z3902,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,(R u78 Z2359 78),Z4024⟩,⟨Z353,(R u63 Z1557 63),Z2782,Z353⟩,⟨Z638,(R u34 Z1916 34),(R u63 Z3273 63),Z638⟩,⟨(R u82 Z1011 82),(R u57 Z2083 57),Z3739,(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1267,(R u63 Z2392 63),Z4074⟩,⟨(R u1 Z424 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2901,(R u1 Z424 1)⟩,⟨(R u78 Z715 78),(R Z1979 u55 55),Z3424,(R u78 Z715 78)⟩,⟨Z1069,(R u98 Z2161 98),Z3826,Z1069⟩⟩,⟨⟨(R u78 Z275 78),(R u60 Z1410 60),(R u51 Z2604 51),(R u78 Z275 78)⟩,⟨Z512,(R u98 Z1826 98),Z3010,Z512⟩,⟨Z784,Z2017,Z3543,Z784⟩,⟨Z1132,(R u107 Z2250 107),Z3875,Z1132⟩⟩,⟨⟨Z328,(R Z1470 u61 61),Z2736,Z328⟩,⟨Z601,(R Z1875 u33 33),(R (R (R Z3225 u94 94) u125 125) u128 128),Z601⟩,⟨(R (R Z938 u17 17) u27 27),Z2045,Z3635,(R (R Z938 u17 17) u27 27)⟩,⟨Z1184,Z2311,Z3914,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1225,(R u78 Z2364 78),(R (R Z4040 u27 27) u91 91)⟩,⟨Z386,(R u63 Z1569 63),Z2793,Z386⟩,⟨(R u78 Z648 78),(R u98 Z1936 98),Z3319,(R u78 Z648 78)⟩,⟨Z1037,(R (R Z2115 u97 97) u121 121),Z3762,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),Z2456,Z4105⟩,⟨(R u65 Z441 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),(R u65 Z441 65)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1985,Z3488,(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u18 Z1081 18),(R u123 (R u107 Z2206 107) 123),Z3830,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1415 u27 27),(R (R (R u51 Z2620 51) u55 55) u59 59),(R Z296 u66 66)⟩,⟨Z539,(R u98 Z1837 98),(R u60 Z3086 60),Z539⟩,⟨Z794,Z2025,Z3561,Z794⟩,⟨(R Z1153 u55 55),(R u107 Z2258 107),Z3882,(R Z1153 u55 55)⟩⟩,⟨⟨Z334,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2753,Z334⟩,⟨(R Z612 u80 80),Z1886,(R (R Z3229 u94 94) u128 128),(R Z612 u80 80)⟩,⟨(R u18 Z971 18),Z2052,Z3644,(R u18 Z971 18)⟩,⟨Z1192,(R (R Z2325 u111 111) u125 125),Z3963,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1231,Z2369,(R (R Z4049 u27 27) u91 91)⟩,⟨(R Z400 u80 80),Z1629,(R Z2805 u114 114),(R Z400 u80 80)⟩,⟨(R u78 Z654 78),(R u98 Z1943 98),Z3327,(R u78 Z654 78)⟩,⟨(R Z1044 u17 17),(R u34 Z2128 34),Z3801,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2472,Z4129⟩,⟨(R u65 Z450 65),(R (R Z1768 u33 33) u43 43),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z450 65)⟩,⟨Z748,(R Z2006 u111 111),Z3495,Z748⟩,⟨(R u18 Z1094 18),Z2223,Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨Z309,(R (R Z1443 u91 91) u124 124),(R u60 (R u51 Z2655 51) 60),Z309⟩,⟨(R u107 Z547 107),Z1852,(R u60 (R Z3093 u59 59) 60),(R u107 Z547 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2031,Z3596,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1158,Z2276,Z3886,Z1158⟩⟩,⟨⟨Z341,Z1502,Z2761,Z341⟩,⟨(R Z617 u80 80),Z1898,(R u63 (R u60 Z3265 60) 63),(R Z617 u80 80)⟩,⟨(R u18 Z985 18),Z2056,Z3670,(R u18 Z985 18)⟩,⟨Z1199,Z2330,Z3969,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
