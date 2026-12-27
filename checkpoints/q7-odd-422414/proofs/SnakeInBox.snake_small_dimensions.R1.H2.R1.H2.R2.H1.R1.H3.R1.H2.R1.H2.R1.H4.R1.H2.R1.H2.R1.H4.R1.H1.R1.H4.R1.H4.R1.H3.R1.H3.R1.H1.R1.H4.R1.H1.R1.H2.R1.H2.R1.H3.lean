import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2563737 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 103916332548268) (lf 3309923) (lf 1161964990027153414)) (node (lf 6789122479188201341064) (lf 114363102478534) (lf 1982499) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 123709622509721) (lf 16644784248) (lf 127005875364007)) (node (lf 1378130076700524562) (lf 127558852821158) (lf 1378130076700524562) (lf 1378130076700524562))) (node (node (lf 1663147) (lf 1876173) (lf 16241524752) (lf 1663147)) (node (lf 8117414157133615939724) (lf 1008921229322190992) (lf 113261912113206) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 1810525) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16443187381) (lf 130307833233612) (lf 16443187381) (lf 16443187381))) (node (node (lf 13892968591) (lf 13490512009) (lf 136349643374616) (lf 13892968591)) (node (lf 53328528793617) (lf 14295916693) (lf 1917114) (lf 53328528793617)) (node (lf 11879686315) (lf 1843297) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 66528238960696) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 30238650343447) (lf 5436448843) (lf 548894) (lf 30238650343447)) (node (lf 417827) (lf 118761685926038) (lf 15705161806) (lf 417827)) (node (lf 792729753094504590) (lf 133056343867619) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136901614182553) (lf 3293455) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 92919001391241) (lf 4026990640) (lf 3187075) (lf 92919001391241)) (node (lf 7969822190145161576584) (lf 1712209) (lf 113261375242286) (lf 7969822190145161576584)) (node (lf 1384489) (lf 123709622493337) (lf 16242180192) (lf 1384489)) (node (lf 133603213631667) (lf 8121032807) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112710479126669) (lf 56630687948871) (lf 95667712540696) (lf 112710479126669)) (node (lf 17594266632214) (lf 1522262859110170642) (lf 12214640694) (lf 17594266632214)) (node (lf 11745468587) (lf 123709890978005) (lf 11745468587) (lf 11745468587)) (node (lf 1499191) (lf 134706483716275) (lf 1499191) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 14564270217) (lf 12483526684) (lf 7674566190327676371080)) (node (lf 2214830097) (lf 14832803989) (lf 1785923) (lf 2214830097)) (node (lf 15906250925) (lf 53332488618016) (lf 15906250925) (lf 15906250925)) (node (lf 3825655833) (lf 16712114361) (lf 3825655833) (lf 3825655833))) (node (node (lf 47830836371463) (lf 15906480331) (lf 15033171998) (lf 47830836371463)) (node (lf 1482921) (lf 53332287348821) (lf 123159664394326) (lf 1482921)) (node (lf 1450033) (lf 1908965) (lf 1450033) (lf 1450033)) (node (lf 103916399583387) (lf 3326251) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 109962438312073) (lf 581699) (lf 95667175669776) (lf 109962438312073)) (node (lf 14698127515) (lf 123709085573325) (lf 11677769774) (lf 14698127515)) (node (lf 11342766217) (lf 8265118743802991411352) (lf 1982693) (lf 11342766217)) (node (lf 4094107701) (lf 1049465172316979368) (lf 4094107701) (lf 4094107701))) (node (node (lf 43433863553039) (lf 127008023109831) (lf 113259898847256) (lf 43433863553039)) (node (lf 1318945) (lf 133605361377491) (lf 136351656640566) (lf 1318945)) (node (lf 15772000427) (lf 121510733389981) (lf 15772000427) (lf 15772000427)) (node (lf 30239925518358) (lf 134156727763122) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 1812127763) (lf 129206509478091) (lf 14631010332) (lf 1812127763)) (node (lf 6509830161) (lf 48384350765078) (lf 1916995) (lf 6509830161)) (node (lf 26391433527334) (lf 15101304993) (lf 26391433527334) (lf 26391433527334)) (node (lf 8120639529) (lf 958525) (lf 8120639529) (lf 8120639529))) (node (node (lf 14362542231) (lf 15906480269) (lf 1982494) (lf 14362542231)) (node (lf 1876149) (lf 53332287348761) (lf 15705227350) (lf 1876149)) (node (lf 401425) (lf 57181517660230) (lf 401425) (lf 401425)) (node (lf 103366643761306) (lf 3227973) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1400975) (lf 11953940565911115726914) (lf 117657408552976) (lf 1400975)) (node (lf 121508719763613) (lf 123709085573265) (lf 16241770542) (lf 121508719763613)) (node (lf 15637815465) (lf 120960977617050) (lf 1982698) (lf 15637815465)) (node (lf 12148170901) (lf 129758144512202) (lf 12148170901) (lf 12148170901))) (node (node (lf 9961448981879765196806) (lf 1646665) (lf 15369175064) (lf 9961448981879765196806)) (node (lf 53328528793629) (lf 6241853525) (lf 1786042) (lf 53328528793629)) (node (lf 15772115115) (lf 1008927827197329564) (lf 15772115115) (lf 15772115115)) (node (lf 100617327796375) (lf 136905641320629) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 117108525703317) (lf 14698537163) (lf 136349911810076) (lf 117108525703317)) (node (lf 123705863905425) (lf 119311441748119) (lf 14631419982) (lf 123705863905425)) (node (lf 97318524477583) (lf 13060754226330580041762) (lf 97318524477583) (lf 97318524477583)) (node (lf 101717107875993) (lf 3227907) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 119307280507029) (lf 43985767317518) (lf 1523747) (lf 119307280507029)) (node (lf 56628540203047) (lf 136903762043093) (lf 1876186) (lf 56628540203047)) (node (lf 97318457409680) (lf 128108608643271) (lf 97318457409680) (lf 97318457409680)) (node (lf 499757) (lf 3244363) (lf 499757) (lf 499757))))) (node (node (node (node (lf 1543626759) (lf 103915929829532) (lf 3342691) (lf 1543626759)) (node (lf 7969714099905612644488) (lf 114363102478478) (lf 100067235512366) (lf 7969714099905612644488)) (node (lf 100067236446375) (lf 136903762043081) (lf 15033213024) (lf 100067236446375)) (node (lf 102816619602099) (lf 127558852591782) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 909820593553129612) (lf 1876181) (lf 136349106503696) (lf 909820593553129612)) (node (lf 8117414155484147122316) (lf 1008921229322158224) (lf 117659958689846) (lf 8117414155484147122316)) (node (lf 1400875) (lf 6510321749) (lf 1400875) (lf 1400875)) (node (lf 12685058197) (lf 130307833233580) (lf 12685058197) (lf 12685058197))) (node (node (lf 113261375783055) (lf 14564335817) (lf 10469228572) (lf 113261375783055)) (node (lf 6509830175) (lf 14832836821) (lf 1982650) (lf 6509830175)) (node (lf 12684992683) (lf 53332555800657) (lf 12684992683) (lf 12684992683)) (node (lf 1515577) (lf 66527433523256) (lf 1515577) (lf 1515577))) (node (node (lf 47830836387863) (lf 6241755211) (lf 13825064990) (lf 47830836387863)) (node (lf 811043) (lf 118761685827734) (lf 16242032718) (lf 811043)) (node (lf 96768768688270) (lf 133056612303075) (lf 96768768688270) (lf 96768768688270)) (node (lf 1116994424628740264) (lf 3178789) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 110511187435657) (lf 4026990624) (lf 83572547584016) (lf 110511187435657)) (node (lf 7969822190145161560200) (lf 6510223439) (lf 117659421818926) (lf 7969822190145161560200)) (node (lf 3825541159) (lf 136903762026649) (lf 136354475212896) (lf 3825541159)) (node (lf 102266796671155) (lf 136904835915977) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 1171471) (lf 118211393167559) (lf 100065759117336) (lf 1171471)) (node (lf 17594266632206) (lf 120410953392339) (lf 15369420854) (lf 17594266632206)) (node (lf 129204361732267) (lf 123709890977997) (lf 129204361732267) (lf 129204361732267)) (node (lf 30790016974886) (lf 133605898215603) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 7674638247921714299016) (lf 15638012041) (lf 10469531676) (lf 7674638247921714299016)) (node (lf 6509830173) (lf 16443416725) (lf 15033172035) (lf 6509830173)) (node (lf 15906349229) (lf 53332220182560) (lf 15906349229) (lf 15906349229)) (node (lf 8120639543) (lf 16712016089) (lf 8120639543) (lf 8120639543))) (node (node (lf 47832447049751) (lf 14832771277) (lf 1875998) (lf 47832447049751)) (node (lf 1876137) (lf 66526426882133) (lf 14362124374) (lf 1876137)) (node (lf 3288719377) (lf 1941733) (lf 3288719377) (lf 3288719377)) (node (lf 102816351084699) (lf 3309875) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1171597) (lf 614467) (lf 100065222246416) (lf 1171597)) (node (lf 120409073885339) (lf 114912858316945) (lf 15369355310) (lf 120409073885339)) (node (lf 15637749927) (lf 121510733439179) (lf 16644874360) (lf 15637749927)) (node (lf 7852236853) (lf 1117020815994978472) (lf 7852236853) (lf 7852236853))) (node (node (lf 25840603750407) (lf 117661570236615) (lf 117657945423896) (lf 25840603750407)) (node (lf 18144022470681) (lf 119861130461395) (lf 1523779) (lf 18144022470681)) (node (lf 12550791339) (lf 123709890928797) (lf 12550791339) (lf 12550791339)) (node (lf 101717107957927) (lf 133605831098546) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5570224147) (lf 129207314784459) (lf 123155772080156) (lf 5570224147)) (node (lf 88521223381137) (lf 48384350666774) (lf 1982531) (lf 88521223381137)) (node (lf 26391433527310) (lf 15101272273) (lf 26391433527310) (lf 26391433527310)) (node (lf 8120639513) (lf 2040033) (lf 8120639513) (lf 8120639513))) (node (node (lf 14362787991) (lf 8707854109071898132620) (lf 16643981342) (lf 14362787991)) (node (lf 125356406571176) (lf 66526426882121) (lf 16242098262) (lf 125356406571176)) (node (lf 97318524526737) (lf 57181517660198) (lf 97318524526737) (lf 97318524526737)) (node (lf 102816283967642) (lf 3260741) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1663119) (lf 1679561) (lf 14630912016) (lf 1663119)) (node (lf 121508719730837) (lf 123709085556881) (lf 136351119769646) (lf 121508719730837)) (node (lf 12416524425) (lf 120960977551514) (lf 16644915320) (lf 12416524425)) (node (lf 16443154611) (lf 129758144512170) (lf 16443154611) (lf 16443154611))) (node (node (lf 11745239183) (lf 14027399367) (lf 126454038577176) (lf 11745239183)) (node (lf 18144022437905) (lf 14564368595) (lf 15033909344) (lf 18144022437905)) (node (lf 1053944579064430763) (lf 1008927827197264028) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 101167352135846) (lf 1103514964915290292) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 116560313385109) (lf 15772278987) (lf 11677319198) (lf 116560313385109)) (node (lf 123156108116120) (lf 119311441649815) (lf 123159127523406) (lf 123156108116120)) (node (lf 96218744414351) (lf 1594329250314862626) (lf 96218744414351) (lf 96218744414351)) (node (lf 136901614297257) (lf 3293443) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 88520954929289) (lf 43985767284750) (lf 548899) (lf 88520954929289)) (node (lf 100617059377319) (lf 119311441764505) (lf 15436824678) (lf 100617059377319)) (node (lf 97318457376912) (lf 128108608413863) (lf 97318457376912) (lf 97318457376912)) (node (lf 499741) (lf 3277139) (lf 499741) (lf 499741))))) (node (node (node (node (lf 2617368583) (lf 4094107681) (lf 3285391) (lf 2617368583)) (node (lf 7969822190145161576596) (lf 114363102445710) (lf 12483674158) (lf 7969822190145161576596)) (node (lf 126455515512999) (lf 119311441666201) (lf 126458870415456) (lf 126455515512999)) (node (lf 133602945179827) (lf 127008761233574) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10537279629) (lf 125358554317000) (lf 85772107743256) (lf 10537279629)) (node (lf 8117414157133615890572) (lf 1008921229187940496) (lf 14631223350) (lf 8117414157133615890572)) (node (lf 163830185680930) (lf 6510321741) (lf 163830185680930) (lf 163830185680930)) (node (lf 16443220149) (lf 130307430383788) (lf 16443220149) (lf 16443220149))) (node (node (lf 114908697043081) (lf 15638077641) (lf 95667980976156) (lf 114908697043081)) (node (lf 18143888220177) (lf 16443449557) (lf 16644522104) (lf 18143888220177)) (node (lf 15906218155) (lf 53332488683600) (lf 15906218155) (lf 15906218155)) (node (lf 3825655861) (lf 16712114409) (lf 3825655861) (lf 3825655861))) (node (node (lf 47832447000599) (lf 14027432139) (lf 14362001438) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 118211594469526) (lf 136353267253326) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 827491) (lf 96768768655502) (lf 96768768655502)) (node (lf 103916399648939) (lf 3326245) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 110512261243017) (lf 4026925088) (lf 85771570872336) (lf 110512261243017)) (node (lf 1269787) (lf 5436465169) (lf 14631157806) (lf 1269787)) (node (lf 11879653543) (lf 123709622395033) (lf 1917157) (lf 11879653543)) (node (lf 133053122248883) (lf 136904835915945) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 25840603766799) (lf 127007486189767) (lf 12483493912) (lf 25840603766799)) (node (lf 17594266599438) (lf 133605092925651) (lf 126456051843126) (lf 17594266599438)) (node (lf 12550774955) (lf 123709890977949) (lf 12550774955) (lf 12550774955)) (node (lf 30790016974870) (lf 134156727894226) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 7674638256168252850316) (lf 1663051) (lf 113260167282716) (lf 7674638256168252850316)) (node (lf 2214797329) (lf 1761367) (lf 827459) (lf 2214797329)) (node (lf 15906218125) (lf 15101305049) (lf 15906218125) (lf 15906218125)) (node (lf 66524279136281) (lf 16712016057) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 118209782161559) (lf 15906513101) (lf 15435874334) (lf 118209782161559)) (node (lf 1482925) (lf 53332287348809) (lf 15369683030) (lf 1482925)) (node (lf 401455) (lf 2007269) (lf 401455) (lf 401455)) (node (lf 103366643826858) (lf 3350935) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1400973) (lf 680003) (lf 12483428368) (lf 1400973)) (node (lf 14698373275) (lf 123709085573321) (lf 126455514972206) (lf 14698373275)) (node (lf 12416589993) (lf 121510733439131) (lf 15705358438) (lf 12416589993)) (node (lf 12416622771) (lf 130307900137643) (lf 12416622771) (lf 12416622771))) (node (node (lf 43433863536647) (lf 126457663258823) (lf 14630977560) (lf 43433863536647)) (node (lf 18144022470673) (lf 133055269994707) (lf 13825949774) (lf 18144022470673)) (node (lf 129205167055019) (lf 123709890863261) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107957911) (lf 2007157) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 3422773267) (lf 15772262603) (lf 15704752156) (lf 3422773267)) (node (lf 123705863938201) (lf 47834259308566) (lf 16643981379) (lf 123705863938201)) (node (lf 26391433494542) (lf 1013430876934635680) (lf 26391433494542) (lf 26391433494542)) (node (lf 101717107974297) (lf 2031840) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 48930482233367) (lf 1695823) (lf 11677319203) (lf 48930482233367)) (node (lf 1368103) (lf 66526426882073) (lf 136353804124246) (lf 1368103)) (node (lf 97318524493969) (lf 57181517430822) (lf 97318524493969) (lf 97318524493969)) (node (lf 1548349) (lf 3293509) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1400987) (lf 1745097) (lf 123154966773776) (lf 1400987)) (node (lf 6936696433977169445004) (lf 123709085524113) (lf 12483739702) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 990912328639266970) (lf 15637881001) (lf 15637881001)) (node (lf 12685090997) (lf 129758144315562) (lf 12685090997) (lf 12685090997))) (node (node (lf 13892722831) (lf 14564270279) (lf 15704719384) (lf 13892722831)) (node (lf 2214846489) (lf 14832804051) (lf 1876154) (lf 2214846489)) (node (lf 1417261) (lf 995415378645057692) (lf 1417261) (lf 1417261)) (node (lf 101167352135830) (lf 1117027413064843444) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 116560313417877) (lf 15772377291) (lf 12214255646) (lf 116560313417877)) (node (lf 123156108116112) (lf 118211661586583) (lf 15369617486) (lf 123156108116112)) (node (lf 792729753094504590) (lf 133606435250403) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136901614297241) (lf 3326211) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 119307280490633) (lf 43435675926542) (lf 14362001443) (lf 119307280490633)) (node (lf 127005338443943) (lf 123709622509769) (lf 1917146) (lf 127005338443943)) (node (lf 97318323159184) (lf 127008828350631) (lf 97318323159184) (lf 97318323159184)) (node (lf 103916399665309) (lf 3342675) (lf 103916399665309) (lf 103916399665309))))) (node (node (node (node (lf 2617434119) (lf 3825606689) (lf 3252619) (lf 2617434119)) (node (lf 7969822186296669536392) (lf 113813011087502) (lf 11677491246) (lf 7969822186296669536392)) (node (lf 126456052383911) (lf 136903762043033) (lf 15705309280) (lf 126456052383911)) (node (lf 133603213615283) (lf 1908841) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 13758603405) (lf 1630279) (lf 10200793112) (lf 13758603405)) (node (lf 17044242358287) (lf 1728595) (lf 123157516910646) (lf 17044242358287)) (node (lf 102816082665643) (lf 6510321693) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443154581) (lf 134706483716307) (lf 16443154581) (lf 16443154581))) (node (node (lf 6493974569610265067656) (lf 15638143177) (lf 100066027552796) (lf 6493974569610265067656)) (node (lf 2214830105) (lf 16443482325) (lf 13825065027) (lf 2214830105)) (node (lf 12685025453) (lf 53332488683552) (lf 12685025453) (lf 12685025453)) (node (lf 3825655849) (lf 16712114393) (lf 3825655849) (lf 3825655849))) (node (node (lf 47832446984211) (lf 14832738507) (lf 1785886) (lf 47832446984211)) (node (lf 1417385) (lf 1777753) (lf 14631485526) (lf 1417385)) (node (lf 96218677297294) (lf 1876195) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399648923) (lf 3162411) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 109962438246537) (lf 3758489632) (lf 9663922192) (lf 109962438246537)) (node (lf 12550643867) (lf 6510223377) (lf 123156980039726) (lf 12550643867)) (node (lf 12416524455) (lf 136903761928345) (lf 1982565) (lf 12416524455)) (node (lf 3825639475) (lf 136904835670185) (lf 3825639475) (lf 3825639475))) (node (node (lf 43432789811215) (lf 127008023060679) (lf 10201096216) (lf 43432789811215)) (node (lf 17044175241230) (lf 133605361361107) (lf 15704965174) (lf 17044175241230)) (node (lf 129205167038635) (lf 121510733455517) (lf 129205167038635) (lf 129205167038635)) (node (lf 30790016876566) (lf 134156727894194) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 7674638256168252833928) (lf 181424519471170) (lf 117658213859356) (lf 7674638256168252833928)) (node (lf 6509830169) (lf 48384350765126) (lf 15435874371) (lf 6509830169)) (node (lf 26941189316623) (lf 15101305041) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120639541) (lf 1121530463204868280) (lf 8120639541) (lf 8120639541))) (node (node (lf 12215058583) (lf 15906611405) (lf 1916958) (lf 12215058583)) (node (lf 1876141) (lf 66526963769431) (lf 126458199326806) (lf 1876141)) (node (lf 3288719377) (lf 1892455) (lf 3288719377) (lf 3288719377)) (node (lf 103366643826842) (lf 3178821) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1269903) (lf 811075) (lf 113259361976336) (lf 1269903)) (node (lf 121508719730843) (lf 114912858284177) (lf 15704899630) (lf 121508719730843)) (node (lf 11879653513) (lf 120960977617098) (lf 136354877866086) (lf 11879653513)) (node (lf 12685058227) (lf 129207851638955) (lf 12685058227) (lf 12685058227))) (node (node (lf 43433863667727) (lf 126458200129735) (lf 123155503644696) (lf 43433863667727)) (node (lf 2214846493) (lf 133055538430163) (lf 14362820694) (lf 2214846493)) (node (lf 15772016811) (lf 1008927827197329612) (lf 15772016811) (lf 15772016811)) (node (lf 101717107859607) (lf 136905641320661) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 99516339658901) (lf 129207314800843) (lf 16241623068) (lf 99516339658901)) (node (lf 123705863938193) (lf 119311441748167) (lf 117661569302606) (lf 123705863938193)) (node (lf 25841342136334) (lf 1859683) (lf 25841342136334) (lf 25841342136334)) (node (lf 136901614297269) (lf 3162371) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 101715094462613) (lf 43985767317574) (lf 12214255651) (lf 101715094462613)) (node (lf 30239724216359) (lf 123709622509781) (lf 15034171488) (lf 30239724216359)) (node (lf 97318457409704) (lf 56631426072614) (lf 97318457409704) (lf 97318457409704)) (node (lf 499765) (lf 3162443) (lf 499765) (lf 499765)))) (node (node (node (lf 1663131) (lf 1745101) (lf 126453501706256) (lf 1663131)) (node (lf 8117288054694580748428) (lf 1008921229322191048) (lf 12214362166) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 120410617757850) (lf 15637749897) (lf 15637749897)) (node (lf 12416622741) (lf 129207784521898) (lf 12416622741) (lf 12416622741))) (node (node (lf 113811198713999) (lf 15638012103) (lf 16241590296) (lf 113811198713999)) (node (lf 2214846481) (lf 16443416787) (lf 15436562534) (lf 2214846481)) (node (lf 4094009387) (lf 1008927826794610844) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 2039929) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1237015) (lf 1679437) (lf 1523742) (lf 1237015)) (node (lf 352291) (lf 118761685926086) (lf 126457662455886) (lf 352291)) (node (lf 96768768688294) (lf 128658297356515) (lf 96768768688294) (lf 96768768688294)) (node (lf 136901614280857) (lf 3350935) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 119309428007061) (lf 114912858267791) (lf 15033172003) (lf 119309428007061)) (node (lf 127005875314855) (lf 136904298930391) (lf 1982682) (lf 127005875314855)) (node (lf 1466419) (lf 127558852821190) (lf 1466419) (lf 1466419)) (node (lf 103916399599773) (lf 3318163) (lf 103916399599773) (lf 103916399599773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104228ec2b105bd 0x9da28fc17102da 0x90c11245218516 0xa1c11d82828a47) (w 0x149e07c83768a4b 0xa0a294c0190505 0xd741bf452b8526 0xc1618282248a5b)) (q (w 0x6aa297c1d3041d 0x95c18b41ab8396 0x14ce08983928a63 0x148a29ac2b1062d) (w 0xa5c112453784ca 0x149411b45398526 0x4d40b3453b850e 0x14fe07c81508a7b))) (q (q (w 0x7b22a0c12302a1 0x5b410745438312 0xa1c00b831a8a8b 0x2fc20e454784b2) (w 0x6841de45498186 0x152e0b681508343 0x153611d824305c5 0xf0a2a7c38906e9)) (q (w 0x6c1ce45518712 0x4041c0455382c6 0x155e187808a8aab 0x156604780910971) (w 0x156e19582950449 0x892182c2fb0609 0x72c27a42918522 0x4040e0455d8946)))) (q (q (q (w 0x129c0e5850a8abf 0x13b627680f28a17 0xf921f7c3ef0431 0x59a1efc0e507be) (w 0x5c0b343e58082 0x49c0f881ed0366 0x158612c831a8367 0x7b22b1c36d075d)) (q (w 0x57a2b2c1ef003a 0x4d41ce4567826a 0x15ae1ae839a8ad3 0x68c164809b00b9) (w 0xa1400d82808adb 0x15c608081668adf 0xeb22b9c1fb0889 0xd8a2bac36706da))) (q (q (w 0x126a2bbc01f073a 0xe722bcc48b05de 0xe922bdc1430296 0xa922bec36b04da) (w 0x82a2bfc21d043e 0xa9c18f458183f6 0x640234583849a 0x3b40f14585802a)) (q (w 0x3e427d458781ce 0x5fc0f64589894a 0x6540ce81ee8b17 0xf8c20483d68b1b) (w 0x6ba1ebc0e50002 0xaf419f41cd839a 0x16460b4820c8b1f 0x164e0e481cb0881))))) (q (q (q (q (w 0x7ca2cac1cb0905 0xd9c1b045978042 0x7400f839e86c3 0x166e12b82868b33) (w 0x167600c801b073d 0x83a2cfc0f902a9 0x1840d645a18396 0x50c0a381628b47)) (q (w 0x169e08681628b4b 0xfda2d4c1f50419 0xca42ad43f78812 0x16ae12b831e8ab7) (w 0xb8a2d6c3b50781 0x16c617e85af8456 0xa1a2d9c2b1063d 0xcac18d45b58462))) (q (q (w 0x16e600b82828b6f 0xc5a2ddc32b0449 0xb0c11245bd8656 0x9ac2a682e10b7f) (w 0x170611582808a9b 0x8922e1c23d05c1 0xc622e2c2f705fa 0xca42dd45c784ce)) (q (w 0x5ec07381788b93 0x5ee00f831882f3 0x173615885cb862e 0x412148c2950521) (w 0x6941de4295821e 0x17461ab83ae8b9f 0x5522e9c1890381 0x6240f945d582de)))) (q (q (q (w 0x17660d282028baf 0x8ca1afc36706bd 0x87c19d45db847a 0xac417043398672) (w 0x177616383ac8677 0xa022efc2af0632 0x122414885e184ae 0x124c1ae84950452)) (q (w 0x170c17245e3844e 0x120c01684128b87 0x171e2e3831e8bcb 0x8922f3c1890765) (w 0x7b2184c30d0612 0x2aa2f4c19b034a 0x2d421245eb805e 0x4402740b58816))) (q (q (w 0x17b611882e48023 0x16e22d3c5a702cd 0x6241d745b9803e 0x1264158848c8bdf) (w 0x17ce01780ac8be3 0xdc22fac1f503e1 0x17de1ff840106b6 0x2a22fcc06b05a5)) (q (w 0x4e42eb45fb80d6 0x17fe08681048bfb 0x116a300c327068d 0xe241b845f98bf2) (w 0xdc2302c4950c07 0x254242460786ae 0x182e246831f0c13 0x183616f825b0469)))))) (q (q (q (q (q (w 0x182e305825d0919 0xb7a307c2290c05 0x8dc1404611846a 0xa3c06083488c27) (w 0x6ea060c45b0822 0x3a40824615820a 0x8a416746178376 0xc9c05c83488c33)) (q (w 0x1214049845b088a 0xac430984890516 0x9bc134831b04da 0x182c24682af044a) (w 0x186e1e9848f0926 0xfd230ec0d90851 0xbcc17582190bee 0x184c24482290c32))) (q (q (w 0x9a413685f10916 0x124423a848704be 0x126c1c4860b054e 0x123212fc4950c36) (w 0x97c175c225055e 0x104212fc60b0926 0x4540df40d981b2 0xe7c00e831a85e7)) (q (w 0x894134826f07eb 0x30c22d45f1855e 0xe3407f83808bef 0xee40c283ae8c37) (w 0xfc61f882188c3f 0xdfa2f8c5f10919 0x14cc1c246218466 0x124c2f8453386fe)))) (q (q (q (w 0x97e12f835d0c16 0x17c612d8529073d 0xe422dec2530b79 0x18242e3460b8226) (w 0x18262468493044a 0xeb41d9819b0779 0x1816302849a8c47 0x82a312c1390739)) (q (w 0xe72313c1d3018e 0x25418f46298a52 0xe7400e831e8c57 0x1212306c2f90c1a) (w 0x18b61ce831f03d6 0x1224317c2290a41 0xec4316824d04ae 0x123c306848b076e))) (q (q (w 0x125412f848d07a6 0xbdc308460d8c12 0x18ce01083988c63 0x97431646358736) (w 0x97c316c3b1091a 0xa3406c83548c6f 0x15cc10540d98512 0x10a405880d703a6)) (q (w 0xa3406c83550822 0x125411482770512 0x364290848e81b3 0x14c412684890452) (w 0x182431b82c7062e 0x123424a860d0936 0xb1431640d98916 0x366304825f01b2))))) (q (q (q (q (w 0xb1416385310c21 0x182424680d90c6e 0x182611882de81b3 0x18362b5835d0c65) (w 0x83a06cc25f01b2 0xdb41dd462d8392 0x6861b681a08777 0xe421dec36d0779)) (q (w 0xda41c9439186d2 0xe961b583a48727 0xe8a1d0c36b0741 0xb1c2e743a386d6) (w 0x93e109824e8b9f 0x60206fc0df0249 0x854154412581c2 0x85607183588303))) (q (q (w 0x2154c0e306b5 0xf74000435987b6 0x61ec800086b7 0x862072c3e301c9) (w 0x10241f3421987e6 0x6203800087b3 0x8621edc40707e1 0xffc1f04219880a)) (q (w 0xd661ff835887bb 0xd6a1f0c3ed07d1 0x85c10a435b87da 0xaa610b82a8842b) (w 0xaa210ac3650429 0xd9c1b142a986ca 0xd961b685ce86c7 0x3621f1c01d0aed)))) (q (q (q (w 0x1812175c49305d6 0x94c1cc835707a6 0x94c24583990bc6 0x36412f848d0562) (w 0x1832175c2eb043e 0xfaa175c2eb04be 0xbac24b435986b2 0xf9e15e85dc85d7)) (q (w 0xafe1d782bf0765 0x8321f4c06b0359 0x14ba1f5c51f0ae6 0x35406b84290a3e) (w 0x68c02d43ed8162 0x6942b241a38142 0xfce0c4856487e3 0x2b21ffc17f0ba1))) (q (q (w 0xbac24c440580d6 0x10260a283a4880f 0x14be1cc851f873e 0xb3a2bbc6190929) (w 0x95c29745cf854e 0x174604685fa8a5f 0xdfa15bc2b705bd 0x7540de45dd845e)) (q (w 0x18161ae86228bc7 0xb8a319c35d0731 0xc1ad4637845e 0x14c0c0400384f6) (w 0xff231cc2cf05a6 0xb4c02981810006 0x8e410c4003859e 0x18e415383fb01b2))))))) (q (q (q (q (q (q (w 0x12642438491059e 0x89415780d880a7 0x24418d41818926 0x8e612782768433) (w 0xb8a13bc25d0431 0x94c0c043fb844e 0x16cc048833e87fb 0x36412e821b043a)) (q (w 0x2442d946398562 0x25412e831a8c77 0x18fe09c839e8c7b 0x1906242825d06ba) (w 0x97c0a2821b0749 0x190e1ae8633073e 0xfd2320c6410931 0x8fc1c043f584ba))) (q (q (w 0xa2c1a54645870a 0x190632084968c8f 0x17a406c821d0779 0x179c1d8835f072e) (w 0x17ec24143978312 0x111422d80b9072e 0xc6418b808d0126 0x122c24c8641090a)) (q (w 0xd9404981ee8173 0x86c10e83b1067e 0x125c24280d90312 0x8a42fc43978682) (w 0x190424a83970906 0x2e424c848b0af2 0xe5e0d283bc8173 0x125411485cf0171)))) (q (q (q (w 0x12342bc848b0c82 0x7c40cb818c8173 0x173424c457983e6 0x93429045f98172) (w 0xd0431c84968c83 0x123405c85f90932 0x17e604781f08173 0xad42de46398272)) (q (w 0x15cc3134649843e 0x3241f54573888a 0x18721f5c411088a 0x1252208c3eb0ae6) (w 0xfb4208461d8a5a 0x125c31e848487db 0x15b42b24411891a 0x70c2ca808b0312))) (q (q (w 0x160405b845a8b2b 0xfac214800b0b2a 0x11141a682eb0ae6 0x126c20883eb865a) (w 0x123c24c8485091a 0xfb424d44118172 0x2e620880b9091e 0x22a1f6c1890375)) (q (w 0xc9c1a4441180ba 0xcc419782248ae7 0xe7c13784088b03 0xa2c1a444098732) (w 0x8e41fb83ee8b2b 0x18bc176822904c6 0xe02131c2b90516 0xaec29b42b98206))))) (q (q (q (q (w 0xc0c17c822487df 0x14de1c585dc87ef 0xba619182e90689 0xd161bf823d0c41) (w 0xc2e187830b0449 0x148e161826b0a45 0xd222eec06305a5 0xeea2fbc28b0bee)) (q (w 0x8742034627834a 0xd1416b80d8880f 0x18be296835d047a 0xac406c823f05bd) (w 0xe2c1fe86428c97 0x190e02f80a887fb 0x7ba326c26b0449 0x36424b464f8312))) (q (q (w 0x123405c82b10606 0x18cc2bb43038932 0x97c0c082a704a6 0x91c24b848d01b2) (w 0xc0c245849905ce 0x10a42ee845a84bf 0x173c17380d9061e 0x18bc24a822905ce)) (q (w 0x9d424c80b904be 0xa06cc3030916 0x36424b400385d2 0x89c114861c81b3) (w 0xfe417683da84bf 0x124412f823900a6 0xd0c0294239890e 0xe2029c25f0472)))) (q (q (q (w 0xf7400280d10186 0xaa420083750692 0x8a4145827b06e2 0x122c1c383fd092a) (w 0x1624b848d0c96 0x125411482630005 0x122c1fe828b000a 0x11d424384910c96)) (q (w 0x123a001c497091a 0xc8c02940058bee 0xc842e6848b064a 0xc24b848d000a) (w 0x126405c848f01b2 0x1615983ac8007 0xa01cc1890c29 0x184a001c0b907a6))) (q (q (w 0x14c2029c281047a 0xf414340b98576 0x8e601e828281b3 0xc6a12fc1a503dd) (w 0xb0c05c42638b02 0xba62dc831a8173 0x99c2df42ed84ae 0xc3e04a85fc8607)) (q (w 0xc8e01e825b0505 0xab4192c3b70759 0xa5e14b83228687 0xa5c14182930301) (w 0x12340608257007a 0xc244848f0932 0x94429540c1892e 0x94612882808303)))))) (q (q (q (q (q (w 0x62a140c22b0add 0x2442b04293832e 0x123419384450642 0xc244848f0182) (w 0xdfc12385328183 0xc8e0868102852f 0x14721bac26d0449 0xd441f543db8456)) (q (w 0x125c242848d05da 0xa4424c83d30936 0xc24480c1080e 0x8ac16f40038926) (w 0xbb61ab83728183 0xf7612381190725 0xe921f5c35d0a65 0x12ba1fec3bd01da))) (q (q (w 0x1172200c4a504ae 0x4cc0f844078186 0x11160e984b08853 0xe7a23ac13503e5) (w 0x5c4106448586ba 0x7fc0fe80f28913 0x12460b6820c891f 0x124e19a83330449)) (q (w 0x12560f8819703e5 0xc8a24bc4ab01e5 0xaec1d6432382b2 0x4d40f842bb858a) (w 0xaee1ae82ba858b 0x59a24dc041050d 0x16ea295c5a7020e 0xd7428f45318586)))) (q (q (q (w 0x91c112451f8c66 0xd161ae82bb068a 0x14ce0c383b9075d 0x10da2bbc0fd02bd) (w 0x142e0e4850b060e 0x80a2ddc26d0be1 0x17760a385cd832e 0xc7c18d82bd0c99)) (q (w 0x62a309c23b0bef 0x18561d983ad0336 0xb8a30ec01d0a55 0x8d21f7c28507de) (w 0x18be17282e1047a 0xeca325c2b10765 0x66e15883ad0336 0xeca1ebc13f07ad))) (q (q (w 0x1936158819b0316 0x6fa2bcc1330af1 0x44c08146518202 0x129a329c37f070a) (w 0x9bc1d2450b8a16 0xa1c30982828cab 0x195e11782248c27 0x17b2316c16d0c59)) (q (w 0xfbe11885b507de 0x54a2f6c14b0749 0xaf418d465982da 0x141215ac62b056a) (w 0x1940e6465b81f2 0x197611e8236839b 0x197e1cd8269073d 0xc60188037081d))))) (q (q (q (q (w 0xc4231802d082d 0x198e01b80ac8cc3 0x55232dc65b094d 0x1ac168466582da) (w 0x16de12985b68ccf 0x197c1cd85ed03e1 0x1906320839e8bdb 0x58a334c4bd01e5)) (q (w 0x19b60f8866b802e 0x19be23580f3024e 0x3ca0d9c1470365 0xafc0d0467188d6) (w 0x41c0af41a1875e 0x19d61ae83848ce7 0x7b233bc35d0701 0x43c0af4679833a))) (q (q (w 0xaf4159467b822a 0x49c2d281f08cfb 0x6560ca86788b4b 0xcf2193c32708a1) (w 0x13da33cc21b043a 0x1bc170467f864e 0x4cc01d81628d03 0xa6c14e82248d07)) (q (w 0x39c076866e853b 0x19aa337c14b0292 0x1a160f681f3028e 0xa86150821b0545) (w 0x14b2151c0930631 0x62a343c247047a 0xd742dd468981fe 0x96c28f825b0c66)))) (q (q (q (w 0x1a361c683808d17 0x6fa347c3930571 0x19042344691823a 0x1a4e12e84668c83) (w 0x6f234ac21f0a3d 0xae40c286978342 0xe0234cc0e90726 0xebc0c580ff0d22)) (q (w 0xb7434c83bd0ce2 0x4e411986950c46 0x514345846b026e 0xd74349839f0c66) (w 0x19840b4804a8d23 0x5422d815702a2 0xe7c091859d026e 0x1a2c120823b0d26))) (q (q (w 0xd74348864501ea 0x1a460df818a82af 0x118c11383d30c81 0x1a2c1ae81570262) (w 0x197c09c845e82af 0xd740ab8635074a 0xe4c10d851e82af 0x19c40c283af0772)) (q (w 0x8409b81310ca6 0x14b41ae83850226 0x19bc0c5464182ae 0x1752337c0ed0202) (w 0x96c025840f0cc2 0x55c1c280f50b3a 0x116c1ae8641073e 0x92c1de83af0cde)))))))) (q (q (q (q (q (q (q (w 0x44c1c9821d048a 0x3b40ab852d070a 0x197c1d2814d0292 0xe161ae86410736) (w 0xedc1d682af08cd 0x11ac1c2838b044a 0x190432f81570a5a 0x95c141415786ba)) (q (w 0x10c417884d6870b 0xb7c11f8610876f 0x11ae00c815e88b7 0x5922a9c1370aa5) (w 0x55c238446b88d6 0x1906120800e8bab 0x152420780d108d1 0x152614584a081a3))) (q (q (w 0x189a298c2fd0a61 0xda43054627858e 0xf8e1b383e28c17 0x18022bac5750c45) (w 0xef41d746018196 0xc8418c4623857e 0x19c6119852c8cdf 0x58a345c2570c25)) (q (w 0xdac31a4693826e 0x74335463586ce 0xe0432283928d2b 0x1a661d583608c8b) (w 0x1a6e20e828d09b5 0x1a761cd865f0749 0x14ea289c51301e5 0xeac18f469f84b6)))) (q (q (q (w 0x1b40de46a186c6 0x1a960c481a08d47 0x3ca353c36701e5 0x4d433646a98306) (w 0x1ab615883ac8d57 0x18aa357c0930635 0x7fc35446b184ba 0x16fa354c1f303e2)) (q (w 0x1ace17082e5047a 0xeee0c481830775 0xe6a35ac59d0a79 0x103a35bc69d0292) (w 0x464322416f82de 0x1aee08081ba8d73 0x118a337c2a70cdd 0x55c23746bd8452))) (q (q (w 0x1a9a360c4710d7f 0x1a9a0cac1950cf6 0x17ba361c1d703b6 0x842d9425f84be) (w 0x143407946c5803a 0x1b2626e80f28d8f 0x1b2e26f80f90941 0x10ce03580610865)) (q (w 0x10b422f8063096d 0x10ac03184a28d9b 0x1acc18c40638866 0x1472219c2b10b8e) (w 0x1472123c23f048e 0x116a367c23b0486 0xf9c28e837904b2 0x16cc12382250606))))) (q (q (q (q (w 0xc0e15883190b8e 0xe7222dc06b035d 0x1a640f946d1803a 0x18ac04a8139073e) (w 0x12ec1b785070d33 0x97428346d389ee 0xffa369c6d309ee 0xf040d58373076a)) (q (w 0x1a941e485ee86e7 0x73607c81cc87ff 0x136a138c2710749 0xb405646a5806e) (w 0x12408b81768dab 0x2f4236404d809a 0x6241d841778876 0x1b66114827a8daf))) (q (q (w 0x6860d086170c45 0x185e25180f90a95 0x13cc25b81890341 0x1b6e06184648343) (w 0x4d436ec25d073d 0x83236fc4e7096e 0xf441e046e18db6 0x1b7a371c20907a3)) (q (w 0x113a372c4f106ae 0x157410446e78c72 0x1b941b783570342 0x13d41c483d08dd3) (w 0x6842ae46e98dd2 0xdbc1ab86e50dd2 0x5b436f848a8343 0x13c41ab81a10dcb)))) (q (q (q (w 0x1adc0a5866c8343 0x19b609a839b0d3a 0x1a62374c6db041d 0xe4073869d0042) (w 0xf7c09e869c8073 0x185c0e281c70246 0x100c27380390946 0x11f427584f30552)) (q (w 0x122c37481c306de 0xf4c27484b70cda 0x1b941ab84f10342 0x1a7201cc35709e2) (w 0x73c1ef813d0272 0xd5c23e84eb03a2 0xe410a840309e2 0x54209ec3d309ea))) (q (q (w 0x42432280f501be 0x8240fb81f907be 0x12dc336848b027a 0x13bc1ab847d09d6) (w 0x85420183e109e2 0x17a201cc3d30072 0x17bc0c486230272 0x7d40fd86e68213)) (q (w 0x13a425b86db041a 0x11aa01cc4f10072 0xd5c372413d8202 0x1ae201cc03909e2) (w 0x4f609e85550202 0x13c20d0c1330d09 0xfb427941c58dbe 0x139a0e3c15101ea)))))) (q (q (q (q (q (w 0x71a0e7c5ed0126 0x113c0e181cf0246 0x1ba410681fb096e 0x122c1e984e90db6) (w 0x13cc08484b6838f 0x13a2084c1c5038e 0x150434e41c78dc2 0xae41c080e701ea)) (q (w 0x71e1e981c683a3 0x13b4277838d03a1 0x13cc0a8853301f2 0x122c0e78123025e) (w 0x7ec22784b70946 0x13ba097c4f1038e 0xf441c3838903a2 0x13d42ae848b0412))) (q (q (w 0x7142788109025e 0x62404a84748213 0x13c425b84f309ce 0x7d4104412f8916) (w 0x7c4049844e838b 0x139c10681f503f6 0x71e09a84e90db6 0xd7427783890dc5)) (q (w 0xf4c27a855d09e6 0x4bc08484b7038e 0x12da097c4f10916 0x71e27984e7061e) (w 0x166c26b803708c9 0xddc0aa82270056 0x139c1ae84ef01f2 0xe40e384a309e6)))) (q (q (q (w 0xe6278812f0212 0x12da084c59d0d25 0x5c424584190d06 0xe601c816902da) (w 0x1a62097c04102c5 0x3f434641c784ba 0xecc15f82b2839f 0x57607a815c83a3)) (q (w 0x184a0fbc06308c9 0x7e61cf859d003a 0x5260a081490739 0x8560cb819d0375) (w 0x4921b7c1cb0415 0x7fc24b412586b2 0x4cc2fc435983fa 0x53c0b2800286ef))) (q (q (w 0x53e0b4802b01ea 0x15607080550249 0x28a070c0410b4d 0x7ec2264125802a) (w 0xf4611485268767 0x10121efc17f07d1 0xa2c20b43e18056 0xe341c143e9851e)) (q (w 0x113e16383ba8833 0x49c23ec17302c5 0x164c222842a8917 0x18c0328426888b) (w 0x3ec0b244a3859a 0x72c2a244d782ea 0x108c0e5841289d3 0x13b612e839c89d7))))) (q (q (q (q (w 0x13be22e836f08e5 0x83c07a81c3037d 0x1ac25244f182aa 0x3fc1f644e789ce) (w 0x14ce014809e89e7 0x1a8a2a0c059013d 0x1220eac1d5030a 0xe941ce4555804a)) (q (w 0x72c272455d8af6 0x16404545938942 0x41608881048b37 0x3ca2f4c38f0449) (w 0xbbc16941418282 0x40c32242d38452 0x1ee03d81208207 0x48625a803708bd))) (q (q (w 0x109a043c073010d 0x16a2fcc0c3019e 0x185e04e80a10592 0xdfa06cc25b01b1) (w 0x8c4171468586d2 0xb6e16d85da8d1b 0x1a4e07f81190701 0xc0a0a6c14d04e1)) (q (w 0x6a4251427186d2 0x97e0c1825e8607 0xeb2251c0bf0da9 0x6c15a469986ba) (w 0x5160a280f28d73 0x12d235ec6bd08d9 0x103236ac4bf0452 0x2d421340bb8176)))) (q (q (q (w 0x2d405980ba816b 0x2ee14686d88167 0x159a146c14b0d39 0xbbc25d456781f6) (w 0x10434f44b7896e 0x16f42e286108d3b 0x31420746db8562 0x2ce05980b50886)) (q (w 0x131205ac4d70cd1 0x49c07940c5896e 0x12de12e835e824f 0xf5226bc03d0d3d) (w 0x4dc36e43418682 0x32c06184428dbb 0x1b8606184628dbf 0x28a371c03702a5))) (q (q (w 0xb2c05141998332 0x14a601085288147 0x42609b86b70211 0x1ade0f880210569) (w 0x1b9600f80170a75 0xcda373c0c308bd 0x4cc0f946e987ce 0xad604a82b48dd7)) (q (w 0xa5a174c25905d1 0xaac14842978d0a 0x7de18181f68557 0x14aa181c6570a39) (w 0x8ec16f46578266 0x1bb612e85348d0b 0x1bbe1b3836b0731 0x20c044819f00b9))))))) (q (q (q (q (q (q (w 0x2fc05b840c8de3 0x1b8637084da881b 0x119a379c0c30a0d 0x1bcc23746f58186) (w 0x119c05b84508def 0x109605e84248df3 0xd7413783e70679 0x87419b46fb8c1a)) (q (w 0x1bd427b46fd8436 0xd7413786e88dff 0x1bd41a4460d8c1a 0x1ba627b828b0642) (w 0x105a212c0b70849 0x11a220bc463017e 0x114e36f8453016e 0x194a36fc28b08c5))) (q (q (w 0x110a37ac35d045e 0x31e2128427018e 0x1892212c2bd0c61 0x119a312c26f04ce) (w 0x15a41758491016e 0x109419e826f04ce 0x11440fd84fd0df6 0xbae19c86790972)) (q (w 0x7c40f78187024d 0xcf637384ba824f 0x1062212c0970dd5 0x234055441981fa) (w 0x62421283f28ad3 0x1a04006808a884b 0x1a9c0ca84250756 0x26c0ff85ed03e6)))) (q (q (q (w 0xd441bb809703fa 0xcd431a85c5044a 0x13f409a82eb0666 0xaf41618610812f) (w 0xdce0e583728587 0xb0e1618625066d 0x8861108223066d 0x88e30686fd0585)) (q (w 0x13ec07c838906e5 0x124c04b86f5091a 0x12e427c84fd05d6 0x13f41118501094a) (w 0x136437483d30972 0x12e42ac85fc812f 0x25e27e809705d6 0x32622180c9081d))) (q (q (w 0x322111c407094d 0x7dc22e40c9881a 0x17c05641f780c6 0x93612682788587) (w 0x2a213cc025013d 0xac05642eb811a 0x10962fa8490880f 0x11c213dc03704f5)) (q (w 0x42c1eb448d8186 0x5540a98051000e 0x8340c880ad0156 0x42e01b8007841e) (w 0x64621080bf08e1 0x2dc22b832d09fd 0xf5e246850908e2 0xc2428c864909fd))))) (q (q (q (q (w 0x2c41aa83010a22 0x13e6246850907ae 0x13fa2fac06b015d 0xe861d084c30c7a) (w 0x2dc22b80250a81 0x14622a0c0b108e2 0x7c1f1801d073e 0xa7414d83a10a82)) (q (w 0x142428883d709f2 0x5a434a429b891a 0xa6c0c843a18006 0x10fc05e84708323) (w 0x3a41c941918322 0x5b40c8810a8537 0x42e28784d30902 0x10221ebc1fb0921))) (q (q (w 0x8f42f043e38626 0x4d4295423d8486 0x4ec01082b48487 0x12361a484f68277) (w 0x14ca23ec12b08f9 0xa3c1a444f9866a 0x142608a846a851f 0x11ac0b3803b02f9)) (q (w 0x2dc054417d8266 0x14ce12d84fc8a57 0x13122a0c30906a9 0x964299460d8396) (w 0x14cc14c82388a67 0x116605b84588473 0x14ce0a980ad02dd 0x7e2312c2ef068d)))) (q (q (q (w 0x43429e41f984ae 0x16fa0b1c13502c6 0x21604080850492 0xc7a124c2ef0695) (w 0x1222177c31b0b1e 0x1ad428c434b817e 0x14f60dc818906c2 0xe741dd821f0749)) (q (w 0xe341b182db079e 0x39c29e81cf0832 0x6c09981b50312 0x51c0be43638082) (w 0xd8c0dc842908d6 0x1984299417d802e 0x10dc05e846886c7 0x198c26d44378bf2))) (q (q (w 0xbc4205446b88d2 0xd1c33782d08a67 0x113c05183ba8a7b 0x1adc16c862a8147) (w 0x7d4248458f812a 0x110e1eb84428b7f 0x17e6046808f0c86 0xecc0f880150145)) (q (w 0x10921d9c49103ea 0x198c22146318bf2 0x18c40f280150146 0x28e02f85f90766) (w 0x114c068808f04f1 0x5f40b343b38162 0x13fa0bec1b90266 0x17a435445f98636)))))) (q (q (q (q (q (w 0xcbc16c83cf06d2 0x13fc198862b056a 0xb6600b801b0bf2 0x9ac03680db0021) (w 0xce417782b50436 0xc6c05684668023 0x17742e680e70022 0x17c0c480a305b2)) (q (w 0xac00183d3036a 0x5f402180130036 0xf3a008c01703e2 0x6d402c80790776) (w 0xb2c17c83ce8087 0x60c021807100b6 0x1ae427f4043836a 0x1b421b405b802e))) (q (q (w 0xf4c0c4801100b6 0xd842f685188023 0x36e01b846c80b7 0xe0c02d809509fd) (w 0xb2c1d9405b85b6 0xf4c22783bb0146 0x11a051c17d0006 0x1aa4012811f0232)) (q (w 0x2c422980d1011e 0xfa434d42b586d2 0x5f421280028597 0xb661e98011056a) (w 0x23404a80a908cd 0xf4c02f82b505b2 0x16c1e740118022 0x6e40da81890022)))) (q (q (q (w 0x163c27f40118146 0x11c068405b879e 0xc9c1a440478162 0xadc038846b01a6) (w 0xa242fb829f043e 0x6402f85850096 0xd8c11a8021002a 0xe3408f8119008e)) (q (w 0xda41e580f3071e 0x4b400a802100b6 0x48c00c81e503d6 0x5f400180a30022) (w 0x17c0c1818907a6 0x4e428c4011836a 0x23c33f40478312 0x52c0f8405b812a))) (q (q (w 0xe3414380f3002e 0xe7431f836106f2 0xda4023851904b6 0x11e00881830312) (w 0x18e404680a90885 0x28e09c805f03e2 0x9bc0bc807b013d 0x3cc1d2803d0086)) (q (w 0x79c2bd80230406 0xe0c11880710146 0x18fc1b5814d06c2 0x62409c825b073a) (w 0x440dc81b50306 0x11e023817d0006 0x8c01380250549 0x1462011c5250506))))) (q (q (q (q (w 0xf3a013c189008e 0xecc31382210a46 0x8c026804304b2 0x6240f281ff056a) (w 0x23c058817d036a 0x3440128011007a 0x8e1e9802708a6 0x1b4164813b066d)) (q (w 0x274096852904d6 0x7c431c80a10c2e 0x34404780250046 0x5f401380b108a6) (w 0x440c1818907a6 0x8e0ed84f28023 0x3ca013c18903a1 0x1b92021c10f0b1a))) (q (q (w 0xa12023c01d0ae2 0x182a026c28704ca 0x440df407b86f6 0x14a42dc81f28023) (w 0xe2417683fe813b 0x3ca051c4df09ca 0xa5405181d70342 0x43c07a84dd0312)) (q (w 0x70c0e283f28147 0x6242af800302da 0x1362051c0a3036e 0x62409681f3012a) (w 0x4b41f886c8825b 0x1382096c0ff0312 0x4b609685ef06ba 0x23c226852b08c5)))) (q (q (q (w 0x17c0c481f3011a 0x2c42c284168277 0x17fc0b6820d029b 0x4ec0998003020a) (w 0x62405181bd03ea 0x28e0c48565025a 0x14240a684910005 0x50c36481150236)) (q (w 0x15940fa819d0276 0x62405185d307da 0xf2436185ee8147 0xd7c2da8070820b) (w 0x8da08dc3ed07fe 0x1b435383930702 0x1494082811b03b2 0x4e400c8021050e))) (q (q (w 0xfcc10a83ed0286 0x8dc20686be820b 0x31c14c806d0237 0xa1c292820b08a6) (w 0x7cc047801f002e 0x7d41f681c3020a 0x4160c4809d07e6 0x31c14c86a30235)) (q (w 0x12441d0411b88a6 0x7d40c4811b041a 0x7c292808f07e6 0x7c00b8287002e) (w 0x4140db8189013a 0xd7c16e85e6813b 0x3ca08dc2870a76 0xdf41d7825f06da))))))))) (q (q (q (q (q (q (q (q (w 0x84143811b01fe 0x175c2fe81430032 0xfcc0c48105013a 0x10c3538562813b) (w 0x43c0c485d70286 0x68414a4043833a 0xa1c1ff837d0d4e 0x674021801f002e)) (q (w 0x2740e081bd021e 0x28c04ec18907e6 0x704021864e8147 0x11ba021c189037a) (w 0x440dd4105816e 0x43e1f985188023 0x40400181050921 0x7f42f7845506be))) (q (q (w 0x43c0fa81a5042a 0xac4038410f8a32 0x764038c51909fa 0x50c36380ff07da) (w 0x3fe28c81e90086 0x1c40ed800d0aad 0xd9404d85810132 0xebc27e831b0bb2)) (q (w 0x10c28680ff06be 0x50c08786c70a32 0x13f2006c1e90042 0xd7c0118365063a) (w 0x146400686d70bce 0x50c36381e90042 0x2542eb400d821e 0xfcc27e8519001a)))) (q (q (q (w 0x1be4105400d8a32 0x10e1b581448047 0x1aba006c00d0981 0x11bc379832d0042) (w 0x13f4260809303e6 0x1c4082845480e3 0x26e06b84f880e3 0xd02023c017008d)) (q (w 0x17ec01c40ff877e 0x43e04a84c0820b 0x184c270411b89fa 0x640108405006e) (w 0x13f4260807103e6 0x143400684af0236 0x130408d86ea801b 0x16ca006c00d0006))) (q (q (w 0x130427e85190b2e 0xe427e84c1012a 0x12c2006c46f001a 0x25437540198bf6) (w 0x4b60e5845c80e3 0xa0a09dc14f08b5 0x153a0a1c52506ea 0x1194239846d0d7a)) (q (w 0x1ee11f807a828b 0x12920a6c59d02c5 0x54a0a7c43500c2 0x19ca0bcc16d0cc2) (w 0x434179412b8256 0x2c4050845282fb 0x4b609684728143 0x11b20d0c60d0939))))) (q (q (q (q (w 0x4541f641a58b3e 0x11a20dac0fb0ace 0x7ec22441b78d4a 0x6fe274851a837b) (w 0x10e1cc8043073d 0x96c09c855d0c71 0x70e36a82ce8383 0xb4425680650875)) (q (w 0xac435940658c32 0x181c1f183ac838b 0x178436a84bf070e 0xe411f84c1048a) (w 0xe2c25c84c3048e 0xdc425f41d1878a 0x766260835706ba 0x18ea067c0cf0859))) (q (q (w 0x1b9c2ca41e584ba 0x12d41e984bb0642 0xe9c04885aa83cf 0x79c11e852f079e) (w 0x8740e883d3067e 0x130425c84c30436 0x39c1d286d083a3 0xbbc16383cf0722)) (q (w 0xd9c2c0835d044a 0x18a20f3c2570812 0x95c0f3826f04d6 0x14c2dc85b283cf) (w 0xd9c1ae81e70a46 0x12e426182570812 0x12ea029c1d10982 0x112406584b50b2a)))) (q (q (q (w 0x12ec02984bd0b02 0x14e0e884b90642 0x89c36a851d0071 0xa241c240cb8972) (w 0xac2ca8349096a 0xe402f81c483a3 0x16ca0e2c405015a 0x10140e2803904a6)) (q (w 0x1b320e2c0ab011a 0x714219849d03ba 0x2ac056808d00be 0x12f426084b90986) (w 0x12ec029845f0186 0x12ec22f80c303a2 0xf4c26084b90642 0x3ac077866880a7))) (q (q (w 0xe140e140eb81e2 0x130c00e8017090a 0xc5c153831b0072 0x12e402984c104a6) (w 0x741ce84c081df 0x14c18d80ef04da 0xc2c129830705ce 0x3be25c84c101d6)) (q (w 0x12d2078c38703b1 0x12ec06782e70c8e 0xc42067c0ef07a6 0xf4c067823d0172) (w 0xb3407784c10972 0x14d412983f68173 0x14c26180b90072 0x2e607584c10972)))))) (q (q (q (q (q (w 0x33e25c825d0981 0xbc406785cf062d 0x130437680390976 0x10b426180530972) (w 0xd742cc40ef87a6 0x70c37280ca8387 0x3bc06780cb8636 0x12e426080b90dda)) (q (w 0x32a077c4c300a6 0x12e426080b90dda 0x32e06784c300a6 0xc6c26086ed0dc9) (w 0x130c06780530972 0xc6c26084c30386 0x71602980cf0972 0xc6c26081c30985))) (q (q (w 0x70e02980cf0972 0x74622f81210be9 0x32c05c80f1079d 0x14c0678317074e) (w 0xe7c065c4c30972 0x7407784c103be 0x33c25c80530636 0x741cf84c081e3)) (q (w 0x12e406780530636 0xc0a4816083b3 0x77424e810703a2 0x3c407981d90196) (w 0x1304376803901d6 0x71404680ef0986 0xc6c00b801d0386 0x32e06784b900a6)))) (q (q (q (w 0x44c08f81bb010d 0x7841d383ab079e 0x32c074805d073e 0xc5c1578277003a) (w 0x130405c86ed0636 0x33c26180530972 0x1b4c282405381de 0x109c0e98472810f)) (q (w 0x55c0e384668173 0x20a065c46f08e2 0x104a067c089033e 0x2fc20d40ef817e) (w 0x11cc17a842681e3 0x55e2d980968293 0x58615682fb05c1 0xa5a077c0ef08b9))) (q (q (w 0x8920cfc37f0796 0x68a0ddc2bb0d0e 0xb400341a3804a 0x3c423341c382d6) (w 0x110405e847281e3 0x74631284c4838b 0x52c13781c10b99 0x2541ce81f103e6)) (q (w 0x13fc12b863d0272 0x12e404ec09d0a32 0x76604e84c28383 0x10520eec4850d3d) (w 0xba429c80ab005a 0x7742378449016e 0x24400e80170006 0xc6c02382af011a))))) (q (q (q (q (w 0x96404e8535062e 0x77e04e84c083bb 0x12ec19681bd0419 0x10540b580bf03a2) (w 0xc219803908be 0x14c01e8041002e 0xc542a6416b8642 0x5ac34582830d3e)) (q (w 0x7740ef81f906ba 0x3ac0ec8259013a 0x117a075c1c1013a 0x135c00184150946) (w 0x1bbc0fc835d0d3a 0x31c175416b84ae 0x1b42d981e508be 0x3ac02f809d02d6))) (q (q (w 0x27426181c104ae 0x10432b406d83be 0x3ae1e98452813b 0x114409c8485038d) (w 0x5ae22a844908ae 0x5ac22a825d08a1 0xe0408e864482d7 0x92c08f8392823b)) (q (w 0x83c09d84048383 0x746146839a8277 0x1854356836503e1 0x18420ecc2b10632) (w 0xa4c0cc41dd8d0a 0x42c24c41998316 0x144404a868a8217 0x42c271851909fe)))) (q (q (q (w 0x42c271803d0986 0x15a4126831e8217 0x134c24081c283bf 0x42c21081910a1e) (w 0xb12085c4710932 0x4040e341e5812a 0x57c23a8197031a 0x130c35581350cd6)) (q (w 0x636085851909fe 0x6340b481910419 0x146408581e503ea 0xe0a085c4c309fe) (w 0x6520c6c119021a 0x57c35d81ed028e 0x16f421a41918202 0x10e42e2825105ae))) (q (q (w 0x10c4148843d0862 0x10d20cac2f70872 0x10e417e810b0db6 0x18120cac19504ea) (w 0x10e408583eb05ae 0x65417b82fd05fe 0xaf41d84195887a 0x28c0374197858e)) (q (w 0x124c04b82750b62 0x7962168439065a 0xc340818900e1 0x8ac02f84310cc6) (w 0x1474158833b0b92 0x109c21c80c7086a 0x42c0f28195085a 0x10d4376843c80e3))))))) (q (q (q (q (q (q (w 0x42a038c071087e 0x192c08541958cea 0x7dc030807083cb 0x8c400f849a83cf) (w 0x13d422c801883d3 0x7a4239808f008e 0x28c0854019811a 0x6413a809d008f)) (q (w 0x144c0a3812e8033 0x64070849503e2 0x19440d985128033 0xac0c182c302fa) (w 0x11cc01d8423017e 0xec1a584228147 0x11cc0f881f502ce 0xeac0a6851a81c3))) (q (q (w 0x13d400c805f0c5e 0x139405f85f300d6 0x108c258847303e6 0x175c083810d0d06) (w 0x13fc00cc01901c2 0x38436e851881c3 0x144a00cc01906c2 0x4d424a81630b4a)) (q (w 0x144c00d857a81c3 0x38409a849503e2 0x19dc0518578820f 0x41c2bb80fd0232) (w 0x4d400c81f301c2 0x5aa00cc51b002e 0x32c22f40a3816e 0x1382051c0a301c3)))) (q (q (q (w 0x2fc20f41078cc6 0x103c05e840a8233 0x33405f8426825f 0x7f435340cd825e) (w 0xba41558316825f 0x156c140414d84b2 0x42a0a6c14d0b92 0xac4085417d8ad6)) (q (w 0x6160c2810a8307 0x42a0c3c1870215 0xebc08541b38772 0x7ae1ae810a83d3) (w 0x42a0fdc3a90215 0xab408541fd8756 0x836157810a8417 0x42a0c4c1890215))) (q (q (w 0x177c08542158b66 0x8f62ba810a8443 0x42a11fc6050215 0xf9c08542478a5a) (w 0x93615f810a8497 0x42a128c3430215 0x1474085425f8c66 0x16002810a84cb)) (q (w 0x42a135c3eb0215 0x1934085426f87b6 0x66e0cd810a8503 0x42a142c51f0215) (w 0x188c085428d868a 0xa56338810a8527 0x42a14bc5430215 0x1b14085429f8c2a))))) (q (q (q (q (w 0xaae19d810a854b 0x42a138c2710215 0x10cc08542ad8d9e 0xac630f810a855f) (w 0x42a15ac4850215 0x75408542b78d2e 0xaee34c810a83ab 0x42a15ec6db0215)) (q (w 0x14d40854097812e 0xb0e1f9810a857f 0x42a093c1270215 0xdcc08542c78606) (w 0xb362eb810a8593 0x42a167c6770215 0x1bb408542d1864a 0x55e0ab810a85af))) (q (q (w 0x42a0dac1b50215 0xc3c08541bb8376 0x5860b0810a85b3 0x42a013c0270215) (w 0x65c08541d983b2 0x49600e81248217 0x111a0cbc347094d 0x2dc22e42db87ae)) (q (w 0x2c42aa42e9888e 0x9417442eb85d2 0xa741a9859a85db 0x12ac17582f18446) (w 0xba2175c2e90162 0xbc625580b105e2 0x5c0398157013d 0x94179c03d0036)))) (q (q (q (w 0xbac17480b10102 0x88c0ab83548103 0x1e4039801b002e 0x20401e82f10162) (w 0x183c256407985d6 0xe4002838306ae 0xef41ee823304c6 0xf4c18683010962)) (q (w 0x5c02783230446 0xbc425580250036 0xf4250805700b2 0x22417582e90102) (w 0x125a02bc0b100f2 0x13c0528115033a 0xf4c14e83350b0e 0x87c17480b10956))) (q (q (w 0x1e602b807f0446 0x1e403fc3090445 0xa403f40798956 0x1e617484ab00f2) (w 0x80203fc29d06a9 0x27c052819d011e 0x2c41e983330b0e 0x1dc176822305d2)) (q (w 0x2c4179408180ae 0x15c176807705d2 0x12414e822280ef 0x2c4255808100ee) (w 0x454027404985da 0x88c1e9829d03c6 0x33c17680570956 0x2c4024808300b2)))))) (q (q (q (q (q (w 0x1272024c2e900f2 0xba4024800906b2 0x16403e807e8013 0x1502027c00b0926) (w 0x2c2498029008a 0xa400480a48053 0x2c42558493009e 0x88c024800b05d2)) (q (w 0x2f422e400981de 0x120a004c0090856 0x7dc05640298386 0x12633682b8808b) (w 0x1aba027c32d0949 0x7ac336405784a6 0x242d4837680ef 0x12a40148171093a))) (q (q (w 0x1174004849f08ee 0xc3414680648053 0xa74112835505ce 0x60c10684a10072) (w 0xa8c1298401054e 0x13c25784a50d5e 0x1274014841301ae 0xfdc11e40298956)) (q (w 0x171c1af82210956 0x242ca404f8306 0x129c1e9823c80cb 0x13c13784a100ca) (w 0xc642e382250642 0x12ac1af81830442 0x171c1fb82c70d62 0x13e25582810306)))) (q (q (q (w 0x762032c0950501 0x194125804f054a 0x13c04a8318809f 0xafa027c1830502) (w 0x65a032c18302f6 0xb9c00484ab0a62 0x1172032c0650642 0xd7c2d5808d0152)) (q (w 0x13c0c180090c12 0x1e603282ab00be 0x1f60c186b10939 0x120a03fc25d0429) (w 0xa9400d866302ce 0xdf424e845d0c56 0x60c004807d06be 0xaac02f8265009e))) (q (q (w 0x13e03c84a100ca 0x1072032c3b709b5 0x17c27840798a66 0x20619682a280fb) (w 0x342041c6350a19 0xf4c05c40a5807a 0x35e1968546819f 0x9e2077c407050d)) (q (w 0x3e422d40d381a6 0x5ee036807282e3 0x3ba0cbc3fd03d1 0x17c068846704b6) (w 0xb7406c817b05ba 0x3660bd818302f6 0x36427e818302f5 0x15bc105829081b3))))) (q (q (q (q (w 0x20c06c817b05ba 0x3be189867c81b3 0x89c16e82d50071 0x3020bdc2a700be) (w 0x36416f40c181b2 0x70e0418224833b 0x17120ecc0830609 0x20c18441e38106)) (q (w 0x88e041823e8403 0xfda079c08301e5 0x20c2c042258106 0x8fe041830a844f) (w 0xfba131c08304d5 0x20c309426b8106 0x9e6041829c84df 0x1aca143c0830ab5))) (q (q (w 0x20c157428d8106 0xa7604182bc8523 0x1722093c083024d 0x20c24942a38106) (w 0xaf6041848e855f 0x2120a0c0830281 0x20c0fc40858106 0x50e041814283f3)) (q (w 0x6ea163c0830d15 0x20c0a641bb8106 0x8141ef81ee8107 0x364346414d83ea) (w 0x7be11280d98c12 0x60c11e824b0b95 0x8f61c385ac840b 0x92e10b82110a4d)))) (q (q (q (w 0x6aa174c60309a9 0xf4c26541ab8b16 0x133a175c4610186 0x1b8c263424b8496) (w 0xbb62f682c70246 0xbb404983d70895 0xbac2ce81eb02da 0x121c26881eb08c2)) (q (w 0x92e243824b0992 0xbae10b82110c05 0x3941c381930781 0x133407a80f7059e) (w 0x37c1ec81ab08f6 0x133c0e58123027e 0x7d424384d105d6 0x6b403a842e81bf))) (q (q (w 0x7a40bd817f0112 0xf0c1da82e70576 0x70405881eb0782 0x654167811d070e) (w 0x5b406f815101ea 0xbac26781eb0396 0x824268848709aa 0x121c26a81cb02da)) (q (w 0x92c26a81cb041e 0x132a03ac48702da 0x1d425940df8a42 0x6a404e84b280eb) (w 0xf4c17440e580ea 0x37c26782170422 0x39426382130422 0x1d403b84b281bf)))))))) (q (q (q (q (q (q (q (w 0x1de12c826e80eb 0x1d606f807509a1 0x1d424f82d90965 0x194a03ac4c909a2) (w 0x88a06fc1eb0212 0x3961e98263043a 0x3de10e83d304c5 0xb8c1c581b9032d)) (q (w 0x39407b82b30386 0x7ac0be865f0376 0x39606f8247032a 0xe4c07bc21b0509) (w 0x39401080430562 0x654123811303d6 0xf4c11140df81be 0x197c0e1822f0566))) (q (q (w 0xa52072c0df03d6 0xe94073839304b6 0xad40be820b0227 0x7ac072821d0cbe) (w 0x12414f413f87a6 0xb8432283930372 0x5f41d2811301ce 0x87432f81bb056a)) (q (w 0xf4c0f580e5049a 0x8412f4049827e 0x87c14240e58092 0x44e02480e5072a) (w 0x7ac07481850571 0x4fc3448042827f 0x1a42021c1eb059e 0x1ec1c9811d01d2)))) (q (q (q (w 0x1a3a03dc1eb0086 0x1ec14982b701d2 0x8cc16e81090272 0x37c0f583d30446) (w 0x44c02480e5072a 0x3941ca80f680f7 0x16ec0e140498092 0x394024807b03d6)) (q (w 0xcfc2e540498226 0x37e097812680f7 0xd52072c32d06a9 0x36c36540f784f2) (w 0x169424a80f281b7 0x4aa089c13502c6 0xe34167411d81ce 0x26e0d1809a8257))) (q (q (w 0x7a2097c67f0b29 0x340f582cf047a 0x6b40d7817f01ea 0x13f40878290826b) (w 0x70c0dd8636821f 0x62c14d8042827f 0xa4c074810282a3 0x197c134813702a2)) (q (w 0xa7c105813f0436 0x82c17040e983d6 0x3a2081c1bb027e 0x40c0f582690c7e) (w 0x12e025817881d3 0x3cc0218693023e 0xc0f5859d0526 0x47e0de84908087))))) (q (q (q (q (w 0xe5c0d380a1024a 0x3a4021818503d2 0x17c400a81570006 0x4c409c825f04da) (w 0x87c00e8021026e 0x7ac081865f0246 0xac407940218092 0x12a021c1eb0c36)) (q (w 0x3cc095810d0222 0x47a025c1eb0b3a 0x6cc0f4819901d6 0xc13680430096) (w 0x4e413581570732 0x5412a81370262 0x197c09185990b3a 0xa9401081eb0206))) (q (q (w 0x560f581030cbe 0x44a010c0ff0989 0x10142fd802b011a 0x7ac00f85ec8087) (w 0xb1a025c139056a 0x1d400040a187c2 0x3a603a835a8003 0x1a02ac07500a9)) (q (w 0x198c001400780ea 0x3ae04782cc80eb 0x19f204ec09d0005 0x8b42b740ff812e) (w 0x9642da861c8207 0x964137806d0082 0x7e4260410d8082 0x14ec24d816706fa)))) (q (q (q (w 0x25400e82590082 0x964020826f021a 0x129c1478412821b 0x4960528076823f) (w 0x2ce05886f10165 0x90405980e50249 0x9fc11b865d043a 0x1b403980b1007a)) (q (w 0x32409280d700ee 0x40a059c077007a 0xc6c06bc2a3050e 0x1dc05980a504b2) (w 0x2cc04181248167 0x11740b781a48107 0x90437880448167 0xd341a8856f0166))) (q (q (w 0x434001806d00e6 0xcb4041803d0056 0x35c19482870546 0xa1c2e080770ac2) (w 0x11612c85610546 0x103a059c2590429 0xf8425740d7851e 0x2cc01c808300ee)) (q (w 0x11a2081c46f00da 0x28408f40d781ae 0xc8408180d70072 0x20c02280b30636) (w 0x9640368077007a 0x62c076857c807b 0x1a7c0a182bf0216 0x1b412c839d070a)))))) (q (q (q (q (q (w 0xf404a8017003a 0x1162f280aa803b 0x741af82810dc9 0x76036803d012a) (w 0x1de01e80910145 0x20e01e809508bd 0xe404180770ba1 0xf400b82590b6a)) (q (w 0xa64022401d803a 0x1142b984a6808b 0x1dc041801d088e 0x24400b82830512) (w 0x1b4086803d011a 0x60c18c401d84b2 0x1161988276807b 0x1de0f0823f0115))) (q (q (w 0xdc041c28b03bd 0x24603980888117 0x1a050c13709d9 0x3e40d7400782da) (w 0x35e07a81b08167 0x502076c015021d 0x40e0b28167022a 0x16c2085c20b05bd)) (q (w 0xfc00140c18182 0xee01d8002807f 0x12e4260832d05ad 0x1552086c33d0146) (w 0x89c00582ad0036 0x2c4049803d042a 0x4340688453086e 0xb0413c400b8dfe)))) (q (q (q (w 0x3fa04fc355013e 0x27c157832d0182 0xd5402c8278813f 0x30404b405981a6) (w 0x27c0408059055e 0x434058808f004a 0x3c2012c00b0602 0x2c415783550532)) (q (w 0x2c06080a3003a 0x31c04d80cc80b3 0xc0417b834d03c6 0x16600580b100b2) (w 0x23c2dc82990191 0x166005810d00b2 0x20627580bf0259 0x2c1a7803d01e1))) (q (q (w 0xd52047c10d011e 0xc0404780e5012e 0x2c02c80b1019a 0x1c405e80ca80b3) (w 0x2c0868059004a 0x7240d7400b8146 0x16617383fa804b 0x600083f9049d)) (q (w 0x1e2047c08d0a79 0xa017c0ad005e 0x106400140798b4a 0x10e02180028137) (w 0x49a04fc1130005 0xb42060c0df03fe 0x5cc08e40c7841a 0xaa407484028193))))) (q (q (q (q (w 0x167c103845a8197 0xb3c2cc827081a3 0x7ac00a81e50372 0x37e0de836e81a7) (w 0xca420480ef0445 0xf5406983f503d6 0x4ea069c1eb0972 0xa0401c849d0342)) (q (w 0x34e25c80d303d6 0xcb413b40e9867a 0x12e406980b702d6 0x6dc00340b781d2) (w 0xe2003c50308fe 0x23c05440d38522 0x2de05b84c0811f 0x34a074c15d0005))) (q (q (w 0x922069c05f00d6 0x6142f140ef8a92 0x9f42c1861881e3 0x12ec06282d3014e) (w 0x1b5425a84bf098a 0x1304046807f0072 0xe9405040ff80da 0x17cc015841508fa)) (q (w 0x16dc03684b5015a 0x12d403a84c1011a 0x984000407580da 0x29c03486d904fa) (w 0x1b5407f807500a2 0x11e4046807f0072 0x1b425a84c1097e 0x16f4321828c8003)))) (q (q (q (w 0x60c01084bb05ae 0x2dc25c80010982 0x3c423e80b48043 0xac09084150006) (w 0x17c36680ab0bd6 0x12d400080210152 0x12e405b84c100da 0xa0425b82148003)) (q (w 0x23400084b9016e 0x12ec062808e8043 0xb52028c03900d6 0xc6c15382570daa) (w 0x37c035832d0632 0x8401c80510982 0x2dc26284b9011a 0x2a4010c001093a))) (q (q (w 0xafc198844880a3 0x76425d82530c02 0xaac21682e70602 0xd7c028805f00c2) (w 0x127425c80b70502 0x127401081050002 0x16bc0e140018002 0x170c14e402183b2)) (q (w 0x30c04340518306 0x1302034c0b70002 0x1a4051832d04ee 0x592000c0010972) (w 0x3ba034c02b01ae 0x32a036c039003a 0x1a4056407581c6 0x6bc0c7805480d3))))))) (q (q (q (q (q (q (w 0xce07c80330362 0x8ac0ec819d0041 0xcc05640218386 0x42400140338152) (w 0x1fe07d800280ab 0xa043c1370005 0x4cc001408f82be 0x29e08080028143)) (q (w 0xa055c15b0005 0x10400140b582b2 0x2de07e80028083 0xa062c1750005) (w 0x4a400140cb82e6 0x37e2d3800281af 0xa071c5770005 0x19ec00140ef8cd6))) (q (q (w 0x3ee214800281e3 0xa07ec5530005 0x122c00140ff827a 0x41624d80028203) (w 0xa084c3770005 0xb14001410d839e 0x44e34a8002821f 0xa08ac4750005)) (q (w 0xf94001411f8ce6 0x4960da80028243 0xa093c1910005 0x30400140198032) (w 0x4a612180028183 0xa08ec11d0005 0x1a400141038206 0xe064800280d3)))) (q (q (q (w 0x117a064c00b0071 0x1d41e840018002 0x4ae02f82e480eb 0x2010c1610041) (w 0x7ac02a400180a6 0x8c402681ee80a7 0x36618380d8809b 0x204ec09d0001)) (q (w 0x61c000412d838e 0x4ce09c80008263 0x204ac0950001 0x7b400040938126) (w 0x4e60f88000826f 0x209dc1f30001 0x284000413d8312 0x4fe0ff80008143))) (q (q (w 0x20a0c63d0001 0x1e400041438c56 0x3ee07d800080f3 0x20a8c6b10001) (w 0x4040004159852e 0x42608480008203 0x20adc2c30001 0x43c000415d859a)) (q (w 0x45608a8000821f 0x20afc2bd0001 0x440004047808e 0x16e02d80008023) (w 0x2092c1250001 0x9c000416185b2 0x49e0938000804f 0x20b1c4950001))))) (q (q (q (q (w 0x15c00040198032 0x5360a6800080af 0x2060c0c10001 0x4a400040eb81d6) (w 0x27e04f80008253 0x2021c0430001 0x37c07940018096 0x1e60b180790097)) (q (w 0x1da06fc02b01d1 0x26413280f30482 0x1ec11281c3027e 0xf42e3806f0ada) (w 0x2540c181390522 0xd7c0cd8205018e 0x6c201ec0a1025a 0x1de035840501be))) (q (q (w 0x5fc03b81f50b21 0x11bc00685d10272 0x28401e8039095e 0x4b437b403d825a) (w 0x4f4006403d807a 0x76c03f801080ef 0x4b403b803c80f7 0x1fe00b8128807b)) (q (w 0x7d4244803b0835 0xf403f809f021e 0x38204cc03d09fa 0xf427b80990186) (w 0x37e01f81008133 0x2ac07981d70021 0x4ba055c07b01ae 0x13f4023808701d6)))) (q (q (q (w 0xf427b8099007a 0x9c2ac80c081af 0x1ec06b800b08a6 0x9e01e809907aa) (w 0xf6194820d0631 0x80c2ee80e7023d 0x1e400d831b065a 0x3ec050813b02c6)) (q (w 0x26627e807b804e 0xe5c0f440c1810e 0x4ac27380ac81af 0x86c11a84ef00d2) (w 0xa404e80fd074a 0x7d40bf811d0b9a 0x7f404f802b0272 0x30409d807b00aa))) (q (q (w 0x7741aa4069804e 0x18bc037830101aa 0x10c2774097812e 0x48401480970072) (w 0x7f403480b50bba 0x1ec013809f00aa 0x30409c81f50276 0x23a021c07b09fa)) (q (w 0x3ca02ac1170222 0x10a001c003018a 0x1fc0214069812a 0x1ee06b81368087) (w 0x10e021806909f9 0xc20b80bb0835 0x13ec0d880f5011e 0x5fc04380090192)))))) (q (q (q (q (q (w 0xc03580e08007 0x4540b1809d0056 0x10c00480c9013e 0x28a001c12d010e) (w 0xe02180030ab2 0x24c27e40698132 0x10c00180690146 0x574001c02707a6)) (q (w 0x1a604a8043810e 0x44c0ea814701e5 0x10c092808702b2 0x180c280407f8006) (w 0x11c01c84fb0452 0x14040e98022812f 0x7d404b807f00e2 0xd5c2ac815907a6))) (q (q (w 0xc01380690b32 0x1ea011c043010e 0xd7c001813d049a 0x9c1e980a10046) (w 0x8e050813a8007 0x11bc25785a30879 0x1cc1a88085088a 0x85418d832b00ba)) (q (w 0x5fc27e83d5007a 0x161c011813100a6 0xc03c801b027e 0xa2013c0a10272) (w 0x5a41ea85cd0b42 0x4c401380f301c6 0x1e400c81390046 0x24200cc0030142)))) (q (q (q (w 0x3140c680cd0bb6 0x38c07880550242 0x28c09f80f3016e 0x4e400c80b10016) (w 0xc01180a10262 0x8e02f81ac8033 0xc029811b0031 0x4f405081268033)) (q (w 0x66001801901fe 0x9e25385950941 0xfe06f803f0095 0x176c112815704e5) (w 0xe3407881fb079e 0x57c1d1810d0136 0x4c00d8139027e 0x1041e9803b0542))) (q (q (w 0x10e00180790276 0xb7c0e181fd0a6d 0x15611280030216 0xdf411782510385) (w 0xc0ab827300aa 0x7dc017806480ab 0xf34044846f0cce 0x8cc310800f033e)) (q (w 0xa9c190821b004e 0x1a840a1831b05de 0x15403984fd0072 0x1774073814b011e) (w 0xa8402180dd0406 0x10401d801b0026 0x4ec029801907a6 0xc05080790272))))) (q (q (q (q (w 0x4e00b804a801f 0x13200dc13f0211 0x7dc0544027802e 0x141e383c90822) (w 0x4142bf837d0c82 0x25400f85b908ce 0x6c06e80270242 0xf4c01f801301ce)) (q (w 0x3c04680030032 0x16c24640058142 0x3bc06582cb012a 0x3c00c83d30026) (w 0xf4c37b80050142 0x1600180530032 0x46c00280a102c5 0x572002c00300a6))) (q (q (w 0x440eb81030156 0x140018019014e 0x440eb8103002e 0xc00280a70032) (w 0x54c29f80da8007 0xe72002c16d0a96 0xa007c25d0266 0x17c02c40118cc6)) (q (w 0xa2c331864704f6 0x4e40a586548027 0x50404a8133001e 0xdc03e8662801f) (w 0x94218401782da 0x1bc00a40198d96 0x6e2a28002802b 0x5e02380170005)))) (q (q (q (w 0x7e21881c90941 0x175400185450022 0x5621b801503ee 0x15c11081bb01ed) (w 0x28c0668093065a 0x9602481eb0162 0x541e984450036 0x9e21b801a802b)) (q (w 0x60c15580830a15 0xdc008805f029e 0x1172017c01f0006 0xbc01dc4270392) (w 0x137a013c437004e 0xc33184a10066 0x1174059846c805f 0xea017c003005e))) (q (q (w 0x7dc017801f0022 0x7e00a8437004e 0x18c013c04f0949 0xbe001866303ce) (w 0x128426f81e70065 0x5400f8003005e 0x7dc0288466805f 0x11b407c81af00be)) (w 0x7c001802f08ba 0xbc01d403f802a 0x2f807e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1925351),(1,46),(2,8486430115488881565738),(3,8265069139324829958175),(4,12214255649),(5,1761313),(6,1917106),(7,1925339),(8,43432857034774),(9,7932536844292825808927),(10,1058472919850991768),(11,12281184287),(12,569514684466284512714376470550),(13,458784),(14,1794255),(15,1058469071560294552),(16,968387733029593238),(17,83016886444082),(18,1058472921125814305),(19,14429896758),(20,123707273224246),(23,1058459174344785952),(24,79170139185167),(25,3800277003004344000534),(28,1753174),(30,123709756711066),(34,129207314784413),(35,1499214),(36,129208120254682),(39,120410953138230),(54,66196584650086154148167712),(56,123709487775768),(58,31133049944360136996962310),(59,1917111),(64,1116992772810154017),(69,66196436693304503045455903),(73,14698127515),(81,1277985),(82,123159195017249),(89,463901551636111382),(92,136349642858526),(99,136904366055637),(100,704545),(103,123705259139102),(104,255041944258718492997242314766),(105,986372984480718871),(108,1121523315238363289),(114,8302021240248908120221),(117,12282314909),(118,15503909014),(131,8634003993859979468822),(140,1035907085977788447),(153,1925291),(154,1040398038134611990),(157,11946770586),(161,14698561738),(162,9150621006135801724958),(164,1116976276444995614),(166,5681989021408919035935),(168,15772377298),(173,1540279),(176,15772377271),(184,3800421123141765816351),(187,126454038577185),(192,1058459725644046478),(193,14698602707),(219,1008919572671488015),(223,1117021354139705376),(225,14228750536),(226,136349643374625),(230,4464575984431777832985),(232,129207784415402),(245,15772475619),(251,117659959230487),(256,123709622419609),(268,120960977551517),(284,15101190289),(291,129208187412678),(316,123709286916241),(355,1058466322848104590),(356,544992736429137958),(365,819740897712660512),(431,15705358563),(523,113259361976353),(539,15033630753),(546,136351656902713),(557,391843957598109727),(619,1058472370632253585),(628,66524144853024),(680,66527366414392),(708,1035947773276839975),(713,1117005969499996217),(735,12683960352),(741,14765744338),(746,15772475422),(790,30239724142617),(812,3154460686),(813,8486511180284925698087),(817,355810211233259542),(818,3154427918),(864,1892382),(876,463918595744325646),(879,113256207884318),(880,123159127375905),(889,128657893105695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2563737,get4 s2563737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2563737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xf4c22280b302ed 0xbc005800903ee 0x560018015003e 0x7ac0ad813303a1) (w 0xbe2df815a803f 0xee00a8003086e 0xec00b80cf0035 0xdc32c403f802a)) (q (w 0x3ac0918003008e 0x2e40a485508083 0xf4c0e281770082 0xec01f80c90146) (w 0x13a00ac015003e 0x13f4076817f0046 0x12bc21e81c9001a 0x8e3168002803f))) (q (q (w 0x5400f403b886e 0xfe0838002803f 0x10dc00a801f03ee 0x198c030843c803f) (w 0x5427080270006 0x7dc0084027886e 0x4400c84a08023 0xc00f802703ee)) (q (w 0xec22e4011886e 0x12ba008c011084e 0x1c400180150c5a 0x5401f40118022) (w 0x10f2008c01103ee 0x11bc00a8011017a 0xbc0014011802a 0x5403b80108033)))) (q (q (q (w 0x560c181508023 0xb6a00fc01d0021 0x8c21a40278052 0x9d4023801f094a) (w 0x4d428d401f8022 0xa601984fa8047 0x2f421b80250879 0x5c40bb4025803e)) (q (w 0x240648003004a 0x7c21b83d3088a 0x960088275008e 0x109c36081cd02ed) (w 0x241e981c5004a 0xc00f80c9086e 0x460088275008e 0xc00d86630b25))) (q (q (w 0xc00984d88037 0x1e2338003000e 0xca009c6650005 0x106c0c0802100be) (w 0x13ec009802b005a 0x129400880030b12 0x1e000800f000e 0x129403580290005)) (q (w 0x400780070072 0x6a003c00f08ce 0x13a4280401380d6 0xe403580328037) (w 0x1c00b8466803f 0x3e1e98007801e 0xe400e80270026 0x4e0038003002a))))) (q (q (q (q (w 0x3c009801b0005 0x512007c013094a 0x1c00e83d3002a 0x11742ea846d01f2) (w 0x3c2338003001e 0x5c0b08466800f 0x6dc0aa4007800e 0x294163400f8006)) (q (w 0x4e00380a30126 0x196c0b6800f09ee 0xc00380010186 0x4ec09180048003) (w 0x5fc2ea80930006 0xc23680f90362 0x19c03a40058baa 0x1b7c36c8035000a))) (q (q (w 0x242ea846d0192 0x1b8400380a30006 0x423480070026 0x3aa000c00108ce) (w 0xf4c00040058266 0x3e00380a3000a 0x105c01886d90231 0x8ec1448279048e)) (q (w 0x95c0e180e5048a 0x11410c803d0402 0x2c4001832d0126 0x4400280010192) (w 0x532009c0070146 0x5b40578209011a 0x145c26f81cb006e 0x12400180c900d6)))) (q (q (q (w 0x24000800f0026 0x5600380a3000a 0x3e4064803701a1 0x6e1c482c8802f) (w 0x5407c801709ca 0x14004800f0006 0x107a00ac0070146 0x2fc024800b09ae)) (q (w 0x116c11c80808017 0x4c00a800b01f2 0x406480090006 0x3c00380a3000a) (w 0x11cc07c801a8003 0x3c00085d508da 0x1c05180050012 0x22c00140018006))) (q (q (w 0x4406c818309c2 0x740358106800b 0x141c00280390006 0x50c133833e800b) (w 0x7c06381830b96 0x14001835f0a2a 0xc0198514800f 0x14003809301a6)) (q (w 0x1600084af0002 0x11bc002800109f9 0xc0df80058002 0x13c03640078002) (w 0x1c00284b1094e 0x146a002c007094a 0x6400240078396 0x1400086f2800b)))))) (q (q (w 0x6fa002c00108de 0x12bc002800307a6 0xf4c002400b8002 0x240038022800b) (w 0x1ac00280010016 0x1600580c90012 0x14540bf80f90361 0x1ac0008003001a)) (q (w 0x1400580c90012 0x403b800108de 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h32 h56 h61 h62 h69 h79 h95 h96 h120 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2563737 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1548 u96 96) u126 126),Z3773,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z612,(R (R Z2005 u111 111) u119 119),(R Z4011 u57 57),Z612⟩,⟨Z961,Z2256,(R Z4131 u45 45),Z961⟩,⟨(R (R Z1260 u29 29) u57 57),(R (R Z2642 u119 119) u123 123),(R (R Z1260 u29 29) u57 57),(R (R Z1260 u29 29) u57 57)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 Z1740 98),(R Z3915 u57 57),(R u69 (R u65 Z239 65) 69)⟩,⟨Z721,(R Z2061 u120 120),Z4038,Z721⟩,⟨Z1021,Z2329,Z1021,Z1021⟩,⟨(R u82 Z1329 82),(R (R Z2800 u120 120) u126 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1829 98),Z3938,(R u69 Z342 69)⟩,⟨Z786,(R u98 Z2152 98),(R (R Z4060 u29 29) u53 53),Z786⟩,⟨(R u82 Z1103 82),Z2435,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R u34 Z1906 34),(R Z3967 u79 79),Z518⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2219 u111 111) u123 123),(R Z4109 u53 53),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1178 u119 119),(R (R Z2538 u81 81) u97 97),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1440,Z3388,Z1440,Z1440⟩⟩⟩,⟨⟨⟨Z184,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3866,Z184⟩,⟨Z616,Z2011,Z4022,Z616⟩,⟨Z970,Z2262,(R Z4138 u57 57),Z970⟩,⟨Z1274,(R u56 Z2652 56),Z1274,Z1274⟩⟩,⟨⟨Z288,Z1763,Z3922,Z288⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R (R Z2089 u45 45) u57 57),Z4042,(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R u69 Z1052 69),Z2356,(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨Z1341,Z2947,Z1341,Z1341⟩⟩,⟨⟨Z401,(R u98 Z1840 98),(R Z3945 u29 29),Z401⟩,⟨(R u32 Z791 32),(R u98 Z2161 98),(R Z4083 u45 45),(R u32 Z791 32)⟩,⟨(R u82 Z1115 82),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1400 32),(R u128 Z3110 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z530,(R u98 Z1937 98),(R Z3972 u79 79),Z530⟩,⟨(R u82 Z907 82),Z2224,Z4115,(R u82 Z907 82)⟩,⟨Z1182,(R u98 (R u82 Z2583 82) 98),Z1182,Z1182⟩,⟨Z1481,Z3525,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u34 (R u1 Z1663 1) 34),Z3900,(R (R Z191 u66 66) u67 67)⟩,⟨(R u69 Z653 69),Z2039,Z4026,(R u69 Z653 69)⟩,⟨(R u82 Z999 82),Z2271,(R Z4148 u57 57),(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),(R Z2696 u120 120),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z310,Z1789,Z3928,Z310⟩,⟨Z777,Z2102,Z4048,Z777⟩,⟨(R u69 Z1059 69),Z2364,(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2961 u123 123) u125 125),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z417 1),Z1881,(R Z3951 u45 45),(R u1 Z417 1)⟩,⟨(R u32 Z797 32),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z4093 u53 53),(R u32 Z797 32)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u128 Z2477 128),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1412 32),(R u62 (R u61 Z3184 61) 62),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u98 Z1950 98),(R (R Z3978 u57 57) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z914 82),Z2230,(R Z4119 u53 53),(R u82 Z914 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3635,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u34 (R Z1729 u2 2) 34),Z3907,(R u69 (R u65 Z232 65) 69)⟩,⟨Z713,Z2046,(R Z4031 u57 57),Z713⟩,⟨(R u82 Z1009 82),(R (R Z2325 u111 111) u125 125),(R (R Z4159 u53 53) u57 57),(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z321 u5 5),Z1799,Z3933,(R Z321 u5 5)⟩,⟨Z781,(R u34 Z2128 34),(R (R Z4055 u29 29) u45 45),Z781⟩,⟨(R u69 Z1069 69),(R Z2378 u126 126),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1381,Z2995,Z1381,Z1381⟩⟩,⟨⟨Z498,(R u69 Z1893 69),Z3959,Z498⟩,⟨Z821,Z2200,(R Z4104 u45 45),Z821⟩,⟨Z1161,(R Z2511 u53 53),Z1161,Z1161⟩,⟨Z1428,Z3321,Z1428,Z1428⟩⟩,⟨⟨Z595,(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z3985 u29 29),Z595⟩,⟨Z935,Z2252,(R Z4126 u45 45),Z935⟩,⟨(R (R Z1232 u96 96) u120 120),Z2623,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3665,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1552 u96 96) u126 126),Z3774,(R u1 Z99 1)⟩,⟨Z613,(R (R Z2008 u111 111) u119 119),Z4017,Z613⟩,⟨(R (R Z964 u67 67) u81 81),Z2257,Z4133,(R (R Z964 u67 67) u81 81)⟩,⟨Z1262,(R (R Z2645 u119 119) u123 123),Z1262,Z1262⟩⟩,⟨⟨(R u69 Z244 69),(R u98 Z1742 98),Z3916,(R u69 Z244 69)⟩,⟨Z722,(R Z2062 u120 120),Z4039,Z722⟩,⟨Z1023,(R u62 Z2341 62),Z1023,Z1023⟩,⟨(R u82 Z1331 82),(R (R Z2801 u120 120) u126 126),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R u98 Z1836 98),(R Z3940 u79 79),(R (R Z351 u67 67) u79 79)⟩,⟨(R u32 Z787 32),(R u98 Z2154 98),(R (R Z4062 u29 29) u57 57),(R u32 Z787 32)⟩,⟨(R u82 Z1107 82),Z2446,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1394,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1394,Z1394⟩⟩,⟨⟨Z519,(R u34 Z1910 34),(R Z3969 u79 79),Z519⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2221 u111 111) u123 123),(R Z4111 u57 57),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2539 u81 81) u97 97),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1442 u96 96),Z3488,(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨Z185,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z3895,Z185⟩,⟨Z617,(R u56 Z2019 56),Z4023,Z617⟩,⟨(R u18 Z972 18),Z2265,Z4139,(R u18 Z972 18)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2681,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z300,Z1777,Z3923,Z300⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z2091,Z4043,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1053,Z2357,Z1053,Z1053⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2958,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z402,(R u98 Z1841 98),Z3947,Z402⟩,⟨(R u32 Z793 32),(R u98 Z2163 98),Z4085,(R u32 Z793 32)⟩,⟨(R u82 Z1120 82),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1401 32),(R u128 Z3114 128),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z531,(R u98 Z1942 98),(R Z3974 u79 79),Z531⟩,⟨(R u82 Z909 82),Z2226,Z4116,(R u82 Z909 82)⟩,⟨(R u32 Z1190 32),(R u98 (R u82 Z2586 82) 98),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1490,Z3560,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u34 (R u1 Z1666 1) 34),Z3901,(R u69 (R u65 Z221 65) 69)⟩,⟨Z654,Z2041,Z4027,Z654⟩,⟨(R u82 Z1000 82),Z2307,Z4150,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R Z2699 u120 120),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z317,(R (R Z1794 u67 67) u97 97),Z3929,Z317⟩,⟨Z778,(R (R Z2112 u73 73) u97 97),(R Z4051 u29 29),Z778⟩,⟨(R u69 Z1063 69),Z2368,(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨Z1369,(R (R Z2964 u123 123) u125 125),Z1369,Z1369⟩⟩,⟨⟨(R u1 Z421 1),Z1886,Z3952,(R u1 Z421 1)⟩,⟨Z814,(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z4097 u57 57),Z814⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u128 Z2478 128),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1413 32),(R u128 (R u127 Z3296 127) 128),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1955,(R Z3979 u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2231,(R Z4121 u57 57),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1211,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1211,Z1211⟩,⟨(R (R Z1499 u95 95) u125 125),Z3637,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u98 Z1735 98),(R Z3908 u45 45),(R u69 (R u65 Z233 65) 69)⟩,⟨Z716,Z2052,Z4032,Z716⟩,⟨(R u82 Z1010 82),(R (R Z2326 u111 111) u125 125),(R Z4160 u53 53),(R u82 Z1010 82)⟩,⟨(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1826 98),Z3934,(R u69 Z329 69)⟩,⟨Z782,(R u98 Z2145 98),(R Z4056 u29 29),Z782⟩,⟨(R Z1071 u81 81),(R Z2379 u126 126),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3016 u126 126),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u69 Z1894 69),(R Z3963 u79 79),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z826 u79 79) u96 96),Z2205,Z4105,(R (R Z826 u79 79) u96 96)⟩,⟨Z1167,(R (R Z2513 u53 53) u57 57),Z1167,Z1167⟩,⟨Z1429,Z3325,Z1429,Z1429⟩⟩,⟨⟨Z596,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3989,Z596⟩,⟨Z948,Z2253,(R Z4127 u45 45),Z948⟩,⟨(R (R Z1233 u96 96) u120 120),Z2630,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3703,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1618 32),Z3823,(R u1 Z100 1)⟩,⟨Z614,(R (R Z2009 u111 111) u119 119),(R Z4018 u29 29),Z614⟩,⟨(R (R Z966 u67 67) u81 81),Z2258,Z4135,(R (R Z966 u67 67) u81 81)⟩,⟨Z1265,(R (R Z2646 u119 119) u123 123),Z1265,Z1265⟩⟩,⟨⟨(R u69 Z275 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3918,(R u69 Z275 69)⟩,⟨Z723,(R Z2063 u120 120),(R Z4040 u45 45),Z723⟩,⟨(R (R (R Z1048 u5 5) u29 29) u53 53),(R u62 Z2343 62),(R (R (R Z1048 u5 5) u29 29) u53 53),(R (R (R Z1048 u5 5) u29 29) u53 53)⟩,⟨(R u82 Z1332 82),(R (R Z2805 u120 120) u126 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z392,(R u98 Z1837 98),Z3943,Z392⟩,⟨Z788,(R u98 Z2157 98),(R Z4063 u29 29),Z788⟩,⟨(R u82 Z1109 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),(R u128 Z3108 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z522,(R u98 Z1932 98),(R Z3970 u79 79),Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2222 u111 111) u123 123),Z4112,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1478,Z3496,Z1478,Z1478⟩⟩⟩,⟨⟨⟨Z187,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z3896,Z187⟩,⟨Z618,(R u56 Z2021 56),(R Z4024 u45 45),Z618⟩,⟨(R u82 Z997 82),Z2267,(R Z4144 u53 53),(R u82 Z997 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2682,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z308,Z1778,(R Z3924 u29 29),Z308⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z2093,Z4044,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨(R u69 Z1057 69),Z2359,(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2959 u123 123) u125 125),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z403,Z1852,Z3949,Z403⟩,⟨(R u32 Z794 32),Z2170,Z4087,(R u32 Z794 32)⟩,⟨(R u82 Z1121 82),(R u128 Z2473 128),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1404,(R u128 Z3115 128),Z1404,Z1404⟩⟩,⟨⟨Z548,(R u98 Z1943 98),(R Z3975 u79 79),Z548⟩,⟨(R u82 Z910 82),Z2228,Z4117,(R u82 Z910 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u98 (R u82 Z2587 82) 98),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3613,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u34 (R u1 Z1668 1) 34),(R Z3902 u29 29),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u69 Z664 69),Z2042,Z4028,(R u69 Z664 69)⟩,⟨(R u82 Z1007 82),Z2309,(R Z4153 u53 53),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),Z2736,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z319,(R (R Z1795 u67 67) u97 97),(R Z3930 u45 45),Z319⟩,⟨Z779,(R (R Z2114 u73 73) u97 97),(R Z4053 u29 29),Z779⟩,⟨Z1064,Z2370,Z1064,Z1064⟩,⟨Z1370,Z2965,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z423 1),(R u69 Z1888 69),(R Z3956 u53 53),(R u1 Z423 1)⟩,⟨Z816,(R (R (R Z2196 u47 47) u59 59) u171 171),Z4099,Z816⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2483 u111 111),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1423,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z1423,Z1423⟩⟩,⟨⟨Z572,Z1958,Z3981,Z572⟩,⟨Z917,Z2233,Z4122,Z917⟩,⟨Z1214,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1214,Z1214⟩,⟨Z1500,Z3639,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u98 Z1736 98),Z3909,(R u69 (R u65 Z237 65) 69)⟩,⟨Z718,Z2055,(R Z4034 u29 29),Z718⟩,⟨(R u82 Z1011 82),(R Z2327 u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1827 98),(R Z3935 u53 53),(R u69 Z330 69)⟩,⟨(R u32 Z783 32),(R u98 Z2148 98),(R Z4058 u29 29),(R u32 Z783 32)⟩,⟨Z1076,(R Z2380 u126 126),Z1076,Z1076⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3017 u126 126),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u69 Z1898 69),(R Z3964 u79 79),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z827 u79 79) u96 96),Z2211,Z4107,(R (R Z827 u79 79) u96 96)⟩,⟨(R Z1176 u95 95),Z2525,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1430,Z3327,Z1430,Z1430⟩⟩,⟨⟨Z606,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3995,Z606⟩,⟨Z950,Z2254,(R (R Z4128 u45 45) u53 53),Z950⟩,⟨(R (R Z1234 u96 96) u120 120),Z2636,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1532,Z3706,Z1532,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u32 Z1623 32),Z3854,(R u1 Z102 1)⟩,⟨Z615,(R (R Z2010 u111 111) u119 119),Z4020,Z615⟩,⟨(R (R Z967 u67 67) u81 81),Z2259,(R Z4136 u53 53),(R (R Z967 u67 67) u81 81)⟩,⟨Z1268,Z2647,Z1268,Z1268⟩⟩,⟨⟨(R u69 Z282 69),Z1746,(R Z3919 u79 79),(R u69 Z282 69)⟩,⟨Z735,Z2064,Z4041,Z735⟩,⟨Z1051,(R u62 Z2345 62),Z1051,Z1051⟩,⟨(R u82 Z1334 82),Z2946,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z400,(R u98 Z1839 98),Z3944,Z400⟩,⟨(R u32 Z789 32),(R u98 Z2160 98),Z4079,(R u32 Z789 32)⟩,⟨(R u82 Z1113 82),(R (R (R Z2458 u47 47) u64 64) u176 176),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1399 32),(R u128 Z3109 128),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z528,(R u98 Z1936 98),(R (R Z3971 u45 45) u79 79),Z528⟩,⟨(R u82 Z906 82),Z2223,(R Z4114 u45 45),(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1479,Z3517,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R Z3897 u79 79),(R (R Z190 u66 66) u67 67)⟩,⟨(R u69 Z652 69),(R u56 Z2031 56),Z4025,(R u69 Z652 69)⟩,⟨(R u82 Z998 82),Z2269,(R Z4147 u57 57),(R u82 Z998 82)⟩,⟨(R u18 Z1290 18),Z2693,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z309,Z1780,Z3926,Z309⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2096,(R Z4045 u53 53),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1058,Z2362,Z1058,Z1058⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2960 u123 123) u125 125),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z405,(R (R (R Z1877 u5 5) u45 45) u53 53),Z3950,Z405⟩,⟨(R u32 Z796 32),(R (R (R Z2191 u47 47) u59 59) u171 171),Z4091,(R u32 Z796 32)⟩,⟨Z1135,(R u128 Z2475 128),Z1135,Z1135⟩,⟨(R u32 Z1407 32),(R Z3121 u123 123),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u98 Z1948 98),(R (R Z3976 u53 53) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z912 82),Z2229,Z4118,(R u82 Z912 82)⟩,⟨(R u56 Z1192 56),Z2594,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3632,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u34 (R u1 Z1669 1) 34),Z3906,(R u69 (R u65 Z231 65) 69)⟩,⟨Z707,Z2044,(R Z4029 u53 53),Z707⟩,⟨(R u82 Z1008 82),(R (R Z2323 u111 111) u125 125),Z4156,(R u82 Z1008 82)⟩,⟨(R u82 Z1319 82),Z2745,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z320,(R (R Z1796 u67 67) u97 97),Z3931,Z320⟩,⟨(R u32 Z780 32),(R (R Z2115 u73 73) u97 97),(R Z4054 u29 29),(R u32 Z780 32)⟩,⟨(R u69 Z1065 69),(R Z2376 u126 126),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1375,Z2994,Z1375,Z1375⟩⟩,⟨⟨Z497,Z1892,(R Z3958 u57 57),Z497⟩,⟨Z818,Z2198,Z4103,Z818⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2488,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1424,Z3317,Z1424,Z1424⟩⟩,⟨⟨Z594,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3983,Z594⟩,⟨Z922,Z2250,(R Z4124 u45 45),Z922⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3661,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1739 98),Z3912,(R u69 (R u65 Z238 65) 69)⟩,⟨Z719,(R Z2058 u120 120),Z4036,Z719⟩,⟨(R u82 Z1012 82),(R (R Z2328 u111 111) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1328 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z336,(R u98 Z1828 98),(R Z3937 u57 57),Z336⟩,⟨(R u32 Z785 32),(R u98 Z2151 98),(R Z4059 u29 29),(R u32 Z785 32)⟩,⟨(R u18 Z1081 18),(R Z2381 u126 126),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3071,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,Z1905,(R (R Z3965 u29 29) u79 79),Z512⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2217 u111 111) u123 123),Z4108,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2537 u81 81) u97 97),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1436,Z3328,Z1436,Z1436⟩⟩,⟨⟨Z607,Z1991,Z3999,Z607⟩,⟨Z952,Z2255,(R (R Z4130 u45 45) u57 57),Z952⟩,⟨Z1235,(R (R Z2641 u119 119) u123 123),Z1235,Z1235⟩,⟨Z1534,Z3756,Z1534,Z1534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
