import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3506547) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 119860459298954) (lf 1908841)) (node (node (lf 112710479126669) (lf 100067235512366) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 8855446076609772716176) (lf 134156727763122)) (node (node (lf 47832447000599) (lf 133055537627226) (lf 47832447000599) (lf 47832447000599)) (lf 16711590041) (lf 48934106603545) (lf 3187075)) (node (lf 121506572230805) (lf 1581121) (lf 123709890977949) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 14832738445) (lf 1117020816129196200)) (node (node (lf 5301985295) (lf 123157516910646) (lf 5301985295) (lf 5301985295)) (lf 63225610002451) (lf 120410819158163) (lf 139104933028053)) (node (node (lf 963870386017198226) (lf 2031736) (lf 963870386017198226) (lf 963870386017198226)) (lf 1414163272303001626) (lf 119311441764505) (lf 3457297)) (node (lf 1288081172219478030) (lf 1630279) (lf 9298167940976811278492) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 26941189316623) (lf 13893165199) (lf 1974447)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 7852466261) (lf 136905574121688)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 1794139) (lf 3195173)) (node (lf 1482921) (lf 963883583378350214) (lf 12987084341976450695256) (lf 3211609))) (node (node (node (lf 10403029131) (lf 136349643374616) (lf 10403029131) (lf 10403029131)) (lf 35737416622097) (lf 123709085573325) (lf 132507057660081)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 12617996333166656897046) (lf 139104597278908)) (node (lf 120407060603019) (lf 139101174472891) (lf 1810525) (lf 3522863)) (node (lf 127005875364007) (lf 14027399305) (lf 1884387) (lf 3309923)))) (node (node (node (node (lf 9799024774) (lf 3424633) (lf 9799024774) (lf 9799024774)) (lf 1342097980676988938) (lf 6241787981) (lf 66528037642313)) (node (node (lf 1171471) (lf 119858445107246) (lf 1171471) (lf 1171471)) (lf 132504104607889) (lf 63228026200147) (lf 68727597867123)) (node (node (lf 5838659591) (lf 1835104) (lf 5838659591) (lf 5838659591)) (lf 16711491737) (lf 66526426882121) (lf 3285391)) (node (lf 6936696433977169445004) (lf 175930450911280) (lf 121510733389981) (lf 3506497))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 44535523139599) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 133053121708086) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 133605361344659) (lf 1135041812513849524)) (node (node (lf 48929945346069) (lf 138554572243056) (lf 48929945346069) (lf 48929945346069)) (lf 103916399648923) (lf 136903762043081) (lf 3211543)) (node (lf 106113677893777) (lf 12027664488512367419398) (lf 6510338135) (lf 3490127))) (node (node (node (lf 900812294652502150) (lf 95667712540696) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899384334) (lf 62127843434573) (lf 131956832059566)) (node (node (lf 7674638256168252833928) (lf 119859653066816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 16443416787) (lf 68726792364093)) (node (lf 3959660571) (lf 68723570860077) (lf 12765570287955625001034) (lf 3326245)) (node (lf 30239724216359) (lf 1646665) (lf 123709890961569) (lf 3490139))) (node (node (node (lf 11476787339) (lf 102265050841116) (lf 11476787339) (lf 11476787339)) (lf 35737416572945) (lf 132506252353743) (lf 64329148424243)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (lf 100617260679318) (lf 119311441748119) (lf 25636634718)) (node (lf 837755303000948874) (lf 139100906021037) (lf 53332555816989) (lf 3309875)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 57731273252903) (lf 3342697)))) (node (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 14027432139) (lf 136904835915977)) (node (node (lf 5301739535) (lf 133052584837166) (lf 5301739535) (lf 5301739535)) (lf 8855301943827497320592) (lf 63228026183699) (lf 68727597867061)) (node (node (lf 118207768879251) (lf 138553498501216) (lf 118207768879251) (lf 118207768879251)) (lf 1116998272919339160) (lf 66526426865689) (lf 3449251)) (node (lf 8117414155484147122316) (lf 12953460897) (lf 139103322218701) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 12322848423588720623630) (lf 139104396091565)) (node (node (lf 927837190414786698) (lf 113262180548666) (lf 927837190414786698) (lf 927837190414786698)) (lf 133603213631667) (lf 1089990970819895442) (lf 13872528070710125199448)) (node (lf 88520954929301) (lf 103366643826858) (lf 123709622493337) (lf 3522845)) (node (lf 123705863905425) (lf 113812943986823) (lf 6376087631) (lf 3162451))) (node (node (node (lf 2885787659) (lf 113259898847256) (lf 2885787659) (lf 2885787659)) (lf 11745452175) (lf 53331750412305) (lf 13577380161132188991536)) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (lf 2007221) (lf 14564368533) (lf 14020102025498287898684)) (node (lf 6107127827) (lf 35738221912093) (lf 121510733439179) (lf 3162411)) (node (lf 56628540203047) (lf 7047159881) (lf 1013430876934635680) (lf 3318163))) (node (node (node (lf 13624500363) (lf 119857237147676) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 132505178579089) (lf 1666395641519685682)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 12953510057) (lf 972895731106496662) (lf 8658067521)) (node (lf 981886983751221386) (lf 106115557073053) (lf 68725987057741) (lf 3506487)) (node (lf 2751782921) (lf 1486230763086635018) (lf 1612345298024710182) (lf 3375473)))) (node (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 14832771277) (lf 132506789159081)) (node (node (lf 43433863536651) (lf 105565330604086) (lf 43433863536651) (lf 43433863536651)) (lf 63225610018867) (lf 120410953392339) (lf 136905641320661)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 33539064487963) (lf 66526426767385) (lf 3383707)) (node (lf 1288081172219478030) (lf 1679561) (lf 139103053652125) (lf 3162439))) (node (node (node (lf 84122371432583) (lf 123154966773776) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 14027448523) (lf 131957301805228)) (node (node (lf 10035389090457605750796) (lf 126456320278586) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1089973376620331187) (lf 6241820755) (lf 136905641238745)) (node (lf 10805780631) (lf 1548349) (lf 136904298930329) (lf 3473695)) (node (lf 1008894837687255184) (lf 127008023109831) (lf 778319) (lf 3408215))) (node (node (node (lf 2885902347) (lf 126454038577176) (lf 2885902347) (lf 2885902347)) (lf 62125695688749) (lf 62127843418129) (lf 16175177905)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (lf 1396146124410372118) (lf 1761367) (lf 139104664395965)) (node (lf 85232590957988797898440714) (lf 95509714816837451367415836) (lf 990912328639266970) (lf 3359023)) (node (lf 10847144912192706764806) (lf 15638012103) (lf 1013430876934635680) (lf 3490145))) (node (node (node (lf 95117487743115) (lf 131951865233436) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783057) (lf 132506252353681) (lf 134706483585203)) (node (node (lf 1677910035) (lf 123159932829786) (lf 1677910035) (lf 1677910035)) (lf 16711606441) (lf 118211594469526) (lf 8657969249)) (node (lf 10478164998020038606860) (lf 139100905906333) (lf 105181121517887267174711324) (lf 3440955)) (node (lf 11879653513) (lf 120410282221707) (lf 15504007367) (lf 3506545))))) (node (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 1679437) (lf 66528037642343)) (node (node (lf 112711552966797) (lf 105564793733166) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 1728595) (lf 1099011914909499570)) (node (node (lf 3691175955) (lf 136354072559706) (lf 3691175955) (lf 3691175955)) (lf 12953395353) (lf 53332287348809) (lf 3195139)) (node (lf 121508719730843) (lf 1441222253865304112) (lf 139103053766869) (lf 3408193))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 15906480269) (lf 1117024664621220008)) (node (node (lf 81605370723237347941498886) (lf 126456051843126) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11289668611578937106450) (lf 133605361377491) (lf 139104933028021)) (node (node (lf 963870386017198214) (lf 2064508) (lf 963870386017198214) (lf 963870386017198214)) (lf 1414163272302936090) (lf 123709622509769) (lf 3522833)) (node (lf 88521223381137) (lf 56630151028807) (lf 9298154428528259072156) (lf 3359055))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 25841409253391) (lf 936862535504150670) (lf 1892559)) (node (node (lf 7674638247921714299016) (lf 138550948364346) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187605) (lf 7852499029) (lf 2072701)) (node (lf 1269787) (lf 33539064504349) (lf 51133398278219) (lf 3227941)) (node (lf 1482925) (lf 1035941177416278150) (lf 12987084341976450695248) (lf 3359067))) (node (node (node (lf 11476770955) (lf 138548666662936) (lf 11476770955) (lf 11476770955)) (lf 62126769446959) (lf 114912858316945) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 133054732320846) (lf 14161207443) (lf 14161207443)) (lf 12282388647) (lf 12617996333166656798742) (lf 139104060407996)) (node (lf 120409073885339) (lf 103916399665309) (lf 53332555817045) (lf 3211569)) (node (lf 127005875298439) (lf 15638143177) (lf 1982691) (lf 3342691)))) (node (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 1342104577746755594) (lf 7315529805) (lf 66528037642281)) (node (node (lf 1140973579) (lf 123156980039726) (lf 1140973579) (lf 1140973579)) (lf 7084346957107568115856) (lf 63228026216531) (lf 66528306159701)) (node (node (lf 5838921751) (lf 131956428636256) (lf 5838921751) (lf 5838921751)) (lf 864791196094234776) (lf 66526426882073) (lf 3293443)) (node (lf 8117288054694580748428) (lf 12953559217) (lf 139103053766813) (lf 3522881))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 44535523106831) (lf 1639371844329504812)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 102816485367955) (lf 1089990970954121427) (lf 1135043461982617780)) (node (node (lf 48929945346057) (lf 136355683172466) (lf 48929945346057) (lf 48929945346057)) (lf 103916399583387) (lf 119311441666201) (lf 3424537)) (node (lf 123705863938193) (lf 12027736546106405347334) (lf 6510338127) (lf 3539279))) (node (node (node (lf 900812294652559497) (lf 100065759117336) (lf 900812294652559497) (lf 900812294652559497)) (lf 1360112928808026126) (lf 53331750412361) (lf 1974385)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 14295916693) (lf 14020102025498824900700)) (node (lf 6107144219) (lf 68723570860061) (lf 12765570287955625000986) (lf 3162407)) (node (lf 56628003282983) (lf 5436416071) (lf 123709890896033) (lf 3539291))) (node (node (node (lf 13624270987) (lf 105563585773596) (lf 13624270987) (lf 13624270987)) (lf 62126769446953) (lf 123709085573265) (lf 63228563054643)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 12953510069) (lf 119311441649815) (lf 8658067577)) (node (lf 981870491076804746) (lf 139100906021021) (lf 68725718605853) (lf 3359031)) (node (lf 1035927981128999046) (lf 1663051) (lf 1612345848116297798) (lf 3178861)))) (node (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (lf 102266259734699) (lf 14832738507) (lf 136904835915945)) (node (node (lf 43433863553039) (lf 136351119769646) (lf 43433863553039) (lf 43433863553039)) (lf 8855301943827497287824) (lf 12470404365078758055954) (lf 13724936101522781667380)) (node (node (lf 100615582834823) (lf 1884262) (lf 100615582834823) (lf 100615582834823)) (lf 1116998272785121432) (lf 66526963769417) (lf 3482023)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 123709890863261) (lf 3227973))) (node (node (node (lf 1122313) (lf 113259361976336) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 12322848423588720590862) (lf 132507057627309)) (node (node (lf 927837190414786694) (lf 117660227125306) (lf 927837190414786694) (lf 927837190414786694)) (lf 133602945163411) (lf 1089990970954113170) (lf 1693423836756607080)) (node (lf 84122774184073) (lf 103366643826842) (lf 136903762026649) (lf 3359007)) (node (lf 123708011454617) (lf 127008023060679) (lf 778331) (lf 3293523))) (node (node (node (lf 1812062219) (lf 117657945423896) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 62127843434513) (lf 13577380161132188794928)) (node (node (lf 3422773267) (lf 136352327729216) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 16443482325) (lf 14020088509751603462204)) (node (lf 3959644171) (lf 68723839311917) (lf 121510733439131) (lf 3195179)) (node (lf 56628003266567) (lf 5973286921) (lf 123709823844512) (lf 3375457))) (node (node (node (lf 7453250302387237781643) (lf 123155772080156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 132506252353737) (lf 1666395090623021106)) (node (node (lf 954862087250813074) (lf 133055269191766) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953510041) (lf 118761685926038) (lf 8658034801)) (node (lf 1286173) (lf 139101174472877) (lf 53332555702301) (lf 3522871)) (node (lf 7046832169) (lf 1486237360156401674) (lf 15638257891) (lf 3441009)))) (node (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 15906513101) (lf 136904835670185)) (node (node (lf 3154239495) (lf 113261912113206) (lf 3154239495) (lf 3154239495)) (lf 63225878454323) (lf 133605092925651) (lf 136905641320629)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 103972048106303450790821912) (lf 3178761)) (node (lf 157236471218198) (lf 1745097) (lf 9298167940976811344076) (lf 3211591))) (node (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488486540) (lf 14027448519) (lf 138554371571884)) (node (node (lf 10035389090457605750792) (lf 1523770) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1089971177462849682) (lf 7852433491) (lf 16712114409)) (node (lf 10268893321) (lf 35738222026805) (lf 136903761928345) (lf 3490079)) (node (lf 1008911880453062808) (lf 118211393151111) (lf 1843297) (lf 3424599))) (node (node (node (lf 5033385995) (lf 1245208) (lf 5033385995) (lf 5033385995)) (lf 35737416622121) (lf 62128917192777) (lf 16175145169)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (lf 170427993702438) (lf 48934106587159) (lf 139104127525053)) (node (lf 102814874558611) (lf 106115557187765) (lf 120960977617050) (lf 3440943)) (node (lf 100617059377319) (lf 13490512009) (lf 1859683) (lf 3514795))) (node (node (node (lf 95118293049483) (lf 133051376877596) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607919) (lf 8855446076609906966728) (lf 133605898215603)) (node (node (lf 1677910023) (lf 126458467762266) (lf 1677910023) (lf 1677910023)) (lf 16711606425) (lf 1777753) (lf 8657969217)) (node (lf 88521223397517) (lf 7084401006900703232156) (lf 123709890978005) (lf 3522875)) (node (lf 15637815465) (lf 120410416439435) (lf 15504007335) (lf 3359091))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 5436448843) (lf 66527500755017)) (node (node (lf 918828891648401546) (lf 113261375242286) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607913) (lf 50033618231379) (lf 133605831098546)) (node (node (lf 5838659603) (lf 138553095848026) (lf 5838659603) (lf 5838659603)) (lf 16711688361) (lf 66526963769431) (lf 3219847)) (node (lf 121506840682637) (lf 175930450911292) (lf 121510733455517) (lf 3440961))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 7315234829) (lf 8707854109071898132620) (lf 1941613)) (node (node (lf 96216999387275) (lf 1490998) (lf 96216999387275) (lf 96216999387275)) (lf 11289920815357093109778) (lf 120410953375891) (lf 1135043461982863540)) (node (node (lf 963870385950048390) (lf 133057014022256) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414162721943142426) (lf 136904298930391) (lf 3178773)) (node (lf 106113677893785) (lf 56630687899719) (lf 9298167940976408625308) (lf 3440975))) (node (node (node (lf 756688309946753158) (lf 138548129792016) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899417126) (lf 1712209) (lf 1892527)) (node (node (lf 7674638256168252850316) (lf 113262583201856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852236853) (lf 14564368595) (lf 68727329366109)) (node (lf 1946378259) (lf 68723570860085) (lf 51133398278171) (lf 3260709)) (node (lf 12081004712) (lf 1035945575462789254) (lf 12987084341976450662480) (lf 3391835))) (node (node (node (lf 13624254603) (lf 95667980976156) (lf 13624254603) (lf 13624254603)) (lf 62125695688721) (lf 123709085573321) (lf 1990771)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (lf 12282388631) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (lf 120409073868947) (lf 139100906021045) (lf 53332555817037) (lf 3162419)) (node (lf 819750800968704134) (lf 14564270217) (lf 1892455) (lf 3424615)))) (node (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (lf 102816082665643) (lf 7315628109) (lf 13282160193960348811304)) (node (node (lf 1140973575) (lf 1425454) (lf 1140973575) (lf 1140973575)) (lf 8855301943827497320616) (lf 50033618214931) (lf 66528306159669)) (node (node (lf 84023517546404981246148614) (lf 133055940280416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1116998272919437464) (lf 66526963769429) (lf 3326211)) (node (lf 8117414157133615939732) (lf 12953559201) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 43435743043599) (lf 1639378441399271468)) (node (node (lf 113811198713999) (lf 138550679928886) (lf 113811198713999) (lf 113811198713999)) (lf 133603213615283) (lf 981902380739747986) (lf 2039929)) (node (node (lf 1261056275853262868) (lf 138555109113976) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 102816351084699) (lf 136903762043033) (lf 3490073)) (node (lf 123708011454621) (lf 12027736550504451858438) (lf 794719) (lf 3244369))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 11879702699) (lf 62127843434569) (lf 62129454063665)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 1548469) (lf 14832836821) (lf 14020102025498824900668)) (node (lf 50031738724379) (lf 35738221977629) (lf 12765570287955624935450) (lf 3211559)) (node (lf 56628540153895) (lf 5973286983) (lf 123709622460577) (lf 3244381))) (node (node (node (lf 11476885643) (lf 113260167282716) (lf 11476885643) (lf 11476885643)) (lf 62126769446929) (lf 132506252353741) (lf 1666395641519816786)) (node (node (lf 10182981059645553156114) (lf 126458199326806) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12282405017) (lf 118211661586583) (lf 8658067569)) (node (lf 981886983818403986) (lf 106115557138589) (lf 68725987057749) (lf 3408183)) (node (lf 1384489) (lf 50033081294923) (lf 1612345848116297766) (lf 3244397)))) (node (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 95669055742090) (lf 15906480331) (lf 136905372803273)) (node (node (lf 3154239499) (lf 138550143057966) (lf 3154239499) (lf 3154239499)) (lf 1466419) (lf 12470512451469814947858) (lf 13724936103172250435636)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 53332287234073) (lf 3514795)) (node (lf 1812127759) (lf 696397) (lf 139103322218653) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 12322848423038629232654) (lf 139104127393965)) (node (node (lf 927837190347636870) (lf 119859250413626) (lf 927837190347636870) (lf 927837190347636870)) (lf 133603213598867) (lf 1744981) (lf 1693423836756607064)) (node (lf 10268893333) (lf 103366643761306) (lf 136904298930377) (lf 3408159)) (node (lf 123708011454609) (lf 118210990497927) (lf 6376054863) (lf 3342675))) (node (node (node (lf 2885804043) (lf 119856968712216) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 62128917192781) (lf 13577380161131920359472)) (node (node (lf 5570256915) (lf 138551351017536) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 14832803989) (lf 139104664527069)) (node (lf 6107127819) (lf 68723839311901) (lf 120410684874907) (lf 3309867)) (node (lf 10846928735012546469894) (lf 14027399367) (lf 123709823778976) (lf 3408225))) (node (node (node (lf 9887797121270329483274) (lf 126454307012636) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751783081) (lf 123709085524113) (lf 134706483716307)) (node (node (lf 954862087519248530) (lf 136353804124246) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711688375) (lf 972895731106496662) (lf 8658034785)) (node (lf 33537051025421) (lf 139101174472861) (lf 68725987057693) (lf 3359035)) (node (lf 1384615) (lf 120410416455883) (lf 128108608643271) (lf 3457393)))) (node (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (lf 4094009387) (lf 14027432077) (lf 1117024664621465768)) (node (node (lf 5301723143) (lf 117659958689846) (lf 5301723143) (lf 5301723143)) (lf 32439284424723) (lf 118211795902611) (lf 139104664576213)) (node (node (lf 819738705199775878) (lf 1966192) (lf 819738705199775878) (lf 819738705199775878)) (lf 32439015923739) (lf 123709622509781) (lf 3244301)) (node (lf 157236471218190) (lf 1745101) (lf 8265136760400524181660) (lf 3342663))) (node (node (node (lf 110510650499207) (lf 1179664) (lf 110510650499207) (lf 110510650499207)) (lf 1433647) (lf 13893198023) (lf 1974503)) (node (node (lf 97317584773257) (lf 131953878499386) (lf 97317584773257) (lf 97317584773257)) (lf 1089973376486105234) (lf 5704933397) (lf 16712114393)) (node (lf 14563942553) (lf 35738222026797) (lf 9150562459341049888920) (lf 3522847)) (node (lf 160532187676712) (lf 127008023044231) (lf 53332555800657) (lf 3490135))) (node (node (node (lf 5033517067) (lf 131951596797976) (lf 5033517067) (lf 5033517067)) (lf 26941189333009) (lf 62128917192721) (lf 16174948529)) (node (node (lf 14161191059) (lf 126457662455886) (lf 14161191059) (lf 14161191059)) (lf 170427993702422) (lf 48934106488855) (lf 139104597410012)) (node (lf 120407060603027) (lf 106115557187757) (lf 120960977551514) (lf 3457327)) (node (lf 96218610196615) (lf 14564335817) (lf 23757373539) (lf 3539297))) (node (node (node (lf 112710479093899) (lf 136349911810076) (lf 112710479093899) (lf 112710479093899)) (lf 106114751766673) (lf 8265082710607389065360) (lf 134156727894226)) (node (node (lf 3691192343) (lf 1785946) (lf 3691192343) (lf 3691192343)) (lf 12953493657) (lf 53332287348821) (lf 8657838145)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 123709890977997) (lf 3277117)) (node (lf 1384585) (lf 119860593524939) (lf 15503777959) (lf 3391859))))) (node (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 6241755211) (lf 66527500754985)) (node (node (lf 918828892453707914) (lf 117659421818926) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 63227757764691) (lf 2007157)) (node (node (lf 3691175943) (lf 126458870415456) (lf 3691175943) (lf 3691175943)) (lf 16711688345) (lf 53332287348761) (lf 3227907)) (node (lf 121508719763613) (lf 1441222253865304112) (lf 139103053766861) (lf 3473729))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 1695823) (lf 68727060930637)) (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 102816619602099) (lf 133605092909203) (lf 1117027414004367540)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 103916399648939) (lf 123709622509721) (lf 3162391)) (node (lf 123705863938201) (lf 56630687948871) (lf 6510338139) (lf 3457359))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417102) (lf 53331750412365) (lf 1695919)) (node (node (lf 7674638256168252850312) (lf 117660629778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482931) (lf 14832804051) (lf 68727329366077)) (node (lf 1946378251) (lf 33539064438813) (lf 51133398212635) (lf 3309861)) (node (lf 1368103) (lf 1035945575865442438) (lf 123709890961617) (lf 3440987))) (node (node (node (lf 10403045515) (lf 100066027552796) (lf 10403045515) (lf 10403045515)) (lf 62126769446957) (lf 114912858284177) (lf 64329148555315)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (lf 12282290327) (lf 119311441748167) (lf 1056863)) (node (lf 120409073868939) (lf 103916399599773) (lf 68725987057755) (lf 3277107)) (node (lf 1035927981531660455) (lf 15638012041) (lf 57731273482279) (lf 3539303)))) (node (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 102815948431499) (lf 7315496973) (lf 136905372803303)) (node (node (lf 3154255887) (lf 131953073193006) (lf 3154255887) (lf 3154255887)) (lf 8855234388183685070992) (lf 63227757748243) (lf 68727597867093)) (node (node (lf 100615582834835) (lf 136354475212896) (lf 100615582834835) (lf 100615582834835)) (lf 1116992775226982552) (lf 53332287332377) (lf 3350935)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 123709890928797) (lf 3178821))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 12322848423588720623686) (lf 139104396091597)) (node (node (lf 927820697673220230) (lf 105565599039546) (lf 927820697673220230) (lf 927820697673220230)) (lf 102816619585683) (lf 1089988771796639890) (lf 66528306077785)) (node (lf 1261056275853262856) (lf 846779546229620890) (lf 136904298930389) (lf 3244315)) (node (lf 106113677861009) (lf 118211393167559) (lf 6376087639) (lf 3342673))) (node (node (node (lf 1812045835) (lf 105563317338136) (lf 1812045835) (lf 1812045835)) (lf 11745452199) (lf 62128917192783) (lf 13577380161132188991568)) (node (node (lf 3422740499) (lf 1572928) (lf 3422740499) (lf 3422740499)) (lf 1482901) (lf 16443449557) (lf 14020102025498824769596)) (node (lf 3959644179) (lf 68723839311925) (lf 12765570287405265141786) (lf 3309863)) (node (lf 30239724199943) (lf 5973352521) (lf 123709823844560) (lf 3342685))) (node (node (node (lf 13624369291) (lf 117658213859356) (lf 13624369291) (lf 13624369291)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 1666395641519816754)) (node (node (lf 86321931657363) (lf 1753174) (lf 86321931657363) (lf 86321931657363)) (lf 16711606453) (lf 118761685926086) (lf 8658067553)) (node (lf 981886983818403978) (lf 139101174472885) (lf 53332555767837) (lf 3424567)) (node (lf 3288670247) (lf 50033081278475) (lf 1612345848116068390) (lf 3309933)))) (node (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 102266259726474) (lf 13758980237) (lf 136905372803241)) (node (node (lf 5301723147) (lf 102266795671606) (lf 5301723147) (lf 5301723147)) (lf 32439284441139) (lf 12470512453668838203410) (lf 139104933028083)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487979) (lf 66526963769369) (lf 3547567)) (node (lf 157231907782670) (lf 178126521466952) (lf 139103053717661) (lf 3342661))) (node (node (node (lf 9740205152083657170950) (lf 119856431841296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906349229) (lf 114912858300615) (lf 138554573168844)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 837769598330101906) (lf 5973385299) (lf 1693423836756508760)) (node (lf 119307280507029) (lf 102816283967642) (lf 123709622395033) (lf 3440927)) (node (lf 864779649611399312) (lf 127007083520135) (lf 778327) (lf 3359063))) (node (node (node (lf 5033287691) (lf 123155503644696) (lf 5033287691) (lf 5033287691)) (lf 35737416622125) (lf 53331750395921) (lf 16175177937)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 30239992635415) (lf 16443416725) (lf 139104664527037)) (node (lf 6107389979) (lf 68723570810909) (lf 120960977617098) (lf 3326251)) (node (lf 10847144907794660253702) (lf 14564270279) (lf 123709555343520) (lf 3440993))) (node (node (node (lf 86321394720907) (lf 1277980) (lf 86321394720907) (lf 86321394720907)) (lf 97318524493969) (lf 132505178546321) (lf 134706483716275)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 12282306713) (lf 118761685827734) (lf 8658034753)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 68725718491165) (lf 3391803)) (node (lf 1450153) (lf 113813212455051) (lf 15638257863) (lf 3482023)))) (node (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 15906611405) (lf 1080992019110232232)) (node (node (lf 43433863536647) (lf 119858981978166) (lf 43433863536647) (lf 43433863536647)) (lf 63225878470707) (lf 133605361361107) (lf 139104664576181)) (node (node (lf 963853893275631750) (lf 1982578) (lf 963853893275631750) (lf 963853893275631750)) (lf 1414163272303001642) (lf 136903762043093) (lf 3162383)) (node (lf 157236471185422) (lf 14228750536) (lf 9298167940976811344028) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349391) (lf 13893197967) (lf 1974479)) (node (node (lf 6493974569610265067656) (lf 133053390143546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 6241853525) (lf 16712016089)) (node (lf 14563877001) (lf 35738222026781) (lf 9150593986187708924056) (lf 3178789)) (node (lf 1417385) (lf 1035945575865450695) (lf 106390194929471084095537232) (lf 3539287))) (node (node (node (lf 9597722763) (lf 133051108442136) (lf 9597722763) (lf 9597722763)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 10403111059) (lf 1687630) (lf 10403111059) (lf 10403111059)) (lf 170427993604118) (lf 12617996333166656897094) (lf 139104597409980)) (node (lf 102814874558603) (lf 106115557187741) (lf 120410617757850) (lf 3506479)) (node (lf 100617059360903) (lf 15638077641) (lf 23757471843) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 8855378520966094717072) (lf 134156727894194)) (node (node (lf 5838675991) (lf 131956025983066) (lf 5838675991) (lf 5838675991)) (lf 16711688373) (lf 66526426882133) (lf 3162371)) (node (lf 121506840682651) (lf 9298023808193998979228) (lf 139103322218715) (lf 3350935)) (node (lf 1908905) (lf 113263389532298) (lf 1044962122311188646) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e41c82651115 0x24be132826d1105 0x24bc41582631061 0x113c2d5842e925f) (w 0x24ce1ee839e9263 0x1cca49ac08f048d 0x24de3c087339036 0x202c3ad49398336)) (q (w 0x241c301890e9277 0x24fe28b8858927b 0x206c3c049418c06 0x242c28b885c9287) (w 0x55c0cd4945924e 0x240c46085a7128f 0x1e2e38b878a9293 0x24fe48c893f120d))) (q (q (w 0x1cec1c487150f11 0x25360a183329297 0x1e144a7c80b1011 0x202440587f292a3) (w 0x254e0ab88b68fe7 0x20324aac3dd0a7d 0x255e39e86b50e2e 0x1d624acc52b073d)) (q (w 0x202c3eb495b9036 0x1714404c80912bb 0x17124b0c6b512bf 0x180c35849638b5a) (w 0x23ec0ab88b892cb 0x25a639987d292cf 0x2064374496b833e 0x206c403496d8e32)))) (q (q (q (w 0x25c640d87d292df 0x1f4c4b9c81b1031 0x17144bbc6e912eb 0x1dd640d877492f3) (w 0x25ee48a845d1075 0x1ba44b9c973100d 0x25fe4a1875892fb 0x24ca4b7c96f0ed5)) (q (w 0x119c1cf49818822 0x1bc004498388c6 0x261e38b873c930b 0x18b43c988050fd9) (w 0x7441224989872e 0x263610183349317 0xcc24c7c2470286 0x98c1c449918562))) (q (q (w 0x23fc2b488789327 0x265e41186e8932b 0x1cf437487171049 0x1d743fb87388e7b) (w 0x266e19f88789333 0x26761c2833f10e1 0x17124cfc1c705d1 0x45427b49a188ba)) (q (w 0x26960ab819c9347 0x224d3c7810711 0x203c3b249a9856a 0x26ae1a083828ecb) (w 0x13da4d6c2d10d55 0x13da4d7c3d507ba 0x26640ce49b18bfa 0x253619c894c9367))))) (q (q (q (q (w 0x1e0439c8385033a 0x1d643ae87190e26 0x1d6607e819e8e33 0x1b7a4dac2c7056d) (w 0x6f24dbc229045a 0x23524dcc7090e8a 0x26ee46488cb0afe 0x174c2ea84c51301)) (q (w 0x8224dec55d0ab6 0x1a024dfc7010ea2 0x24dc0cf49c18d2e 0xd7c46149c3870e) (w 0xbf40e249c591aa 0xdd41b588ae938f 0x84400449c5938a 0xccc19a82af1393))) (q (q (w 0x273623485d69397 0xcca4e7c6150d81 0xc0c0e249d186d6 0x27563ed87d893a7) (w 0x1fdc3d349d78f12 0x276623985d68f4f 0x7123d4c7db0f51 0x1c443b749db86de)) (q (w 0x27764b485c28e23 0x5760ae81610011 0x56c4efc15f0011 0x1f0e40d87c293c3) (w 0x205c3bb49e38fa6 0x24424f2c7350eef 0x1bf446449e78de2 0x57445a49e991f2)))) (q (q (q (w 0x1f0c409415d93c2 0x6f44df873e93d7 0xe5c3878796937f 0x11941cf49ed8e92) (w 0x175c2c8858d13df 0x15f44f749f18ba6 0x207e40f86e893df 0xe7c2c884610ba9)) (q (w 0x27ce4f885370a62 0x27d62c8858d073d 0xdcc37182330725 0x27e618189c693ef) (w 0x27ee2c383f50ab9 0xfc24acc52112b1 0xe5c3c787010f3e 0x27f625184ee87e3))) (q (q (w 0x1d724ffc57f1379 0x280e1248a018e26 0x1c0b64a058f0e 0x191c441416d82de) (w 0x11841cf416f918a 0x175429b85311107 0x206c3b54a078ba6 0x28264b782de8ed7)) (q (w 0x1e024a8c9510d69 0xa541904a0b8ed6 0x255e4ab8196941b 0xb7c507c7150ee1) (w 0x26042ab4a118e76 0x1eea509c57f0baa 0x285e39b8a159016 0x206c3db4a1989c6)))))) (q (q (q (q (q (w 0x286e38887368f6f 0x1ba43ae87f71041 0x1d8250fc249143b 0x28543d247618e2e) (w 0x288613883928f4b 0x161c1cf4a2386e6 0x227428288aa944b 0x1edc3e94a279142)) (q (w 0x28ae40b88149453 0x170a516c7150e75 0x71238ac7150fb2 0x28640cc4a2f84e2) (w 0xa9438487669463 0x1e3c1cb47098e8a 0x6f438787488e8b 0x1d261fd855c8e1f))) (q (q (w 0x7123b3c275145d 0x1d040de4a2f86b6 0xd8419947058e0a 0x28ce4eb83868e83) (w 0xffa51ac4a509e5 0x190c2f04a378826 0xc843bb876c9473 0xfec0044a3b85c2)) (q (w 0x28fe34b867e947b 0x22520c06d0011 0x28141c34a43855e 0x1e8e40d87a2948b) (w 0x205c3e24a478fa6 0x65a3dcc7b91493 0x1bac4694a4b9436 0x11a44944a4d8de2)))) (q (q (q (w 0x1a5c3604a4f91ce 0x1bcc37d88d294a3 0x29563d3873894a7 0x1bac4874a578866) (w 0x1be44874a598dde 0x1bd44694a5b8de6 0x1bdc4874a5d9196 0x22aa52eca5d0dfa)) (q (w 0x1dba52fc8a10dea 0x9fc1c9476f9276 0x714530c3731277 0x67a531c2f105d6) (w 0x1d763ae87130e72 0x23a2532ca19033d 0x155a533c5b70b66 0xcfc43f4a6987f6))) (q (q (w 0x250c40c4a6b8682 0x248a4a1c6e9070e 0x17ba536c87706aa 0x252c0cf4a6f8c06) (w 0x13540c080f49297 0x16b448440d981b2 0x21cc0a588f88303 0x241c37a891894e3)) (q (w 0x1d763ae824894e7 0x29d645c814910e9 0x1cec411c7db1045 0x29de39e819e8e77) (w 0x296c48586f5124d 0xd6c153833094b7 0x29ee38987f494f3 0x21cc488856b11f1))))) (q (q (q (q (w 0xe6c1ce848094fb 0xc440e0830c8903 0x6fc0e1830e861b 0x29fe13083888623) (w 0xcc419a80e50575 0x1ffe40587fe9503 0x2a0e0318069017d 0x157a3fdc81b0ff5)) (q (w 0xa2a40dc55b146e 0x7d40f3428b83ee 0x28de1dd803083cf 0x2a1644f81d111f5) (w 0x2a1e1f48499073d 0x2a263fe88170ed9 0x2a2e10182950661 0x1ada546c2cd06f9))) (q (q (w 0xb341994a8f900e 0x1e041c24a91858e 0x1dbe3b7824a9527 0xcdc54ac2290429) (w 0x203c37f4a978666 0x6f4000873f1533 0x2a7634586b49537 0x201a3fec8170ff9)) (q (w 0x2a2416e4a9f8ff6 0x91c4bf83869513 0x1c0437f80009543 0x1c0634486708dff) (w 0x25be16f896f0d6d 0xe12551c4c70b49 0x2a9e3c08aa58672 0x1dea554c0df0011)))) (q (q (q (w 0x7442f847178e2e 0x1dee2ba86ca8be3 0x1e1a555c6030d6d 0x1b82389c7f50e26) (w 0x2ab634387f58672 0x155c512c5831449 0x2ac626786a6955f 0xb72505ca0b05b9)) (q (w 0x20e2525c0fd1496 0x5942ad4ab3811e 0x1b7416986a6956b 0xa7c1904ab78dc6) (w 0x2aee26484ae9573 0x18e255ec2cb0575 0x134c37146618cc2 0x1e3c40787b0957f))) (q (q (w 0x1e7e407879e8f63 0x27ba560c68911cd 0x174c2eb89ef8af6 0x2b1623485ce9587) (w 0x1b82563c3e50191 0x98441f4ac986c2 0x8f41318acb911e 0x2b2e4978aca959b)) (q (w 0xe7a567c6e71555 0x13e427983af0a3a 0x2b4e1eb83c295a3 0x13da56ac4f909e6) (w 0x2b662918ad7875e 0x13ca56dc4a30abd 0x202c3f24add8b92 0x2b7e2be839e8fcb))))))) (q (q (q (q (q (q (w 0x13e2504ca090d65 0xe7a570c02b005e 0xbc2214ae3899a 0x2b742ad4ae5804e) (w 0x2b9e20883fe95bb 0xe7a574c4cf073d 0xe7a575c4cf07ca 0xdea576c51d0a46)) (q (w 0xeec27c4aef845e 0x2bce29a839e95e3 0x19c257ac1bf0625 0x2a7e34486b5153e) (w 0x1aa257bc4c7073d 0x2b7a57cc6c105a2 0x142c35a4afb8af6 0x2bfe11b863895fb))) (q (q (w 0x2c0e36e8b018dc2 0xa4614981bf0521 0xc2a149c43709dd 0xb1c185443783ee) (w 0x1b040ff861e960b 0x220e2328882960f 0xba4584c1f503d1 0x11942308af69617)) (q (w 0x175c21d84ee961b 0x2c462d888fc961f 0x237a589c2cd0725 0x2a643c74b119622) (w 0x17823c7c3970002 0xa7454d4a998c8a 0xb4c3554297852e 0x62258ac6d9053b)))) (q (q (q (w 0x19fa58bc07b06e2 0x131c2e94b199532 0x7dc1874b1b89e6 0x11cc1cf4b1d8726) (w 0x2c862ed867e963f 0x174a591c2b105d1 0x14f4592c5d70832 0x22593c399073a)) (q (w 0xac419b4b29804a 0x2cb61ae83349657 0x17824f6c9ed0379 0xf742e94b2f8c7a) (w 0x133c36e4b318baa 0x20cc13088849667 0xe7a59acacb0c7e 0x1bf446a40438086))) (q (q (w 0x28cc2e04b378dde 0x167c1ce85a09673 0x16863ed87f88b3f 0x268a3fcc4a309e5) (w 0x134c33e49a392b2 0x2cf62bf86e09677 0x186e30d85290d81 0x13ca59fc1ff0d81)) (q (w 0x20b25a0c4f907ae 0x22064408b43811e 0x30a384c7090379 0x17025a2c4190842) (w 0x2d260cd8b4792d2 0x2d2e2ab81430ac2 0x2d362af84130ab5 0x2d3e2db80ff0335))))) (q (q (q (q (w 0x1d9a5a8c2b10d09 0x205c39a4b5385d6 0x6d423785d496ab 0x1ba44b986b496af) (w 0x17025acc68912e7 0x292440e4b5b92ee 0x159c374854916bb 0x1e3a5afc5a70dde)) (q (w 0x2a4a5b0c3ed07de 0x13ca5b1c6f706aa 0x8dc36e4b658a4a 0x155c03783fe96cf) (w 0x286c0cf4b698ab6 0xd541c24b6b85ba 0x19e43534b6d8de2 0x25441c24b6f8596))) (q (q (w 0x6ac23f49518dee 0xe741cd85cf0ba6 0x2dce20f863a96e3 0x2dd601183db0091) (w 0x28a42e24b7783fa 0x2d543e24a2989c6 0x1234242878e8f8b 0x14dc298839e890b)) (q (w 0x2bce2978af296ab 0xcc258fc46d163d 0x17125bcc2cb05a6 0x11440ce8b7b92d2) (w 0x5240cd4b7d8122 0x145c4af86b696ff 0x74024495f8c06 0x13e200ec0c9018a)))) (q (q (q (w 0x278c2e04b818772 0x1cec0ce49e38a96 0x7f4023473b8dd2 0x16862d087d8808f) (w 0x1ef23ecc2b10cfd 0x286c16e4a0f941e 0x1eec4ae85c09707 0x138450b819e8f77)) (q (w 0x2e165bd819a92bb 0x42c50cca190335 0x2e2622585c4970f 0x1ef25c5c5170b81) (w 0x1ba2411c6e91046 0x15d45ad4b8d903a 0x2e462b38b5a971f 0x1ba440a88171039))) (q (q (w 0xe5a40bc6cb102b 0x197c36047978f2e 0x20644b885be903b 0x1ef63ed87bc9033) (w 0xc944b8c7171049 0x25a40cd43258dd2 0x1dce3c687729727 0x2e5637482dd104a)) (q (w 0xb42794b978202 0xd2c1904b9989de 0x2e7601d80c29737 0x13ba5cfc77305c1) (w 0x6725d0cb990786 0x14945834ba392d2 0x2e9e29285ce974b 0x173a5d4c10b0335)))))) (q (q (q (q (q (w 0xe5a5d5c41f0836 0x183c36047938f26 0x2ebe26486c0975b 0x3025d8c6970db9) (w 0x55c2a640398072 0x1e563ca83969767 0x1aaa5dac5b30dd1 0x2ede33e86850596)) (q (w 0x2e82110c2211311 0x206437449898a4a 0x1ec63d883969033 0x155a3e4c7db0f91) (w 0x59c2af4bb9899a 0x25c64b886e89777 0x1b725dec10b05b9 0x14745d04bbf8b06))) (q (q (w 0x25c64b883209783 0x170a5e1c58d0db9 0x25d62b38bb512ea 0x2d763748b5d0a95) (w 0x2ed62ea84cd0bad 0x1b725e2c35f0665 0xe9c4984bc793ea 0x2f2e1dc84ee9793)) (q (w 0x6725e6c0910339 0x2b2a52bc09114ae 0x134c58a4acb8702 0x25963798964962b) (w 0x1d625e7c6fd12c5 0x16cc4a347598b5a 0x2cd61c08b34928f 0x2dc24d0c6f91341)))) (q (q (q (w 0x16a45144b718b1e 0x28a637e8b388b53 0x2e4259cc5b916f9 0x16b45c24b7d8b4e) (w 0x278e2d389e2970b 0x25d252bc5b914ad 0x1bd44af49758b5a 0x2e4637b89a692bf)) (q (w 0x2385c70b0001 0x1c0c000470d8e1a 0x638380008e07 0x6f2383c73f0379) (w 0x1d1c0de473f8e86 0xe5e3c88396837b 0x1ba23a1c8250dd1 0x202c39546e99042))) (q (q (w 0x1c863fb87208e57 0x1c8a396c7db0e59 0x1e3439847238f1a 0x1d1e40787de8e63) (w 0x1c7a3c6c80f0f31 0x203c393471f901e 0x1d2e407874a8e4f 0x1d4a3a8c80f0ea1)) (q (w 0x204438147539022 0xe5e40883968e07 0x1cfa000c8050001 0x20143c9473f900a) (w 0x1e4e3e887b28f23 0x1e52385c7d10e15 0x1dfc3ab47958fa2 0x1c363bf870c8eaf))))) (q (q (q (q (w 0x19823bfc4c916dd 0x1bc44d546618836 0x1ece2db8ba88f33 0x25d23e8c6ef16f9) (w 0xef425647db8dde 0x1b023efc0e90012 0x5345cd47f78cb6 0x202e17289b4900b)) (q (w 0x27b2407c33f0709 0x852408c6050c0e 0x38c585482180da 0x1b40b54825800a) (w 0x26ae54a833292eb 0x2a5600380e7152d 0x1da25b7c96d0f01 0x9ac0de47698e16))) (q (q (w 0x2e6e4a786b696fb 0x2cea5d4c14b0f65 0x13243424b3b898e 0x29540ce4bd18cfe) (w 0x2c065808bc297a7 0x67c08481050e19 0x2f561a9870e9787 0xe4a5ebc6991759)) (q (w 0x29245c64bd986e2 0x2f7607184ac97b7 0x17525efc0e90959 0x164c2378be18356) (w 0x2f965b7838897c7 0x7123dac70d0f69 0x120c3404be784fe 0x10c25f5c29517d3)))) (q (q (q (w 0x2f4e048845317a6 0x2c825f6c14b169d 0xd843714b21852a 0x46408d800897df) (w 0x156a5f9c4f917e3 0x2fd627081430906 0x26ac5954bf7969e 0x10442ab49ab8562)) (q (w 0x15f45d384a317f3 0x2ff639e8b4e97f7 0x13e25ffc4a709f1 0x28b40cd4c01877a) (w 0x12445b04c03932e 0x301e40986ce980b 0xbfc604c3050389 0x30365b783849817))) (q (q (w 0x1b82607ca170331 0x3dc27b4c1186d6 0x305614281c49827 0x305e28580ff12b9) (w 0x1fba60cc2f10389 0x88c3f7c62b0f2a 0xe9c0488a309837 0x13cc5cc8aa89463)) (q (w 0x30761b681c49553 0x18a6314862713d9 0x307e13f835d0725 0x2da45d7c65b175d) (w 0x1c343ce83aa9843 0x30963508b029847 0x13ca613c6a10db9 0x1c4c32a4c298906)))))))) (q (q (q (q (q (q (q (w 0x15ac2a547138712 0x3a44124c2b8296 0x30b614a8332904b 0x1ffc3e34c2f8286) (w 0x12563d884949863 0xe7a3d8c44f1031 0x2cca40cc5970b32 0x12c2599cab7099a)) (q (w 0x30ce27b84ef01c6 0x1c32315c7ed0c55 0xa241c947ed813a 0x1a7424d867c986b) (w 0x30e634f867e986f 0x30ee2048407085d 0x10bc02b80110e19 0x34424b4c3d8866))) (q (q (w 0xffa61fc4df09c6 0x38c0044c41882a 0x311614181c49887 0x1f363c887cd0af1) (w 0x19bc33680d70925 0x10bc02b83f28cdb 0x105c0604c478866 0x300608d8c009893)) (q (w 0x193c32a840d0441 0xe8427b42218c06 0x312e1d984ee881b 0xe14626c9d70b81) (w 0xcdc1b48214989f 0x314e1b0833498a3 0x28a262ac1630665 0xef427b4c57867e)))) (q (q (q (w 0x316e16482ba98b3 0xe7a62ec337066a 0x27740cd4c5f876a 0x318e14a82dc98c3) (w 0xcd2632c1f50389 0x4440044c6782be 0x39c2574c69822a 0x2c7c2ea4c6b8aba)) (q (w 0x31be1a0894298db 0x137a638c3a709bd 0x3fc53b4c738906 0x2a560748a9498eb) (w 0x9ac1c14c77895e 0x1b3c348868f0c52 0x189c3274c798da2 0x31b428e85d28c4f))) (q (q (w 0xe6c1ea8c3298f7 0xe6c1d98c3298fb 0x320607b8c2898ff 0x1572641c3eb0ab9) (w 0x1c0738c8587fe 0x25ca643cb69095e 0xb346324c898d0e 0x322e1b481c498cb)) (q (w 0x2ab64b98aad0709 0x32362c48585073d 0x1e7e623879f0e89 0x265a647c3b509ed) (w 0x18bc36e47158e2a 0xba416382bc9923 0x123c08284e49927 0x14a428f839e992b))))) (q (q (q (q (w 0x325e08d8c588a3f 0x14ce29d8533073d 0x24ca64cc4d315f1 0x2be2499c4cd0832) (w 0x155a64dc39b0c2a 0xb340e24c6b98d6 0x2ec095819e993b 0x32861a08384993f)) (q (w 0xac0fa82e703c9 0x1e82651c4f70bfe 0x25c04e8ca58e1a 0xe9c64a8433188e) (w 0x32a615782e8994f 0x712655c3790dc5 0x104c5d34cad85f2 0x7043544caf8822))) (q (q (w 0xde40e24cb18c3e 0x12246024cb386ee 0x30162458c708913 0x1af433f48239046) (w 0x32d6140866298e3 0x155a65bc0fd0335 0x2ec265cc41f082a 0x3dc27c4cbb8b0e)) (q (w 0x32fe1188192997b 0x33062518cb90a3d 0xcca661c419073d 0x31cc33e4cc58562) (w 0x1a6c156868098e7 0x147c6608cba998f 0x329665283f29977 0x2ec436f836b0b39)))) (q (q (q (w 0x18c436f4cc18d2e 0xe7c3178bb09993 0x333624f8a251997 0x2f7e33e8bdf0cfd) (w 0x9be13787050ec5 0x1c161cd86a1160d 0x1d8e05580a70011 0x333e0d1807f0311)) (q (w 0x1b02612cc25073d 0x309c1cf4cd187be 0x3841994cd3944a 0x335e169833299ab) (w 0x30ca66ccc8d0ab9 0x1b3a66dc39b075e 0x20242e04cdd8d12 0x1e6e1cb879a9013))) (q (q (w 0x16724edc37313b5 0x9ac3874cdf8736 0x42c0cf4ce184ce 0xe4c13e89f899c7) (w 0x4642794ce586c2 0x1a6433e4ce7894e 0x33ae172868299d3 0xada676c10b128d)) (q (w 0xad419b4cef8592 0x33ce3e281a099e3 0x271a57bc41315ed 0x18bc55b4cf584fa) (w 0x18c40e24cf7873a 0x1b7420d8afe99f3 0xe7431c4aff8dc2 0x1adc326838899f7)))))) (q (q (q (q (q (w 0x27544a787810b8a 0x33f64cb881f12da 0x26842d0c5a10ca9 0x122c2704cff88ba) (w 0x340e24584de9a03 0x13ba682c68912a1 0xcca683c3af094e 0x122c4ae4d099352)) (q (w 0xebc277495d81fe 0x24cc3604d0b8946 0x14d44fa4d0d8dba 0x2daa687c5d70baa) (w 0x1a7c3704d1181fa 0x345634f86de9a27 0xc8a60ac27f1829 0x18c46054d178e2e))) (q (q (w 0x346e2308af29a33 0x18a268ec2330dbd 0x85268fc6910d1e 0x5342a54d21844e) (w 0x1b3c68f86d09a47 0x349e1ae8c0a9a4b 0x13da621c02b1885 0xdac4334d298776)) (q (w 0x34ae2b38569115a 0x28a2696c52709ed 0x22b2514c3550aea 0xd2c3684d2f86aa) (w 0x182430586289a63 0x34ce28689ec8c53 0x34d60a781530e19 0x1c1a69bc34f0709)))) (q (q (q (w 0x1c2a69cc25704b6 0xe7a69dc15102aa 0x315a69ec5930b1e 0xcec1c24c578ad2) (w 0x95c12d81bc9a7f 0xcd416483369a83 0x35162c686e29a87 0x164c2c88d2f10cd)) (q (w 0x351e228882c9a5f 0x19f26a4c1630669 0xe7c6a5c4cf098a 0x353e26284ac9a9b) (w 0x2b7a6a8c2c90dc1 0x39c2ab4adf899a 0x3fc5324d538aba 0x2f762628bdc94cb))) (q (q (w 0x17526aaca470861 0xdc460e4d5788d6 0x356e13e81c49ab3 0x2f6267accf50725) (w 0xad41994d5d84fa 0x358637e89969abf 0x30406281f916e9 0x8041f3801c9ac7)) (q (w 0x8cc37142018192 0x1a6c33f4d65845e 0xa427b4d67855a 0x28be1ae8a2e9ad3) (w 0x35ae19a80e50661 0x62c0c682350109 0x52c2d9819c9adb 0x4fc0fe804a9adf))))) (q (q (q (q (w 0xeec05584428097 0x35c6512855a827f 0x2c1a64ccc990d81 0x13da658caf91962) (w 0x1a12621c4ef1886 0xb241bf4d738bc2 0x330a6bbc22f1aeb 0x330e2af855d098e)) (q (w 0x1a1433e82cb056d 0x35ee11681c49af3 0x1a126bec4a515a9 0xb2c3424d7f8946) (w 0x1a126c0c4a30cfa 0x360e2518d81056e 0x13da6c2c21118b9 0x361e1dd8af1098a))) (q (q (w 0xcd419b835b0575 0x362e1d9839e9b13 0x2a6a6c6cb091925 0x16720e9c1d30396) (w 0x2a6e37086df083e 0x19c26c7c265105d 0x1e6c1d44d91853e 0x1e6e3fe86708753)) (q (w 0xb6a6c9c7610489 0x2b5c1cf4d95853e 0xf8c1ec84f695af 0x438e80749b2f) (w 0x8b411c807280eb 0x13cc0148ad28e3b 0xe144674ad389f2 0x36340138c929b33)))) (q (q (q (w 0x103627d840c9b37 0x1c026cec6890d65 0xecc27b4d9f852a 0x368e4fd839e9b43) (w 0xcca6d2c53f09e5 0x131c2ae4c5198a2 0x12ba6d3cbbb095e 0x7444834da9898e)) (q (w 0xe7c24f8d709b57 0x175c2c788829b5b 0x18d43714daf8ba6 0x36ce11b81c49b63) (w 0x10026dacd1b0ba9 0xf641e24db78826 0x36ee1eb83c49b73 0x20ca6dec6970fb1))) (q (q (w 0x29da6dfc0a1011e 0x114c32a4dc181fa 0x37160508a769b87 0x17126d5cdab1141) (w 0x355637c844f1aaa 0x13826e3c2631295 0x5244364dc98216 0x52443c4dcb9162)) (q (w 0x42c5b54dcd917a 0x374637d89289b9f 0x173c2eb817f0b45 0x375622784309ba7) (w 0x1d526ebc0a11189 0x19140f54dd98e16 0x191c5b441eb84a6 0x37761ae81c49bb7))))))) (q (q (q (q (q (q (w 0xcd26efc20d0389 0x131c2584de19392 0x134c3534de38aa6 0xba26f2c6e30dbe) (w 0x26b26f3c1df0226 0x13c26f4c67f17a2 0x202435a4deb894a 0x23341d388c69bdb)) (q (w 0x37c616683309bdf 0x12b26f9c3691501 0x2afc3534df5898e 0x107c3208638957f) (w 0x26dc37086df042a 0x18e432082149bef 0xe7426986e3045a 0x178c2ff4df99bee))) (q (q (w 0x37f618481c49bf7 0x94a6f8c2c71be1 0x1a926ffc1f703ea 0x117447046a5957e) (w 0x15a443f4abf88a2 0x8344464e018ace 0x2e9c52885a29c07 0x21f428b88469c0b)) (q (w 0x240c28b88549c0f 0x382e6cb86209c13 0x19f2706c45d12bd 0x2b52707c4f30d7a) (w 0x10740c94e118c8a 0x2b52709c5930baa 0x37fc0f54e15894e 0x38661b381c49c2f)))) (q (q (q (w 0xba270dcb3f0615 0xf940254e1d83be 0x387e24e839e8097 0xcca710c2ff0389) (w 0x12c46d24e238576 0x388a6d2c399073a 0xbac0e24e239522 0x2412713c2f11c4b)) (q (w 0x380670088710aea 0x247a560cac111c5 0x1a244204e298d12 0x145c42d4e2b908a) (w 0x38be26686e09c5b 0x38c62e98b250b45 0x712719cd4b176d 0x38de0fb8e35844e))) (q (q (w 0x226a71cc6970dbd 0x1eec6804e3b874e 0x31c20e80868f77 0x9346f8441d817e) (w 0x1b7c20f86389c7b 0x39061688e3f8dc2 0x2fa2721c3650661 0xe6c2d14be98d0e)) (q (w 0x380453e4e458732 0x38067228b3094fb 0x391e2b084fb0ba5 0x39262798b990239) (w 0xe7a725c0a904a5 0x1672726c46f08ea 0x10644fa8e4f944a 0xda728c4d31032))))) (q (q (q (q (w 0x170a006c3d3001a 0x180c3284037889e 0x3522729c26307a7 0x18543314e5586d6) (w 0x1b7c72886e29caf 0x396603781689ca3 0x396e331863d0c41 0x397635183650dbd)) (q (w 0x2d6a72fc8211521 0x7dc3314e618dfa 0x399658f85ce9cc7 0xe7a733c9f50dc1) (w 0x141e14e6988ee 0x188a735c4b11866 0x39b635f81ff07c6 0x1a4a737c7650e0d))) (q (q (w 0x18441cf4e719006 0x6a403180869ce7 0xe641ed80c70186 0x244437a892c9ceb) (w 0x279c4654a5994b2 0x142c42649e7966e 0x142c4254b379182 0x142c42b4e779156)) (q (w 0x141c4874e798a0a 0x214a73dce7910c2 0xaf273ec8eb0a2e 0x39fe165867901d2) (w 0x3a061cd839d08fd 0x3a0e73d8e7d11e9 0x22742c7f10c9d 0xf645d04e878232)))) (q (q (q (w 0x141c42d4e8989de 0x712745c8ef1212 0x11142e74e8d86e6 0x163431c86e49d1f) (w 0x18a43294e91873a 0xe645aa89d89d27 0x11a423c8dbe9d2b 0x3a66228883c9d2f)) (q (w 0x226a74dc97d12c9 0x219a74ec8a7089e 0x9f46224e9f8292 0x3a862c089bc988b) (w 0x3a8e2ea851d1105 0xa3a752caed0bad 0x1952753cb1f1c9a 0x2543864e939d26))) (q (q (w 0x113c2e24ea98f2e 0x3ab62918ade9d57 0x2f72330c2330cc1 0x39c6f14bdd89d2) (w 0x39e673c8e7c9bc7 0x2efa006c1f10019 0x16cc5d941f18d3a 0x2efe3758cdc9767)) (q (w 0x340266ec5b71b91 0x46c70e4d018b5e 0x30ae2d98c2a9b93 0x31f25e6c5b91799) (w 0x16cc4d24c7d87ba 0x30162d88c04934b 0x34da64ac5b71929 0x16dc6714e1d8dd6)))))) (q (q (q (q (q (w 0x35862d68d6099c7 0x394a01bc6f9006d 0x1bf41c24e538de6 0x208e2d888229cfb) (w 0x2d6274dc6f31d35 0x1be43d84b598dd6 0x2f4e2dc8bd28f63 0x34da60bc5b7182d)) (q (w 0x16cc4ae4d378de2 0x29962db8a6492bb 0x28c25e1c5b71785 0x16dc5fe4a318b6a) (w 0x3ac65c0881a9d5f 0x2ca653c5b9194d 0x48a058c0b10006 0x340a059c121000a))) (q (q (w 0x16ac6ea41218b5e 0x340e3238e108247 0x315a01bc5ab006d 0x16ac6aa4c578b4e) (w 0x36160038d849aab 0x1ec26eac6fb1325 0x1bc463747b18b56 0x38162928e0498df)) (q (w 0x18e2110c6f30441 0x1aac33f4e11845a 0x77c6494eb397a2 0xc00281689d6b) (w 0x3ae62b0855a9d6f 0x3aee47384511089 0x389a75ec3a70bdd 0x3b061c98ebf86e2)))) (q (q (q (w 0x3b0e47383a71235 0x13da762c6411119 0xbbc6564ec78786 0x246c301892c9d93) (w 0x3b361b98e269d97 0x2c9c2ea8ae30bad 0x3b461d388de9d9f 0xe74263847f0b9d)) (q (w 0x3b341c94ed38736 0x12161d284849d9b 0x3b5641c845311b5 0x24aa76bc34b177d) (w 0x2482495c9170c06 0x23aa76cc9130c06 0x3b6e48688f91a02 0x23da76ec6031225))) (q (q (w 0x13ca76fc8f30d12 0x27ac3674ee18992 0x22771cc2b13d7 0xb8c1984ee582b6) (w 0x208641083329dcf 0x3ba61ad81c314f2 0x1b8a775c2b11bd1 0x1a946644eed8c62)) (q (w 0x15fc37146a58c62 0x3bc62c98aec9ddf 0x3bce1c9827d1c4d 0xe4c77ac35d1c4d) (w 0x3b9e77382529def 0x1aa277cc2a70389 0x1a2449246a98992 0x15ac4814efb9252))))) (q (q (q (q (w 0x26e43be4efd90fa 0xcd4037816a8efb 0x134c65849b99ad6 0x3c0633c8e489dff) (w 0x19f2781c6030d65 0x128c5cc4f058946 0x51c0a2870c9e0f 0x3c2607d870c828b)) (q (w 0x3ba2785c1630ab9 0x3be2786c1c51df2 0x3c3e19b833506ce 0xcbe1af815b065d) (w 0x1b82788cce10f2d 0x2b8a789c77f1bc6 0x2b8e27984f907ae 0x340278ac6011b85))) (q (q (w 0x37247434f178a16 0x3c662a984ac9d0f 0x38fc6f28cfb0d4d 0x322a78dc2d119f7) (w 0x8cc6f24f1d86ca 0x1c10a4f1f99f6 0x3ae62418eb89e43 0x2efe3758815177d)) (q (w 0x2fa62a58be90d9d 0x265c4b687c91026 0x301e4b68c069e47 0x25be285810112dd) (w 0x852792c29f05b9 0xcca793c22d0c8a 0x335c3ec4f2986ca 0x265c3d4843499af)))) (q (q (q (w 0x1b40388ada9e57 0x2d9e5b386e09e5b 0x226a797c20d1ad5 0x21c2798c8dd03a2) (w 0x6744d28f338292 0x3cde0a488769e6b 0x3cd439a87770642 0x3cce0ab8f329e73)) (q (w 0x171e36085c70db9 0x198c2e386a1163d 0x1aec30a8bc68b8f 0x399a2e3c38b0b8e) (w 0x175a5e3c6bb0c2a 0x198a79dc3910cba 0x1b8c79d83930b96 0x171c5e386df0d7a))) (q (q (w 0x1a8436a8e648b8f 0x171c3178af30d82 0x27d41c685d8978f 0x1aec30a865f1cce) (w 0x171c3178af3178e 0x2f1e1b083308b8f 0x2272733c3610dbd 0x257279dc8531a22)) (q (w 0x2576450884b0a0e 0x3cf60c08dcf113e 0x3cec79e8dcf1151 0xccc6df8c7d052a) (w 0x16740d4817f08fa 0x171c0c0830705ea 0x307c3508ec51c72 0x1aec33184190c7e))))))))) (q (q (q (q (q (q (q (q (w 0x302c13f83730dbe 0x11dc5124f3b9a32 0x307c2e383070372 0xdcc36f86bb0cc6) (w 0x162c605827f1a32 0x257444e4f3b9e76 0xb7a454c8a9113e 0xa6438888b903a6)) (q (w 0x2dac39b829f0542 0x3f442942a1833e 0xa8448f495d8216 0x85c02688a912ba) (w 0x162c0c28c330476 0x11f40dc8dbf07aa 0x8f471c82190302 0x11dc72741858832))) (q (q (w 0x10641c981850352 0x1a84331863d0c7e 0xbd436f86bb0d7a 0xdcc13f85c7060e) (w 0x3cec7628d191816 0x346460583730dc6 0xa8637a8714830b 0x217c37a851716b5)) (q (w 0x21223ec181121a 0x2160c9818d00c2 0x24822e3c6f512f1 0x52c43448a98a2e) (w 0x213407f88b29a33 0x212c07f889c9c9f 0x3f442c495d92ba 0x26644d24f3b83a2)))) (q (q (q (w 0x7446ca4f3f848e 0x3d0e0e8875c9e83 0x20f27a2ca2d1349 0x23c79f4f47811e) (w 0x364e6c987429e7f 0x3d2645581d11231 0x128c5a68ae30ab5 0xf641f189fc9e97)) (q (w 0xf541ee89fc9e9b 0xdc050896a87bb 0x3d4637686e89e9f 0x3d4e1d380a10869) (w 0x32da7aac10b05bd 0x1a1c5904f578292 0x1f9435982db0bda 0x30e2590c94f0e22))) (q (q (w 0x98c1c34f59855a 0x3d7608a80089eb7 0x1d727afc0a111b5 0x1ef476d4f618142) (w 0x36462458d909db7 0x10cc7b1c3a71225 0x2b3449788d09ecb 0x3d9e0e88912925f)) (q (w 0xa327b4c249114a 0x1bdc4934f6b83ee 0x164c5aa4f6d8df6 0x3040fc828c9edf) (w 0x83c4c841f9818a 0x1bc4771428d86ba 0x37f2771c3550ad6 0xac43404f718602))))) (q (q (q (q (w 0x3dd607084f29ee7 0xe4a7bbca990429 0xe9c2194f7984fa 0x2bd60e18af49ef7) (w 0x55c7bec08f0339 0x25f64be86b29eff 0x2f527c0c56d0f29 0x11543134bd5869e)) (q (w 0x143428987948c4f 0x3e1667088029f07 0x7127c3c5711021 0x1e5a13bc27304ee) (w 0x2e227c4c5710ada 0x15c47c04b898a26 0x91c00981d89f03 0x5c0eb4245848a))) (q (q (w 0x1acc363865083af 0x2e8e0a18ba28d8f 0x1bfa7c5c5670b85 0x1cfc3154f8d82a6) (w 0x1cfe0a4886e8c57 0x303268bcd170e85 0x11ac2eb4f8f8b5a 0x174c2c78e4c9f23)) (q (w 0x2f8c5aa8f938bae 0x3e5e1368dc29f2b 0x3e663428bd10959 0x2fa65158a4917d1) (w 0x26f62c081ad1379 0x6827cdc1c704a5 0x3e2a7cec32313ca 0x175a7c5c6ed08ba)))) (q (q (q (w 0x41c37f4f9f9c9a 0x55c2b38c609f43 0x7127d1c6ef0b5a 0x8c40c44fa5858e) (w 0x3c4622a8f109f4f 0x348a7d4c8830b9d 0x1d541044fab8ad2 0x12ee25d86949f5b)) (q (w 0x174a34ac74b0e0d 0x25ca7d7cc6d0a5e 0x64a7d8c1811d06 0x14c47264fb389a2) (w 0x1b827dac5d30baa 0x1b543604fb78d2e 0x175433086e49f73 0x3ef63798f029f77))) (q (q (w 0x198a7dfc73d1799 0x72416d4fc18402 0x92c0ca82e09f87 0x53e0a78f8c9f8b) (w 0x40c7d04f8d8e0e 0x3f1e2be8af29f43 0x81c0e781c9052d 0x144c2df4fc9840a)) (q (w 0x3f3657989d89f97 0x2bca7e7caf30bad 0x3f462ea85d70b26 0x3f4e38387470bb9) (w 0x177433784bb0ce5 0x1c1c38787471006 0x1a3433741c98392 0x12ee3f081bd0bba)))))) (q (q (q (q (q (w 0x3f5604d80950e15 0x1b827ebc0e9056d 0x11e45f04fd98d3a 0x1c3c2608e7097c3) (w 0x355e0da8d569ce3 0x1c1a7edc73d0341 0x1bcc4784fdd9f42 0x3f864fa85d29fbf)) (q (w 0x2fa27f1c999048d 0x35027f2c56702ae 0x28347f24fe79f02 0x1f0428d4a0d82ae) (w 0x11c47344397872e 0xe8c225842e88e3 0xfce3d0879707e6 0x1b7a28dc08f1069))) (q (q (w 0x2d6a3e0c2d1059a 0xaa461c4e698ac2 0x1adc26086928553 0x98c63744c18d66) (w 0x3f9605089a48d27 0x320a7f4c6f71e05 0x2bcc2e94feb8ac2 0x3ed60d88fb49fdb)) (q (w 0x1bbc2b38b471efd 0x14411280749fdf 0x1b4407c80fb081e 0x28ac5bf81790646) (w 0x1f544c387310e2e 0x1460a4834b0fba 0x1d60e289db1ef1 0x5e643d868910fd)))) (q (q (q (w 0xa92112c5051241 0x244671440f8ed2 0x1f56759891e8ed3 0x22927f8c7b31149) (w 0x25ac2e24ff399c6 0x3fd63c5838892d7 0x22633c21118cd 0x8a41bf4ff782ca)) (q (w 0x5627fcc333066e 0x92a000c0010e5e 0x80c0acc19f1332 0x2666158891e8e5f) (w 0x2db27fdcbe90e69 0x379c4464ffd96de 0x103e069840e9bcf 0x110a7ffc10b1149))) (q (q (w 0x50c60150018742 0x40161348388a007 0x401e0858b830f65 0x24a21acc77d06b1) (w 0x1a1c603477d88ba 0x402e1aa886ca013 0x22322f8c3a70be1 0x28446f500d9392)) (q (w 0x25c04e8000a01f 0x404e0478a76a023 0x405638587550415 0x2d6a80bc08f1051) (w 0x1a6c0e250198a0a 0x2afe55f883ca037 0x2e4a80ec7671119 0x52c5a44b938286))))) (q (q (q (q (w 0x3fce5168ff2a03f 0x2362810c6ed1215 0x17042e2856708a2 0x301e2b38c06a047) (w 0x3fc812c0a1033d 0x40a61318942a04f 0x2f7a815c697123d 0x3c8415d502d8d2e)) (q (w 0x40be0a287969e43 0x40c63e484db0a95 0x40ce34b8b3f0389 0x1b8a81ac08f107d) (w 0x40de40c839f0c5e 0x226281cd0071141 0x74450f503b85f6 0x101404d8ea8943f))) (q (q (w 0x15346b78491096e 0x29241e789870a96 0x2e3438a874316b6 0x1ca2248c14b0ad2) (w 0x29fa394c10d0e06 0x34ec6a04ea98f16 0x247c2488876a07b 0x265c8188c028923)) (q (w 0x15a480f503196b6 0x1ef42a284e0a03f 0x15164cb8b5b1806 0x1b8c34385611bd9) (w 0x1c10a8d6aa07f 0x113c46f50418576 0x20864108330a087 0x2a82822cabf12f1)))) (q (q (q (w 0x3bb2823c2610126 0xce46064eed86d2 0x31060388c40a093 0x168622785a1006d) (w 0x412e4228567106d 0x29fa826c9870339 0xd54494504f96de 0x19c0b5505190f2)) (q (w 0x21e40a588fea0a7 0xdc4eb8992a0ab 0x415e3ca8d4093af 0xa8282cc4510fb5) (w 0x416e469883108a2 0x1e5a82ed04f1079 0x5aa82fc5730ade 0x1c3a830c3351ad6))) (q (q (w 0x1ccc5495063869a 0x419628687449527 0x248a833c9871add 0x55c81850698682) (w 0x41ae0ab8c02a063 0x300a836c6fd1211 0x3aec38a506f8292 0x41ce14a8970a0e3)) (q (w 0x20f283ac3411819 0xf2c61f50779efe 0x41e60a78d38987f 0x227a18dc31b048d) (w 0x35ba83dc8e90216 0x102c60d507d945a 0x3d5260dc6cb0d9e 0x3ca40e2507f8ee6))))))) (q (q (q (q (q (q (w 0x420e0a58876a103 0x1c5452484050a99 0x4202842c565171a 0x2dbc4c950819df2) (w 0x2dbe28287d09327 0x421e3ca8d410711 0x4226001800502d5 0x3fda845c20f0389)) (q (w 0x2f547c44ff782ce 0x21f41aa892ca11b 0xc0028170a11f 0x424612a8be482e3) (w 0x300a849c3390475 0x1bf47c7509581ee 0x425e7d08d389f1f 0xb824c9c6f71325))) (q (q (w 0x1dc060476f8ede 0x40a637d9028a133 0x3f2a84dc29f12e1 0x12242a54fcb8896) (w 0x98c48e44898a9a 0x3af60e88ebca13b 0x427e26684d50281 0x2472850c2ad0665)) (q (w 0x429646f90a3889e 0x23f2853c3a710e9 0x42ae49190a98ace 0x19f433f80e91369) (w 0xcc414a82e0a15b 0x121e243878ea15f 0x1216270848509c5 0x158c3cb86050d6d)))) (q (q (q (w 0x12140828b5b0e1a 0x201c282809b012a 0x121640f8a1512da 0x1414242856516b5) (w 0x42c67a08912890b 0x714859c3730d49 0x42de3778922a16b 0xe4a85cc1490339)) (q (w 0x3f9446f4c45988a 0x419e83387caa177 0x248c48e81851241 0x42fe37a86ef217b) (w 0x42e283bd0771175 0x22ec46f88770142 0x23640508f34a183 0x3c0c49050c3916a))) (q (q (w 0x2302862c913123a 0x431e45c88bd1e06 0x35ba864c6f51241 0x4302865c56913ba) (w 0x276c67a50c196f6 0xdbc71f4cf58606 0x1bd485e50cd8386 0x25b440390c4a19f)) (q (w 0x2474132883ca1a3 0x435633a84f4a1a7 0x430a169c2d30cfd 0x1bbc49450d79ade) (w 0x269446150d98df2 0x89611288eea1b7 0x29da86ec0a11161 0x363c45e50df9b7e))))) (q (q (q (q (w 0x238413288329b1f 0x438e0a48bcca1c3 0x3cd486bd0d710d1 0x3a7e74f8896a1cb) (w 0x20a2873c575006d 0x994874c82f0292 0x1cfc45950eb9b9a 0x41de83b88fc8e7f)) (q (w 0x43be3ee90ed930e 0x43c64cb8a2d20ed 0x1be448e50f3911a 0x43de34f8e3ea1eb) (w 0x213287cc35d1ef1 0x43ee42888551fca 0x151628380ff0a89 0x21f287ed0131069))) (q (q (w 0x2dea87fc903203e 0x247446f9027089e 0x44066e288e096f7 0x2452881cdcb1805) (w 0x145c4725105874e 0x113c860510790a2 0x55c46050c1923a 0x145c46051099206)) (q (w 0x441c87d8fe52217 0x145c41350fb9c12 0x170c88384511086 0x1c8c64f510d8b82) (w 0x23c4174c9f930e 0x218c28b892ca21f 0x435e86e90d6a223 0x2d3a885d10b1099)))) (q (q (q (w 0x21f2889c8511b96 0x15d447351158aea 0x159c75d511790da 0x21e288cc5c50b82) (w 0x444288dc9290aea 0x23da88ed10d0ace 0x24b288fc8630a0e 0x447488c5115a22a)) (q (w 0x2d3c0478826a23b 0x3df441a5121833a 0x211c873885c9efb 0x4a60948176a1cf) (w 0x21b20bbca7d16b5 0x2fb443f51238296 0x2512892c86311ee 0x17042e19107089e))) (q (q (w 0x141c42c51078b76 0x23640498836a24f 0x44a62a688d90862 0x20cc4708e0d11b9) (w 0x1b3a706c85111ca 0x44ae47b88f51dbe 0x6240c784d501e5 0xdc40d48392a25b)) (q (w 0x300c50a8bf4a25f 0x2fd62b080ff103e 0x44be43b912f0389 0x42a45facbf516b5) (w 0x36fc55f896aa263 0x1c06f89aaa267 0x37148815135823e 0x2d6c8988904a207)))))) (q (q (q (q (q (w 0x44c62838bf50a8a 0x2dea5fac50717e9 0x202289bc5070c7a 0x1a1c3718afd0ac2) (w 0x276c0e28cc90c62 0x44dc32485071242 0x44c417a823d05d6 0x261c3db8bf69013)) (q (w 0x1a1c57e880d100e 0x29d25fbc0ff0dc2 0x2d3c35b8dcd0c06 0x1f743eb8987129e) (w 0x2fdc2b0858b0b82 0x2fde283892113b6 0x2e6e40f86031735 0x2fdc48188ff11f6))) (q (q (w 0x1514404863f0c86 0x202617a85072262 0x3baa5fbc1c32165 0x141c5bd50b3965e) (w 0x945914b7ba166 0x44de51c8eb2a263 0xbd41588b7b1dd2 0x1eea5bdc23d1012)) (q (w 0x2fd447e891f2156 0x2dee07f850716f6 0xac419981431d5d 0x2fdc7864bf586c2) (w 0x18d47085139830a 0x314c1998bef1df2 0x300c5ad81430ac2 0x2dec1b08bf52272)))) (q (q (q (w 0x3fc283823d1012 0x25a4883480985e2 0x155c0a185610336 0x2846e549698abe) (w 0x2e825bdc19f0336 0x27f25fac39b099e 0x1a042fc89ad099e 0x14fa89cc4a31bd2)) (q (w 0x13cc1d985f91a96 0x26b289dc2e509f2 0x134c5b44bf597ea 0x3c1289ec9ad073a) (w 0x178447784a317ea 0x25e25fac2f50c7a 0x23c4741913f889e 0x14fa8a0c5bb11ae))) (q (q (w 0x241d9806f1772 0x30047a584f909e6 0x1a042f082b305ca 0x4504251913d0cfa) (w 0x49c2dd82f517ea 0x10f42ab4bb99012 0x128c6a58b3b13fa 0x2fd417a8bb697eb)) (q (w 0x23bc25186430bc2 0x38225dcc8091772 0x1ccc3e985c5223a 0x6a46df8abf033a) (w 0x2fd60c881930286 0x446475d9023106d 0x67439987d30b8a 0x241fe871d0286))))) (q (q (q (q (w 0x255401883990cc6 0x13ec02584e70a7e 0x3824811404b8b76 0x443488e904b120a) (w 0xe642cd81908e3b 0x408e00483c300f6 0xe7c31980830475 0x408c00183b5042e)) (q (w 0x1f744c3819d0286 0x2c402584f70e3a 0xdc41c981a91b7e 0x12e13f85bb047a) (w 0x1f74044898721c9 0x13ec1f285c10186 0x1f4c5c58920842f 0x408e2dd8a7d0e66))) (q (q (w 0x435c861815713c5 0x16ec53e902321f6 0x9f45a249e3824e 0x43ec0cf91330112) (w 0xe643ee8049130e 0x2fd42b0859b220e 0x3dc08d800900f6 0x30642fd837105d2)) (q (w 0x3cc31e85bb1bd2 0x436c482502385d6 0xdc41c88fa6a1af 0x91c21990e09f4f) (w 0x8ec2ff82030742 0x166c1cc841f0c46 0x36fc1b885bb17ea 0x1e8c3ee8761157e)))) (q (q (q (w 0x17fa311c71d0fa6 0xe7c3ef871d9b2e 0x3e9a041c08300f6 0x36fc311819d0286) (w 0x158488387dd130e 0x72311c37117ea 0xe64311827d0352 0x20c5fa859b0832)) (q (w 0xb8c17281c506e2 0xbac07990230cf6 0x129c09385bb0c7a 0xbd424189e30936) (w 0x20e5dc880911de 0x7140798e0b0095 0x37a417582e305ca 0x278c04186490bc2))) (q (q (w 0x49c24184a70936 0x2ee440488ef05ea 0x133c277404b847a 0x37a434085f90d56) (w 0x49c2dd82eb2276 0x12c40488ef05ea 0xe6c6a58ba08107 0x12c04185e1176e)) (q (w 0x12e40488ef05ea 0x12a041c5e11bd1 0x42a43be404b85e2 0x188e2e285c12096) (w 0x1df646181571209 0x1f7e8858b7f1c0d 0x38244a28f8b1085 0x49c2dd91110a2e)))))))) (q (q (q (q (q (q (q (w 0x2fd6321804a93c7 0x1ee1b8807b0321 0x7146aec1a91ab9 0xb945fa80829c0f) (w 0x35744374bf585ea 0x3fbc2e0883500a2 0x22cc0e28e830ace 0x49c2dd88e911ee)) (q (w 0x3e2e31f804a80a3 0x2ee487789e30c45 0x7146ae81768c47 0x2ddc1f284f682ef) (w 0x353427b49e38092 0x118e21d846708c6 0x278c05380790185 0xf9429f49e38012))) (q (q (w 0x361c05584f7146e 0x9f423189e30776 0x20c15982e3038a 0x3e2c32185e10c46) (w 0x49c2dd8bf500a2 0xbac0258bb91012 0x55c417404b85ea 0x67c0cd808f106e)) (q (w 0x12e178804a80a3 0x235c4788e831d55 0x24399811b0fa6 0xccc0a180df0336) (w 0x42cc0e2835d051a 0x3ba42dd80f705ea 0x17ec2f040838562 0x2c8c17a8eeb0157)))) (q (q (q (w 0xbd489b808288c7 0xbc41588ee908c6 0x2024093823d0096 0x20e2b08b468097) (w 0x188e5a683f91695 0x21120bbc5bb02ed 0x23c420884316b2 0x357488149e3833e)) (q (w 0x1cf44f14a37838a 0x30a4f1c0f71152 0x25e4222844316ea 0x241fd80a700f2) (w 0x22a40e2817704fa 0x23bc08c811b146e 0x202409382eb13c6 0x5de17a80f70096))) (q (q (w 0x445c2e2844f2235 0x15660b0855893c7 0x28de47184511081 0x3a431e863f15a9) (w 0x2d1e64982e9000a 0x50c4218b3911c9 0x3aec51b855d16b2 0x25dc88685c50ac2)) (q (w 0x198c1ff82390186 0x14fc4aa863f0732 0x13dc27d84c50962 0xbc0138ae104fe) (w 0x71400180050042 0x2d1c31e81e91c16 0x16ec11e82eb11de 0x2024025817705ea))))) (q (q (q (q (w 0x2d644794021824e 0x23dc47a8e8302ef 0x24a45ac892483d3 0x17142279116946f) (w 0x278c2e04b398b82 0x2ce451b911493c7 0x2846aa4b398b82 0x1c0748eb0968f)) (q (w 0x41125a5cc9305d2 0x2dd617a80211152 0x324c17480e51695 0x2ce428b91149697) (w 0x7146ae8977220e 0x12c09382f505d6 0x2dd63218b750042 0x25e44b9845d1c55))) (q (q (w 0xbd44548921146e 0x3b2a5dcc0210096 0x25cc35b81790aea 0x445451b881f129e) (w 0x25dc45481798b82 0x2ee417581c51aba 0x12c17a802116ea 0x32341e483ac8043)) (q (w 0x34d42ae887d0f3a 0x3ec48181430292 0x67c7f2819d0866 0x1f743e989870f46) (w 0x113c5a385c507d6 0x230449388e50142 0x92c02c819c875b 0x265c3a18a2d0ec2)))) (q (q (q (w 0xbc6c6479d812a 0x13cc27b88251926 0x861788020968f 0x25ca5bacdc511c9) (w 0x3dc5ba8dc51582 0x35744214b7585ea 0x25e45ad8451222a 0x357488b4bb991ca)) (q (w 0x50c0ce80a11b7e 0x28b4331822d066a 0x171c5ad8997088a 0x382c13f835d1772) (w 0x2dd417581e9038a 0xbd440481270b76 0x18fc02580210c7a 0x284227896a96eb))) (q (q (w 0x3ba24b5c8f111ae 0x2e4c59c4bb9854e 0x7141ae8d5d0666 0x3dc89982eb05ca) (w 0x12c0108b7505ea 0x2fd673685fe9727 0x83c00483bd18b2 0xccc19a82af05c6)) (q (w 0x1f744c3819d0286 0x178c6df8abf0b8a 0x7a61ae85bb03d2 0x7a46ae89771671) (w 0xbd45c982eb038a 0x49c404804b0042 0x369431b402196ea 0x25de51b892683d3)))))) (q (q (q (q (q (w 0x2592010c6430041 0x210c4bd883f1c56 0x7146ae81789673 0xbd44cb89d505d6) (w 0x2ce44d089769727 0x25b44ea88071726 0x8417a8979132e 0x1922010c04b16ea)) (q (w 0xbc4010404b847a 0xee61dc84f68043 0x2dd628b82f51241 0x20c37140218042) (w 0x7140508631033e 0x20e0c289db11ca 0x20c1728c890cfd 0x18fc59782a901ee))) (q (q (w 0x198c4d78e508107 0x382c5c9c63104fe 0x6144ed88f5038a 0x18c481f8cc89913) (w 0x2e4a6a6c1c513b6 0x2cbc15481c506e6 0x2e4e31e81851c16 0x18f40418d4d1911)) (q (w 0x20e1788b2f0552 0x32260bf85532111 0x42d2547c96d151d 0x18045474d4d830a) (w 0xbac1788d4c9aab 0x202401080831a9b 0x20e01081851152 0x36b457583dd0185)))) (q (q (q (w 0x9f403c806f00d6 0x25a431184ef0d02 0x128c2fc8bf1038a 0x188e07b86431afe) (w 0x17042e290431329 0x35745bd87330fa6 0x2362575d133038a 0x66c05090dd02ae)) (q (w 0x3dc5754dad833e 0xb944b591330c46 0xbd4175864301ee 0x30dc29f462385e2) (w 0x13cc27c83d70bf2 0x17145d1807a95d7 0x16ec55f81b91b7e 0x23642b4886c80f7))) (q (q (w 0x1ec6ae82172182 0x27dc37183910472 0x3574877407b86e6 0x1ec2b0859d0b82) (w 0x14fc4aa8399038a 0xba40f180091362 0x3cc25182f10c86 0x2bac25382eb0936)) (q (w 0x1c7203dc5bb05ea 0x1b7c20f839f0766 0x39fc0e283730dc2 0x126c03d82e30cf6) (w 0xbc431188ef15d6 0x49c2dd82eb05ea 0x1ee01080831012 0x14210bcd1d1c7d))))) (q (q (q (q (w 0x407c47d46238e7a 0x25cc87f471d90ea 0x35fc31181c51aba 0x178433f868711de) (w 0xbac17a82f105ca 0x2e8e03d880901ee 0x1ec68ec0830095 0x13e41eb853e9d57)) (q (w 0x100457243d789e6 0x310c29f89550732 0xba458580030776 0x38fc6ae90f092ab) (w 0x3a3454d4eb186ea 0x128c4aa8e7f1d62 0x17844778c3707ae 0xbac17a82f11d56))) (q (q (w 0x16ec11e807b1746 0x840418809024e 0x3554651407b96ea 0x255611e84ed09d2) (w 0x35c25d1c4eb17e9 0x13bc1d9800900de 0x178c4aa89691746 0x25ac2f28127075a)) (q (w 0x1cf46d643ad81ee 0x46417a82e7075a 0x84404896b0236 0x190c07b807b0106) (w 0x18e426386e4875b 0x369425881c306de 0xaf60748e7f057a 0xdcc4aace690dc1)))) (q (q (q (w 0x25a624c86a7038a 0x25a427c85fd1695 0x26c455889548bfb 0xdcc2dd82bd05d2) (w 0xf5c5588e2e857b 0x7141b982bd09e6 0xbac17a82f10bfa 0x202409385bb11de)) (q (w 0xeb4010807b0106 0x18d42648b68857b 0xeb637086e30d4e 0x347415ecb750579) (w 0x13b42748a868bfb 0x50c01989fb0ab6 0x1cb407b8c03025e 0x3b843534955932e))) (q (q (w 0xdcc37089699562 0x6324aac955038a 0x2e6c38e418d8352 0x1c765ad90ff132a) (w 0x3ac38e83750319 0x300c09686230286 0x2d6c2b089970e5a 0x276c2b086e081d7)) (q (w 0x255407580f712d2 0x25e45ad84450ac2 0xbc430e82eb11de 0x17f417a88a905ea) (w 0x84404807b057a 0x2a541eb407b8106 0x2c8c46b81e30012 0x66c0ce80f70142))))))) (q (q (q (q (q (q (w 0x15842e087dd130e 0x3c9c6fc8bef1c72 0x1b40a185bb047a 0xd844c882b10666) (w 0x339c64b800881d7 0x3ac71c84fb1d06 0x16ec11e86491e4e 0xac4199806d024e)) (q (w 0x22075c3611322 0x49e5f783931912 0x2d441168227104a 0x3ac32185e1042a) (w 0xac44c8833300da 0xd840418809047a 0x1b82075c02100f6 0x23bc0c6c96915c6))) (q (q (w 0xcc462982e51e26 0x33ec6f28635045a 0x8f45dc836105ea 0x8403d80831012) (w 0x1b14742402181d6 0x180c74d87b112da 0x39c093407b889e 0x2d441998227045a)) (q (w 0xd84158828d1322 0x21a40a588b48107 0x49e047873a81d7 0x42e215ec50511dd) (w 0xbcc42d45fd811e 0x1c761328cfe8c47 0x1cee5bf894710e1 0x712404c4fb1cd1)))) (q (q (q (w 0x1f4c4f1428d851a 0xa34004482592da 0x22a64d98246851b 0x21e2010c0210c45) (w 0x21ba4aac82908ba 0x24a24b5c8470a0e 0x24a476588450e3a 0xba42fd8de88e3b)) (q (w 0x3141f08048932b 0xdc449d40bf817e 0x210c04988e49277 0x24be11e892e9363) (w 0x3e5a4d9c5b51ef5 0x169c7d549e38df6 0x2d2e2d68b7e950f 0x3d4a5bac18517ed))) (q (q (w 0x16e47b04bf58b6a 0x32261538cd697ef 0x2e22313c6ed0c4d 0x1bbc3bd4b898b56) (w 0xf4e37983d28ef7 0x2c0266bc6f51f95 0xf5473a4b018b1a 0x1a960e186a49a3b)) (q (w 0x373a6aac4c51da5 0x68c7ca4da58b6e 0x16d62da90269b9f 0x25825c3c5b7170d) (w 0x16b463049618dea 0x318637c8cfe8b5b 0x3d3a2d7c5af1ec9 0x1bbc6034cff8b56))))) (q (q (q (q (w 0x275e37e89d6980f 0x3712717c5a7203d 0x169c3dd4dc58b72 0x39d62d390ca8f77) (w 0x3efa73fc5b11e55 0x1bac7494e858b72 0x28362d38a0c9d27 0x2e2263cc6fb18f1)) (q (w 0x16ac66b4b898dea 0x2c0634e8b0099af 0x1682755c5b31efd 0x1bdc53f45a18df2) (w 0x2f9637b8be49d63 0x12222d3c5a7180d 0x1bbc50644898b62 0xfce2d583f28b63))) (q (q (w 0x2ce22d5cc1f1c4d 0xe746424a0d88ba 0x12be40d84af098e 0x2bf259cc43311bd) (w 0x217449388f11df6 0x21dc2b488fc980f 0x9943018c60990b 0x22f445c88c1105e)) (q (w 0x32166428b5a98c3 0x242275dca611831 0x18043314ed38042 0x2542478c229dc3) (w 0x67c27084e30136 0x1ac407f85b50c12 0x243c73d88571d36 0x1d0c4c3896d100e)))) (q (q (q (w 0x236a04ac81f142a 0x31d44314c238c7e 0x39ee7158689011e 0x211c63ac08f18e9) (w 0x31d442d4ee99052 0x5dc47b4f27907a 0x31d447a41779e4e 0x5dc63ac84310c2)) (q (w 0xa5419b8b3682ef 0x19c410181430292 0x1ffc26d82472242 0x207c53b8a01130e) (w 0x23c13286e90e86 0x218c42e88270d12 0x3cae285884710be 0x3ec22c902f1ef9))) (q (q (w 0x1d0c87e8c9f130e 0x144428c808f04ca 0x214c437883511e2 0x5de63a81771e56) (w 0x216a28cc6891245 0x3c9c4774f2b8a16 0x3b4c0da81b31e4f 0x3d4e1c683329e9f)) (q (w 0x379462982f11af5 0x10e45b44f6186c2 0x2eac2e78f658aae 0x59459e8ab11576) (w 0x3d841b08de50afe 0x404c4174abb9772 0x28b489081491c9e 0xba2774c9971dd2)))))) (q (q (q (q (q (w 0x37c04180ab8156 0x8b45f7857f02d6 0x2644199806d042a 0x39627bdc3610562) (w 0x1a142ad85570566 0x3ba677488ee9efb 0x2d627bfc0ff16fd 0xce4723cbbf1c8e)) (q (w 0x22ca7c5c2550726 0x15ac5df4f95966e 0x23d44748d5910de 0x31127cbc33911ee) (w 0x29ec7494c459bba 0x2f6c6914fab9ea2 0x240c77e88c10916 0xe4c1758be69dfb))) (q (q (w 0x24b27e5c2f11f7f 0x3b3a77ec87d1dfa 0x3fbe2eb866307c6 0x215c07f8edb132d) (w 0x277a76dc8eb1d06 0xcba809cb2d1ad6 0x2d64765432f855e 0x2d3c431501f951e)) (q (w 0x2d3c42f502396b2 0x50c4b98edf2046 0x13ec2d1832f225a 0x2c9c2eb85d5176a) (w 0x2ed64cb8a2d05d6 0x174a811d1251209 0x82a7d9c58f1f66 0x76402e874d0ea6)))) (q (q (q (w 0x158412382492252 0xe7c4418b311b7e 0x50c4f0800b1f66 0x180c0bb832f225a) (w 0x2ed422286550c16 0x864118822718ea 0xc5416a823d051e 0x95417582f1164e)) (q (w 0x2e3452487f10726 0x301c37487a71402 0x8476d896d100e 0xbc41c98d5b1e9e) (w 0x21ea02ecf4f05d6 0x1d4e42f88f317da 0x35ba02ecef500b9 0x241443f8bb5811e))) (q (q (w 0x2ed443d4bed908a 0x172813c8411202 0x1114749405d85e6 0x13fc1a285d7205f) (w 0x2d6472384fb166e 0x410e07f8946a07f 0x40fc43188c3120a 0x22cc75588e8a08b)) (q (w 0x410c480504b906a 0x412c822885f117e 0x301c0e2827d18ea 0xe4c17882eb04aa) (w 0x8476d805d1e9e 0x28b44b688070fe2 0x391c8115043932e 0x356419c8997145a))))) (q (q (q (q (w 0x408c6ac8efca047 0x35643a94efd9f2e 0x410c1788efd1202 0x1747a78997145a) (w 0x17617980211db6 0x89c596816302ed 0x8f41c982f1051e 0x5da3a9c05d1e9e)) (q (w 0x3bca0bbc75306be 0x3d3c0bb82f1145e 0x17544c08c6a82ef 0x5de17981768ea7) (w 0x252480c35f1a91 0x23ac488890b0d12 0x40ba04ac021121e 0x22cc2eb8511068a))) (q (q (w 0x2d6481f84fb10a6 0x39ec57e43459c8e 0x301c1a288f710c6 0x201c3f8839304aa) (w 0x3ba21a2cc7512da 0xd141758c1906e2 0xd167a78177012a 0x18a442e80ff16f5)) (q (w 0x144474988f08a23 0x12d40e282bf06da 0x111427d853d0d62 0x17542e98b311aae) (w 0x1a245df86cd0ac2 0x25b440988070fe2 0x95419c8997145a 0x2dfc43f44b5845e)))) (q (q (q (w 0x230c0e280ff06da 0x8bc25a88f710c6 0x21fa1b6c997145a 0x23dc43188c31efe) (w 0x2c4c60c8e471aba 0x28b4779833906da 0xbc40bb8095132e 0x307204acf4f068a)) (q (w 0x2dfc43e836d9aba 0x21844608ef301fe 0xd14178809511ea 0x5dc4cb8a2d1e9e) (w 0x3bcc65f8084812b 0x14f42688ebf0726 0x21ec2c085d31662 0x22fc59380ff16fe))) (q (q (w 0x254486885f11e6 0x28b402e8f4f0042 0x175a02ec177132e 0xbcc02e408596aa) (w 0x24447418b5880bb 0x3c9a04ac90f121a 0x3c9a0bbc05d0512 0x306411b8fef08f2)) (q (w 0x2547e581771626 0x17602e8f4f0042 0x174c04ac53118d9 0xbd4179805c82ef) (w 0xd161d388fa80bb 0x12d62e98ab11f75 0x12d42c686a7042d 0xe4c01085119212)))))))))) (q (q (q (q (q (q (w 0x276c02e8f4f05d6 0xbac75d805d05e2 0x17617a8f4f00ba 0x6f474984590f29) (w 0x1a44347860b0c12 0x216c2858afd151e 0x248449188ef107a 0x24744b688070fe2)) (q (w 0x14c622989b288b3 0x389410c827d08b1 0x3d3c1c982f304aa 0x3d3c1788fbf05e2) (w 0x3492475c38b0d9b 0x23ce1e48b310ac2 0x26063668ef51175 0x182c22288f30039))) (q (q (w 0x1a443478a8f1f56 0x23bc42d8afd0a16 0x24244b68813100e 0x86401084591242) (w 0xbc47128923046a 0x1b3419c88eb05e6 0x34c222cc91d1e9e 0x182431487950aee)) (q (w 0x1a443478a8f037a 0x44bc42d8afd0a16 0x204c403883d11de 0x964490892312da) (w 0xbc4589826504be 0x116448e8f4f05e6 0x2a3a12cc8eb1302 0x7212fce79127a)))) (q (q (q (w 0x1e5222cc5d7158e 0x174a2bbc1bd0aee 0x2c7c2f08d4b1676 0x17471282371fde) (w 0xbcc12c8f4f05e2 0x8448486cd0716 0x1b3679588ee80bb 0x17612c863d00b9)) (q (w 0xd844c88e350725 0x1b344b9425985d6 0x85c34382f31242 0x3a3402e8f4f0726) (w 0x23ae02e82eb05e2 0x23aa479c57f0ba9 0x3d3c02e82eb1d76 0x23ae13a888c80bb))) (q (q (w 0x25924c0c6451119 0x303a1e9c3d30fe6 0x201c50647f38296 0x3a0c4b68979146e) (w 0x25b43e98178946f 0xbcc7418a370352 0x2a40dc41799212 0xcd40b381630012)) (q (w 0x28de1068f2f1dce 0x201c88a81a91419 0x249c4b68b5b12f2 0xbcc7418179121e) (w 0x5e602e888d0c8a 0x22ce4598505116d 0x24ae547901f1255 0x2836476850b10b1))))) (q (q (q (q (w 0x217c563c68910c5 0x180c3598edf0a16 0x201c603892b141a 0x24840bc81b312da) (w 0x301e0a48b4e82f3 0x230443e80ff20dd 0x218a607c8f510c2 0x3076423885f1dae)) (q (w 0x5e602e898102f1 0x31d642e8f7f10f1 0x5e465fc05d1d89 0x3b0c0488a6482f3) (w 0x23dc422886311ce 0x2d4c77b4d258a16 0x352602e8179111a 0x3a0c4bb892b1241))) (q (q (w 0x3b02723c2f30c8a 0x391c4464e7996a6 0x1744464e4780ba 0x1745a9888c9cf7) (w 0x24ae495897696a7 0x44ac59b850b1839 0x13ec2e98561102a 0xdc449083391256)) (q (w 0x2c4c6a48e471832 0x5e45a982f30726 0x3b1402e888d0c8a 0x2a64775417980ba) (w 0x21d25a9c88d102b 0x25e45c7897b0352 0x2a3c301825f1d96 0x3e1c5ad497b9d06)))) (q (q (q (w 0x242c348868f0432 0x25ec4948915038a 0x25ee7418a8f12e6 0x268488a81a91085) (w 0x25ec487892716b6 0x25ee741896d0fa6 0x21d260ec6cd1735 0x23b445c88591efe)) (q (w 0x23c463a88bc9a93 0x23047bf887c98eb 0x3074723c8f510c2 0x28b4746cd4918ea) (w 0xbc44bd81ad132e 0x1745a982eb05e6 0x1414484497b82f2 0x244428288f69d27))) (q (q (w 0x2234322897a9d77 0x191c472497b80ba 0x3afe4878979089e 0xdb2760cb9b1235) (w 0x15da1b6cef305e2 0x347c0e28d310432 0x1a4434788b910ea 0x1ad45cd860b0c12)) (q (w 0x201c17582f10d6e 0x1745a9896d1026 0x3074506417982f2 0x246a0bcc92102f2) (w 0x39e40bc892d183a 0x24744bd805d111a 0x15de1b88a2082f3 0x223432282f302f1)))))) (q (q (q (q (q (w 0x1784775417980ba 0x5e665f81788c13 0x201c76e8e290d65 0x6c1d4468f92da) (w 0x1a3c49143a98bda 0x25f2347c921123a 0x243c4888689127a 0x3aca4bdc90d1216)) (q (w 0x25f615885e11772 0x288648a82651075 0x8ea5a9c97d0d1d 0x5ec0b182e503d2) (w 0x6e41978b2d0662 0x21420bdc20d0726 0x145c0d480ad21ce 0x1f4c0bc897b02f6))) (q (q (w 0xe4c1068ee71256 0x1d9c17881c506ba 0x2b65a9896d05d6 0x19c1728d69015d) (w 0xd743238b2d0662 0x3b9c05681b5041a 0x13ec0bc87670726 0x714106835d1256)) (q (w 0x2b65a982eb05e2 0x248a057c3a11825 0x17847758921015a 0x175c48440ad85e6) (w 0x2e6c32a84fb088a 0x244c4b687f10c06 0xbac3b3888d0042 0x13ca0bdc39104aa)))) (q (q (q (w 0x15ac09441e999d6 0x21dc0ab873b0696 0x1a0a094c8fd035a 0x21dc24d8805052a) (w 0x2c942e983710b46 0x3c1447e81290726 0x145c35989090d0e 0x1cc438b880709f6)) (q (w 0x1d0c4b68b9b130e 0x5e445d885b038a 0xbac34780ad0bc2 0x180c0bd82f105e6) (w 0x225432388e68253 0x435c4228bed0122 0x7a2398c1b5035a 0x174c1b885a30936))) (q (q (w 0x3c143988393164a 0x444435989110d0e 0x2e6c4c3880709f6 0x4a40e2874312da) (w 0x2b42f081790c06 0xbc417982eb0d1e 0x248448e891302f6 0xc845f58d22815b)) (q (w 0x175a094c7750f86 0x5ee2918e0107ba 0x20f4132898d048d 0x1d844c3819d0286) (w 0x6d40f4cdbf0e86 0xe3432180211212 0x3d4a347c0ad111a 0x2b742418671052a))))) (q (q (q (w 0x3dc5e6814320aa 0x2e3488089870ffa 0x242c0da883f0e86 0x3bec470888f0042) (w 0x2b4321868f124a 0x1a3e056864502f2 0x2d6405d812b10b5 0x372c41e891f08a6)) (q (w 0x261c391819d21d6 0x4ae86f8dbf0e86 0x2114391c1491d09 0x4ac461887f11ce) (w 0x24240da812b8c86 0x2b4446802105e6 0x1cc605686450d1e 0x6d46e68127107d))) (q (q (w 0x191444680211216 0x49e056868f0e62 0x2ee408d81190519 0xa36322846305e2) (w 0xa5447e856b17d1 0x1cd41a581491e72 0xc82231c8771e6a 0x13e2347c34b0292)) (q (w 0x44f4172867d0bf2 0x118c398c4a32272 0x6d445d86431b7e 0xa3444680211212) (w 0x248c0bc80ad024e 0x93c0ad0c8a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(6,1188999232510689289),(14,515043509127709532471063355532),(16,7121267441558950232111),(27,1585329197751697487),(28,62870046267194771252543623),(33,954875282531164297),(35,109960827576454),(37,131956832059439),(40,86446239720610825192726550),(46,74961296891865898507026479),(58,9334921794992437723281),(61,2596457950851410630761258081255503),(65,76473524226164749350920365),(66,1013424279059169433),(74,8892344074405005230233),(85,124806852133014),(86,623996742056120854968024432734),(87,118761684787223),(88,113261375783055),(89,117659959230615),(95,435805674616520401644369838214),(108,121508115734677),(117,981886983817609243),(144,12618090910408166268998),(145,12322934001327489499150),(147,41875712499076111890747495414609420382),(148,68626344792006845190309010120823250970),(149,23021349504840200642501845823824290251060835762223),(159,7933036814230610911367),(162,224852074258438),(167,213858971246598),(172,3468199578132176617486),(174,707150362641645626),(182,119859250954395),(183,105558351282222),(184,119859250946183),(187,1085491220019675289),(188,76171477184658633355427934),(189,76171292766769587997114524),(192,1835103),(194,139104932995265),(198,5132063721131303298379849269674134),(222,222104838832168),(228,503638508511097501598698292581171825311783),(233,31131758528153741401669642),(235,10847144907794660253719),(243,126456052433063),(244,510088122598829433119692275759),(245,55012618834602977764950150),(248,1139544312226996437),(252,4868293345967603203088656224075916),(256,70427603630808318149271692),(267,1139544862250991793),(272,7464233779847732961745848897241160),(274,136353803935833),(290,747804643539490373091471999016),(300,76473524077542662844252320),(303,41210733378203052683801998240185581662),(311,33851841631294956146851856),(315,98967926202513),(325,864788446912544912),(326,76171292793791185224687799),(328,1080969475564880016),(329,7969961829225159319755),(331,17833685210871661313736710),(334,1135043461982617789),(336,544988887534764112),(340,1139544311555612853),(350,117655865139289),(361,1094498966950027442),(390,136352328237208),(392,136351657074840),(397,91276150149420264703877134),(402,4722789853673566847002),(407,7121285486198928941203),(418,8486484108109022879815),(428,37478951172067865624117276),(438,869295344135151761),(459,36271058496239748084465688),(468,59485062437019035034756677438475403335),(470,5132063721131487806354082523152557),(476,1040450275608486038),(489,36574286196933771584536624),(491,74961665925842512922214550),(494,1094495120404390089),(504,3099404326940615180298),(505,8276050093369543095791263295307786),(518,118207567044679),(519,34456525915544701768908806),(526,435806883542358030672054009992),(539,864791196094308504),(556,557135888315051691075982991500),(561,601704751305824491366464839694),(568,132505379938449),(574,8929233021562958790748),(576,1080987070167130256),(578,2596448041890339823107173245116431),(579,284752506234715910802440798214),(580,856689267197407851383156326406),(584,73145768047350147376177199),(586,34457559077345613054541842),(599,73148092724472930144239754),(602,5132063721131672278288523104493728),(605,1000367381845531651190460612648),(608,931043344366755122988932988980),(648,5132063721132225536491148067209312),(652,138546586230899),(653,963849490866233359),(655,136903762043084),(664,100949475365900790123339790),(665,136903761952921),(674,4722803383716654276633),(684,8117553796212875042955),(699,869290946961080477),(719,1135030266232520860),(720,4169432588352093806640),(723,563013731606028348),(724,38689205292383034577305622),(725,1085473625619226784),(726,4722803382616403951638),(727,100953791849970842697588750),(728,1032536902406527520764768780347),(730,1288077327485755417),(739,544988887534731344),(760,108202661326189092844003375),(766,10551960980965583724561),(772,9298276039463301243063),(781,1121530462063894697),(785,12953509912),(787,13577366650333038387277),(788,37783396483989687744757812),(789,4132561606655254822952),(816,15906513073),(822,916177787583101432530488442964),(839,1414199006430904349),(841,4612194976866689835055),(842,162181455118376),(850,9335169527061702738093),(852,1135041812513841332),(867,7627097173532180577970737516093488),(870,117657945710681),(884,28455207006),(895,213856219643910),(896,13651153631026661179442),(897,216055242899462),(898,9335174029561080512725),(899,213308745809960),(900,34456525915544702910005266),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,3449143),(905,4722875446807511965744),(906,576514084926357584),(907,3547451),(908,91583030719802836081188878),(910,343045836792523104383666230093091305095215),(911,3186959),(912,3481873),(913,576504186972381201),(915,3186967),(916,25993897478173524536410118),(917,3449113),(918,3514649),(919,6309209837414713049102),(920,623996742166805837305708396727),(921,3383583),(925,10552519480648845975574),(926,19261292638),(927,963872585308356635),(928,1139516821147631770),(929,28992077918),(930,213310893555784),(931,3187043),(932,990912328437547147),(933,3186983),(936,3186987),(937,599230989209031176004224843936),(939,3350827),(940,1288082823433101326),(942,3468204084480583057422),(944,3547439),(945,113809252556943),(946,3186995),(947,106114953126063),(948,1288077327485820945),(949,3383607),(951,16624574905800796888285198),(953,3547447),(955,3416379),(957,14020088509751603503133),(958,1135026965348057115),(959,136355885244595),(965,3547457),(966,3187015),(967,3099395317538511470598),(968,218258695880776),(969,3318099),(970,222656742391880),(971,224306009833544),(972,1441220604597854256),(973,1878064824006098994),(974,576512432504356875),(975,6774557567550973927755008600244294),(977,3383631),(978,2810191),(979,3481935),(980,3514703),(984,508960090381549647),(985,157236001693722),(986,186368428949510),(987,3383639),(988,2842967),(989,316947410253454002462005059606),(990,3514711),(992,16980476085),(993,3383643),(994,2842911),(996,3514715),(998,37480131907821365445066780),(1000,68725987041368),(1002,9298276030114096889970),(1004,1099011914909311159),(1005,68725987041360),(1007,5801383221124669970696993820581910),(1010,3449191),(1014,1842015679511912458),(1015,4132561611054912176172),(1017,12654889822959450636302),(1018,139104597278781),(1019,1121530463808848081),(1020,1094495120471548054),(1021,3383667),(1022,3416435),(1023,3449203),(1028,995414823251222622),(1029,102266595106962),(1031,1441222253865295901),(1032,36573880323514957748928556),(1034,9298276039460415529135),(1035,4722929496601989464156),(1036,139103053611165),(1037,986403780940742794),(1038,9187577559523492823249),(1039,28186771550),(1040,846779546229653676),(1041,38689869442725882091987023),(1042,623994322949769726585100550232),(1088,819750799357165583),(1089,123709286916303),(1093,8264925050529462878257),(1108,3468204084480851525646),(1113,8265105217604838694970),(1141,106114751733806),(1145,1139534415481405600),(1152,986394433816969373),(1173,5111781311528574055189794104524888),(1175,1080969473349263407),(1176,12322934001327489499206),(1177,14832836817),(1178,1360113478899417105),(1179,2629919),(1180,176477924704278),(1181,1085473624679514269),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,69518842983037269615321177),(1185,576512433712496688),(1186,9150666047626010296409),(1187,157236270161942),(1188,86447346669393527331102742),(1189,4722789856971967348750),(1190,102816283074587),(1191,3449209),(1192,544999332492353596),(1193,1008908577555570715),(1194,8855139796093801996316),(1195,38690090862199908333699086),(1196,119311441690777),(1197,3383599),(1198,117659959230487),(1199,36574175471427285135523865),(1200,4464634536727109369936),(1201,1585337444088873040),(1202,13872496542763753201752),(1203,1035947773545725979),(1204,9150688575523980214422),(1205,7895909108658951888924),(1206,27717009502),(1207,38690090808156164995727385),(1208,4722789854223926706202),(1209,576527280542302296),(1210,981878737481195666),(1211,76171477310785256680046680),(1212,576514084926324816),(1214,623996742166801319410550628526),(1215,2629935),(1216,1892398),(1217,116562259992721),(1218,111610833289350),(1219,3547423),(1220,75264118786712700272099528),(1221,11142297321521979711530),(1223,91280836198875739233411086),(1224,1094478076094898346),(1225,544997683627565103),(1226,76171477315283913270509718),(1227,28723642462),(1228,102816619585650),(1229,8855139778499468304443),(1230,96722109052218387995303995),(1231,100617260548135),(1232,12987016787982040104977),(1233,968386083359498375),(1234,157236270161934),(1235,226507985788976),(1236,1094477525801844870),(1237,8965959893570152513674),(1238,138555110105300),(1239,118211527385238),(1240,9150512881256066572303),(1241,12322888959833724805134),(1242,102266796662930),(1243,139104596893867),(1244,8043694750228364476572),(1245,8154325639884241059904),(1246,1013430325634900122),(1247,1918668573440794230794),(1248,1139547611231568050),(1249,38689094508320955335622670),(1250,851266649557827642),(1251,106114416181401),(1252,842269349062525062),(1253,6936818045462168944774),(1254,1085491219751624864),(1255,1121530463808848073),(1256,1139513522008596634),(1257,106114953085081),(1258,3514721),(1259,4169401060405050613807),(1260,1085491219751575712),(1261,139101174472872),(1262,10589007612394208985168),(1263,842259452384133254),(1264,102814874558598),(1265,13577312602188029632529),(1266,2580767),(1267,138553499058305),(1268,1008926176184377434),(1269,12802616916633994362940),(1270,3099395317540793450536),(1271,1013431426891784399),(1272,1139534415280070816),(1273,1139534414675706009),(1274,139103322218696),(1275,1139531664957218976),(1276,12953419929),(1277,1139531116141191322),(1278,1094495120471548102),(1279,1139534415481012378),(1280,3481903),(1281,1914056233065955342),(1282,1445681871819423758),(1283,1013430876330262681),(1284,38690090862208706373009430),(1285,176475307655190),(1286,8486466127797655748697),(1287,2810167),(1288,157783609884694),(1289,76472860111866094232944800),(1290,3449175),(1291,2810143),(1292,3468384250458057949206),(1293,2547999),(1294,20335034462),(1295,38689426680315922522431502),(1296,8855473062466562695215),(1297,1139516820342284448),(1298,139103053766856),(1299,9150593984536427307062),(1300,37782510954694209209499677),(1301,3416445),(1302,3514655),(1303,106115557187752),(1304,31133086873890274165309457),(1305,1589841041568530480),(1306,986407080079573139),(1307,37222826195202822962800470142861189272),(1308,1859791),(1309,18136064257745605194104854),(1310,986402131471908998),(1311,1139547611231699122),(1312,94018647244934),(1313,842273747645841542),(1314,38688024574640084908032014),(1315,2892111),(1316,3416411),(1317,247725469041106958),(1318,136352327803005),(1319,9298172437973059895374),(1320,1139547611231748312),(1321,136352327802993),(1322,2744607),(1323,360331405596770321),(1324,138555109933185),(1325,136355549806721),(1326,136354475802753),(1327,1117015865105063990),(1328,1139543209829310624),(1329,1139543209829392544),(1330,396364600662237198),(1331,14631485535),(1332,990912328639307915),(1333,1134992872366907451),(1334,138548934615101),(1335,13208413754460270542886),(1336,1008926173768187931),(1337,1117019166458519654),(1338,1035930179346415643),(1339,70375052591118),(1340,869297544702107818),(1341,3481969),(1342,1135030266030686301),(1343,1441222253865197585),(1344,8929070911221921120426),(1345,6494024117452704669832),(1346,8486484158686758821927),(1347,12765583798204147130397),(1348,203963098349590),(1349,103366642786347),(1350,1135011022429847708),(1351,576527279736995928),(1352,12550840474),(1353,157788509052988),(1354,116011027513491),(1355,842270998531358858),(1356,1859759),(1357,76473561110659443088392348),(1358,13872528070710057959509),(1359,38690238458685343715180594),(1360,38688024574640084908064782),(1361,9298167940976341516444),(1362,175934545068097),(1363,226512079945793),(1364,972895731106144394),(1365,13872528070709923864664),(1366,792358097817877920942008238145),(1367,1139531116342493384),(1368,1117027414004408500),(1369,1008885487811026959),(1370,990912328639144083),(1371,9335169527061367455956),(1372,11585073225236054728730),(1373,42041866003510659266963193862402007214),(1374,1103514961828012178),(1375,1080977169931051089),(1376,9298248997517256466510),(1377,1013430327178813600),(1378,1085491220020134095),(1379,9297843626821280489496),(1380,1139544860908855483),(1381,1080959577744744497),(1382,1080943079768596527),(1383,13872496541113814605912),(1384,8302003222551797006486),(1385,8486470663288824971407),(1386,8486470663288824971398),(1387,7969961830324536705174),(1388,1013428127551529110),(1389,1094495120404332698),(1390,68010157995616555272192150),(1391,1013431426891849928),(1392,118211594215559),(1393,995413729243398294),(1394,936862535503896711),(1395,114912791191690),(1396,134704738697416),(1397,5132063721434125112150308842307734),(1398,123709622509772),(1399,7084401006900703273116),(1400,968389382498336903),(1401,136904298930380),(1402,136352328163480),(1403,121510196502728),(1404,9298280542513307254996),(1405,123709890977992),(1406,13872528070710125060121),(1407,1139544862251253969),(1408,9335147007962980720844),(1409,1139544862251253964),(1410,864791196027125912),(1411,9187577558973267247304),(1412,126455515504774),(1413,8486326530506415587462),(1414,1013431426354913487),(1415,8302007728900404797600),(1416,14631419999),(1417,106115020226720),(1418,136355885326525),(1419,58337054090517623562469515),(1420,134156727500975),(1421,8302007728900605739158),(1422,74960522106096258303393944),(1423,132506252378321),(1424,1042418960044743255793500348454),(1425,1094477526070509718),(1426,123709555318944),(1427,9150598488137598763160),(1428,83022926962826),(1429,1094477526070542490),(1430,869297544030929050),(1431,1974499),(1432,123709823721632),(1433,9335169527061367455961),(1434,783705505234690097),(1435,9150422813659485626426),(1436,12323352834443634589710),(1437,133605831188693),(1438,1139544861244612796),(1439,136905573990569),(1440,118211594494102),(1441,819734300642893839),(1442,8154384215269987958920),(1443,599232500218713710257996415126),(1444,38689205319407381657108502),(1445,1288082823701569558),(1446,120410617782426),(1447,157236001456153),(1448,1094498968359362743),(1450,123709622419609),(1451,1013430876196315281),(1452,563016481593081944),(1453,576514084926357592),(1454,4722789871818260496410),(1455,563003285842837578),(1456,27506161805062804009533446),(1457,1855551774074085405),(1458,1121520016703504534),(1459,139104597278893),(1460,990912328639299788),(1461,423368604898213902),(1462,175930249584669),(1463,563016480385097815),(1464,8855450584058294812829),(1465,138554371711148),(1466,1139543762806513837),(1467,13355909257),(1468,134702725243050),(1469,86445796998759653233254422),(1470,14905478154052828536876),(1471,1288081174434127894),(1472,1040449725517127830),(1473,157783609982998),(1474,4722803380417380696086),(1475,396364600662482970),(1476,1585333595798102089),(1477,106390195037559124554121241),(1478,27918336094),(1479,4722929486155689426973),(1480,226507516026928),(1481,626471111014243031384363171990),(1482,576512433041326102),(1483,4722789869067065245721),(1484,118761685926023),(1485,4722911480553876996184),(1486,62870636635062723996123271),(1487,1950088878576943126),(1488,8486475169637500305608),(1489,72544072590572631522328727),(1490,75264635363109005894017224),(1491,1121520017039089872),(1492,1288079527045947421),(1493,130307229155533),(1494,1121530463808970968),(1495,9187564034979104710865),(1496,1139547611231781084),(1497,1558296054712582203),(1498,1288079524361379857),(1499,9298276039463033012434),(1500,869297544702107822),(1501,986403780672577675),(1502,170430141227058),(1503,4612231017210527318076),(1504,69521536631065378811396296),(1505,1842129483595890698),(1506,869297544366366874),(1507,1139516821147631786),(1508,100949475365906288218857546),(1509,1040450275608510671),(1510,157235464585233),(1511,1585320401054597185),(1512,133605831123122),(1513,508950193568432145),(1514,1842040971433844776),(1515,9187573055923462799573),(1516,869291496716894365),(1517,23287824478),(1518,119861331779735),(1519,9003105606939157643476),(1520,1085491220019650705),(1521,123708816728209),(1522,66526762246192),(1523,1085473625149415592),(1524,69290938346567771454956415572857290778),(1527,1139540462862344379),(1528,118209782145162),(1529,968389381894627466),(1530,12322888959833657655343),(1531,355810761995763734),(1532,990912328639324365),(1533,9187573047126564462797),(1534,576512435188613145),(1535,1094492920239800467),(1536,1040449725516931207),(1537,70375052623894),(1538,103367400792108542938767439),(1539,1288077326143430681),(1540,136902151143596),(1541,16711688364),(1542,70375052943420),(1543,614082943879789439544110022750),(1544,1139544860908806301),(1546,132504104632497),(1547,544983389170769934),(1548,106115154477228),(1549,7707632599820903830486333428211784),(1551,1085473625619144864),(1552,5050916744907202214458887868367052),(1553,132506184319054),(1554,9335174029560409325768),(1555,1139547610761887957),(1556,118761685434451),(1557,1558314196654506013),(1558,103366643630131),(1559,103366642786331),(1560,3039579),(1561,8929206035155875692742),(1562,1085473625686147217),(1563,1139544311555875029),(1564,1139544311555596466),(1565,12322848430735546228806),(1566,1012735900909727103666564030482),(1567,56831352556529929865878990329846833225),(1568,130305953980587),(1569,972895730300936330),(1570,7121285484549527306385),(1571,827043686091145484349154623558),(1572,62871706699349633019265160),(1573,1040450275608510665),(1574,11843386209406458495064),(1575,38689205319407381657428028),(1576,9334894772295564476554),(1577,1139516821147566234),(1578,986391685037965469),(1579,29319808829428677921341469),(1580,1040450275608019079),(1581,1089975025887764626),(1582,8929066404872709161106),(1583,968390481809039495),(1584,41210936217145906895905966994378670127),(1585,170436315242518),(1586,12684984487),(1587,846779546028187787),(1588,118207768879242),(1589,8929215044004330766538),(1590,1085491220020101280),(1591,563001634830377008),(1592,1121529913046409394),(1593,846824740312332085432238661702),(1594,708174245916458613843268862046),(1595,8929188018558074314926),(1596,7708107968796173888456230609363004),(1597,1085491220020125856),(1598,1089990971021205705),(1599,8929264583050610270409),(1600,118761684885527),(1601,120960977158219),(1602,8043483048054488809560),(1603,73148129640483477639512268),(1604,8966135536155247419546),(1605,1139514622124392616),(1606,121510733349021),(1607,972895730502123655),(1608,1139544862318362829),(1609,8929061901822569136274),(1610,1540294300318351379),(1611,1040450275608289415),(1612,9298280542513307295960),(1613,9298280542513911234761),(1614,12684984488),(1615,1072084487061781021328693927950),(1616,1441222257891876923),(1617,70126220951342823417364654),(1618,3320756248072293531654),(1619,6937411063155531667585166083743820),(1620,842273746773524627),(1621,1139540462862180509),(1622,136901480054956),(1623,1121520016703463627),(1624,623997044361407791259610415304),(1625,139100905865373),(1626,8892393620597372199057),(1627,1288081174165667865),(1628,130306826453197),(1629,9335174031209609765079),(1630,118211594469399),(1632,5132066197314388150353245138157755),(1633,986403230916870298),(1634,1094478076094898330),(1635,1121529911972421813),(1636,1139544862318100653),(1637,76473745663681218024734920),(1638,76473745663681217957617864),(1639,56825896802486888877424785),(1640,1121530462131069129),(1641,9335174027361318961352),(1642,846779544618852499),(1643,12987052816778924777545),(1644,986399382491603098),(1645,8929206035155875651785),(1646,1540279456911474743),(1647,8265136760399987286172),(1648,1842034374364004401),(1649,157236001693710),(1650,9334921798840191492241),(1651,1094493471136735379),(1652,1121529913046376658),(1654,1288079527045980215),(1655,851282596369686674),(1656,1094477525197996179),(1657,1562800749489078286),(1658,1139516819335487633),(1659,9335169527061703000269),(1660,1139543212782157992),(1661,76473708765688919074701484),(1662,38690090848694061817856065),(1663,4169401060405050466326),(1664,12618090910408166268950),(1665,968389380350853254),(1666,4612231017210124443708),(1667,8966090515553747280019),(1668,8965964399367460831366),(1669,8966104026902922125513),(1670,9335174031760506552529),(1671,1139547610023592096),(1672,423368604898238478),(1673,1139544311153000629),(1674,1139544312226742453),(1675,4722789854223926640666),(1676,837755298705260571),(1677,1121520016837714127),(1678,497712046973484638866670493838),(1679,37783396502006285545832488),(1680,97318457401482),(1681,104575551798932480008347677),(1682,41875347351334291982979126257836023833),(1683,136902151217339),(1684,972895730904776839),(1685,57128644878783260614418486),(1686,1013428126947156118),(1687,68010231737541454230691894),(1689,299610809242050439560963653672),(1690,224854087524358),(1691,175930249584693),(1692,1747432393037717551),(1693,222657211752454),(1694,123709890822301),(1695,1441222253865295925),(1696,1819489987075645487),(1697,102816485294234),(1698,1139540463198052540),(1699,6715263414508368551990),(1700,708171223601909577270332014686),(1701,133605831155925),(1702,1139543762806513847),(1703,981904030141407378),(1704,1139544860908757171),(1705,120960977551507),(1706,8855450582408893153424),(1707,1013430876330533009),(1708,106115557032093),(1709,869293696008650897),(1710,106114483200145),(1711,1094478076094660755),(1712,28723388481),(1713,62871485144761566481203340),(1714,139102986313901),(1715,1121529913046163637),(1717,103366643761299),(1718,544755278406032920444406988938),(1719,157236269916174),(1720,1139531116342476954),(1721,133606099534002),(1722,9298023808193931870364),(1723,9298023808193931911324),(1724,8966135548799832473746),(1725,130304208887976),(1726,69521315270132641979064454),(1727,1094498968963571890),(1728,1094498968963571893),(1729,73450582456316567458594962),(1730,8929066404873044705419),(1731,968391031765778567),(1732,73147133372170714242826386),(1733,1040449725651321031),(1734,599232499111764944048062873734),(1735,8855274904080005603375),(1736,111829918476942290041921591),(1737,4722789847626051567654),(1738,1396179110363324454),(1739,128107534688406),(1740,175934746394684),(1741,599232499111764944048062873743),(1742,13872528072909484089448),(1743,13651396827605965365330),(1744,1040450275608436886),(1745,9335038906177552973978),(1746,47832447205390),(1747,599229175598864247485581377675),(1748,1089992620221554834),(1749,8486511180284925698087),(1750,86446239810705907484319766),(1751,1013428677307007133),(1752,1139531665762648237),(1753,130304812941480),(1754,9187491979584358441120),(1755,121510666264714),(1756,1049465171377447046),(1757,1035947225669755014),(1758,9335174031210079281335),(1759,113259361722383),(1760,576512433041121294),(1761,111225898279992691517685777),(1762,70374046162966),(1763,38689795615202894204289038),(1764,968374537145409671),(1765,927843788289327131),(1766,1080966175620202523),(1767,123705595469969),(1768,1135039056150757441),(1769,623989789920938291659305222299),(1770,175929444278319),(1771,927847080649941007),(1772,164378196393990),(1773,990912328639283375),(1774,869298644482162856),(1775,842272098110234792),(1776,6936818041062713081990),(1777,133055739748507),(1778,9335169527061367193780),(1779,824256598612434990),(1780,1135043461848514738),(1781,8080646800015084404883),(1782,38690090862204860700000344),(1783,8486466149785069477952),(1784,12550840490),(1785,76473487157030168680571050),(1786,995415378779332754),(1787,1139544858761191562),(1788,1139527816330961034),(1789,1089998668676251814),(1790,136901278662809),(1791,96218677321870),(1792,9298172442926029996188),(1793,102815948431406),(1794,41377150568811382249562590997001109660),(1795,869293695404581009),(1796,9150566928848098377817),(1797,9150634525731381903510),(1798,5030631862445306618696730487275598),(1799,9187573047676051800214),(1800,131957301805227),(1801,8301958174457740894356),(1802,73450730012249808406995078),(1803,6715407572583371096198),(1804,851283145991192733),(1805,75264635255001721230229656),(1806,1441220608355999797),(1807,968389932053233811),(1808,136902151078056),(1809,8929070911221920907410),(1810,106115154411688),(1811,12953510060),(1812,133049296560245),(1813,9298248963432396005392),(1814,83571004678233),(1815,4722803382067185033238),(1816,76170628652458287555674268),(1817,9298276039463033053394),(1818,98967926169768),(1819,12081045675),(1820,1139547611231781052),(1821,7600878270131204579382),(1822,102816485351599),(1823,1139544862250991788),(1824,1139542659738017964),(1825,1139513522210095274),(1826,1135028616763613340),(1827,708176663768097843101618339934),(1828,7969961829223346929810),(1829,6494042137350181625991),(1830,123709286916241),(1831,963872585039691799),(1832,1139540462124204220),(1833,111225640025577860217970735),(1834,1139531114798727325),(1835,9187564045973885362352),(1836,914332989407846546),(1837,74962293209714411527602344),(1838,1139547610761617589),(1839,842272647798948011),(1840,436900847076180033),(1841,1085497268139327657),(1842,1085491220020134100),(1843,1139544861982597307),(1844,995365892903387224),(1845,4908912642396202648349303235002568),(1846,16108036313),(1847,168778524885032),(1848,37481017459626041728663592),(1849,1121524415823773900),(1850,4722803382066648162318),(1851,9150404799260976144438),(1853,74961296891865901594312798),(1854,175928370536508),(1855,4722776353871411855374),(1856,1080981022584717456),(1857,1117015867252736089),(1858,70374045990929),(1859,7932924208295196156042),(1860,8597218685024632193230),(1861,123159664853081),(1862,47524931481173188058230833302954049630),(1863,123709823844433),(1864,76473561182720885484126380),(1865,123153423212631),(1866,1085491218744606873),(1867,1085491219280551951),(1868,79171347423311),(1869,4464634545523806421080),(1870,8855364996965891448886),(1871,837769596718465051),(1872,1013430323420307610),(1873,8302025744398761451680),(1874,1013428127618662560),(1875,68009899714159784504950952),(1876,1950129011758063633),(1877,1288079525166833681),(1878,1013431426891849943),(1879,70374582861849),(1880,1441218405574500369),(1881,9298276039463032750258),(1882,73146875099735434166681735),(1883,102265051635847),(1884,120406858768467),(1885,9298167937122211668057),(1886,108202698242195238399959087),(1887,614085965788383988112677388376),(1888,623991297757384495478180921432),(1889,9298194954321929101383),(1890,1974318),(1891,69521204589668203077222534),(1892,16711606444),(1894,1139516820879179936),(1895,74961702814824861019668632),(1896,113256610586695),(1897,8265010640363866275887),(1898,8265069165717538734161),(1900,136354877808745),(1903,9298249001915302977622),(1904,1085497266528452713),(1905,4612208486017445404701),(1906,842259452384067718),(1907,56826413428426639160983694),(1909,9298276039463032807607),(1910,1139543211641364653),(1911,1139540463198101692),(1912,1013431426757615773),(1916,842273747646120104),(1919,5111783788315420822729688700616904),(1920,606664069463339737252917084306),(1921,13872528070710125273191),(1922,1099011914909573335),(1923,1094495120471548039),(1924,1841985993033531402),(1925,990912328102273181),(1926,7121285486199197499560),(1927,6899906535768945041562),(1928,279803768429039432424491483185),(1929,76473708765672976156090523),(1930,111229772163807112736407569),(1931,103367622207080622914215958),(1932,8154424767462272884882),(1933,76473708779200820958167212),(1934,139100906021032),(1935,76473708765688919074701489),(1936,73146727512274246242238635),(1937,4929066279031579845472555744329754),(1938,1396179110363324438),(1940,1139513522210095258),(1942,1094495120404078731),(1943,846779546028318867),(1944,8486430115490425069607),(1945,119857236893723),(1946,10552519480648845975566),(1947,10469466139),(1948,65892212976519641683083278),(1949,8486186851289478258711),(1950,554663030772318813646223720462),(1951,3357573160184586780689),(1952,11437499296285878313007),(1953,31133308090686929583128590),(1954,235851351547918),(1955,9664061455),(1956,9150620988537844391975),(1957,1094495120403939478),(1958,1094502817254269129),(1960,233104854622302),(1962,170430141227046),(1963,10551960980966120595481),(1964,1139544311555645621),(1965,11806492730053185994799),(1966,968358042658816138),(1967,1008919572671488015),(1968,626472622208311955327913722010),(1969,126449676312647),(1970,990912328639324364),(1971,126447528566823),(1972,11142869348493644128270),(1973,1080969475564880044),(1974,136355549028417),(1975,1013431426757140633),(1976,16711516313),(1977,1099011913835569335),(1978,972895731106341011),(1979,124806113878154),(1980,869298093786661009),(1981,626471110423848138535320535196),(1982,601707171519056836361146785948),(1984,1824026575072108616),(1985,1824024376048820300),(1986,1679904787778666545),(1988,1837537373954220104),(1989,557131354252738649630935072817),(1990,2176950012070290743302),(1991,6510092348),(1992,1013428677307007121),(1993,1013428674152865937),(1994,9150548933144977547322),(1996,8966135553199758000274),(1997,792729753094307879),(1998,28411970635968100255842318),(1999,1013428677642551441),(2000,213858702778378),(2001,4612122917624391098390),(2002,12013895848),(2003,7121240444704224657556),(2004,1013430876934668495),(2006,1819479541178261514),(2007,1121528813467697312),(2008,74961665921305922442829940),(2009,8301994203254759858316),(2010,123709823328401),(2011,1139547611231649980),(2012,9335174027911947329752),(2014,1693419988130340967),(2016,596758433233548811791408177292),(2017,1396146124410445865),(2018,767614100285683728870908674075),(2019,1121520017106231513),(2020,2176963526717933445159),(2022,9187564039926302974112),(2023,1121520016233693344),(2024,1121520016233332893),(2025,459421591307386920),(2026,222654258888719),(2027,950361788171845811),(2028,1139544311153205436),(2029,576512431094939662),(2030,2029376059480614297610),(2031,1080981566971125846),(2032,1139534415280013472),(2033,1292559484488859662),(2034,1288079526509109295),(2035,309514329703889416103032922159),(2036,13872496542763753201729),(2037,120406858768459),(2038,1121520017038999712),(2040,157242377297946),(2041,235857458683918),(2042,238052857880624),(2043,120409073868934),(2044,76169411027718040785748122),(2045,47690983415062888520269550843301691418),(2046,576529478088925213),(2047,12214525975),(2048,936862535503691847),(2049,85220741857302),(2050,1441222253865148433),(2051,47832447205402),(2052,9039481125595769438268),(2053,7600761188634916823101),(2054,842267148361449518),(2055,13824811023),(2056,27203745788116975902408719),(2057,58337607614445821954859142),(2058,2140020494574620327942),(2059,702640709861343247),(2060,4722911471757179977815),(2061,1121531013698519208),(2062,106114953125934),(2064,1080987064529297504),(2066,1288081175776452630),(2067,86447125308448151752818735),(2068,508958439301939247),(2069,139104933027954),(2070,76473745663672971553325268),(2072,38689205319407381858934843),(2073,9335174031209408135340),(2074,1080943082922696719),(2075,9335137985368885264541),(2076,8264961052936457568282),(2077,1121501870599700534),(2078,27505460707176517778759686),(2080,599219805427547978290001461420),(2083,38688541105998743982129169),(2084,103912439529537),(2086,238050575859726),(2087,576512433712390161),(2088,9298239962829606625341),(2089,981870491076804751),(2091,25390246441301327309316143),(2092,563003285842812945),(2093,614076293237989312625778483264),(2094,648588721394294831),(2095,1837521980522823709),(2096,8043627195683057139850),(2097,15089729419808250069021),(2098,14315218390085811142728),(2099,190771374563342),(2100,138542827675707),(2101,576512435457318934),(2102,15033442369),(2104,623984044792780634108541517916),(2105,6604510890821396422682),(2106,576529478088925243),(2107,10552519497144876122159),(2108,19647221518752543628550150),(2109,981902378725490711),(2110,235851351302158),(2111,238050106335270),(2112,9334894775044209442970),(2113,10469728283),(2114,4722803383716654194714),(2115,792320313868266361610696032303),(2116,119857237680263),(2117,842272097841774731),(2118,37782510950181813489213480),(2119,9298275991627162460221),(2120,97315369762881),(2121,8707655931444491026493),(2122,83021718601754),(2123,19647073944799953952104458),(2124,62870046285209169762017416),(2125,38689869402176441069002778),(2126,131945757810735),(2127,8154420235271450837128),(2128,1094478076094881946),(2129,131947905556559),(2130,131955220553809),(2131,8486204883282321530908),(2133,138553095626845),(2134,1099011914909302966),(2135,93698687838172068329078806),(2136,11438017216840095686703),(2139,16912490593),(2141,1288142749233012783),(2142,106111194562672),(2143,106111530041441),(2145,708167596529302828199562657839),(2146,13873068568094002118772),(2147,931005871798895159291025457210),(2148,16644055137),(2150,1139544862251032757),(2151,869265654904914017),(2152,9150666050922934599774),(2153,131951059410991),(2154,74055672591451736891768982),(2155,10552672637127211581454),(2156,138554572284001),(2158,927843781712404495),(2161,1288072928096919569),(2164,837755302261776400),(2166,15975862254815484297263),(2168,8043618164841483321391),(2169,8043618181335231758430),(2170,16107184225),(2171,9335147007960497430700),(2172,869297544030847121),(2176,72543149811958450080833558),(2177,62266542601580739373162518),(2178,8855473044873370263623),(2179,7140022271288023457899419850752092),(2180,1117012566838542363),(2181,9150422813660022513722),(2182,7140022261010161706786314215211100),(2183,837748699420811279),(2184,9298275989428407902297),(2185,86445796998759657125896270),(2191,9298122867041077305433),(2193,927827291252834331),(2195,8486186877131357364311),(2198,465519862336850895076083253388),(2200,8965959893569615552647),(2202,601703543523950734228715659398),(2207,4722875442960160981071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4a0f4c38b03d1 0x11fa0f4c1e91bba 0x3dc59285d7135e 0x242c4bb910109f6) (w 0xbc417581e90eeb 0x49c321888d0042 0x49c6228179015a 0x1dd20f4c2f105d6)) (q (w 0x2c6a095c6430256 0x20162378e4d15da 0x174c2b08bbf123d 0x116440282e71746) (w 0xe4c19c8a8d046a 0xbc417982eb1ab6 0x242409589230bc6 0x5e41798127015a))) (q (q (w 0x4ae0f4888d0042 0x248c6df84631175 0x1ce43d38b3883d3 0x118c79981a088c7) (w 0x126c27783a11176 0x2fc0448e4d15da 0x11bc40280f70236 0x2a3411a8459088a)) (q (w 0xbcc1758d5b0726 0x2234010890905e2 0x2234321873103d2 0x2b40bc812b051a) (w 0x49e0568645024e 0x6b4095ced31119 0x12c4600800883d3 0x58c0af89091f66)))) (q (q (q (w 0x8c4113832f225a 0xbc417582f3051e 0x7a444680210726 0xbac1788e0706be) (w 0x49c0568179051a 0x182c38584ba83d3 0x1acc1038205063a 0x3ec07c8247033a)) (q (w 0x1d844c388070ffa 0x1d0c4b68b8d14ee 0x6b448442078d12 0xa364468021024e) (w 0x22ec48f820710b5 0x99442042079b7e 0x8448482071f16 0x190c3ba8923111a))) (q (q (w 0x22340bc80210bca 0x2b40f4828d05e6 0x7a46ae8e2683d3 0x36841cf41e9824e) (w 0xb940798e1315da 0x26b433e8de9094e 0x29242a588fc840f 0x64c0d085610e6a)) (q (w 0x44b407984830286 0x3dc17281190d02 0x19ec4ca41939f66 0x81c2fc819309f2) (w 0xa3c1188fb3135a 0x36fc17982eb0716 0x64e17886430e62 0xe4a103cc4b073d))))) (q (q (q (q (w 0xbc44848d590326 0x223405681790042 0x49c14681e906da 0x2b649080ad0c8a) (w 0x2442093c4fb1851 0x19c20c9c8950042 0x13ec2798483185a 0x198a0f4c68916b2)) (q (w 0x2cb424c8d7b163e 0x7a481381c515ba 0x67407b81431c16 0xe3431f8dbf14ee) (w 0x28b417582f10722 0x22345c687fd132e 0x248c05681790256 0x3dc0a181e8851b))) (q (q (w 0x28b43fe8a77033a 0x24344cb8b8d011e 0x64c44680211072 0x5e414681ad06be) (w 0x7a607b8dc48327 0x16ac0c981b50255 0x18fc5bd4193815a 0xa3407b8b46851b)) (q (w 0x265c5168b5909f6 0x6b4146c91f111a 0x17f4422428f8256 0x6d414788c310fe) (w 0x265c516812b035a 0x64c0568179111a 0xc7649d8e24851f 0x64c0bc828d0159)))) (q (q (q (w 0x28431f88e6851b 0x230c43f8149033a 0x2b44cb8a2d051a 0x389a0c9c193111a) (w 0xa3c0c980ad1276 0x64e056863d1242 0x2eda146c1b521e1 0x128c7be828f9676)) (q (w 0x1784095828d065f 0x64c304888d02f2 0x50c7a588f886db 0x28b407b819d1d56) (w 0x20e4047899714ee 0xdb40d681a9116e 0x64c304888d0042 0x8dc546436d82f2))) (q (q (w 0x30d414484791cb6 0x2234095817b21e2 0x17841b682f1065e 0x5e40c980ad0c12) (w 0x2b41b682f1063a 0x2b432080ad0c7a 0xb94789818c815b 0x6fc31a8d7b178e)) (q (w 0x2ee47b08cfb1bca 0x2b473d817986c2 0xe4c1758f1e82f7 0x17840418214831b) (w 0xac44c8833300da 0x2b41b0817b0107 0xbc43528f0c82f7 0xd840bd808306c2)))))) (q (q (q (q (q (w 0x93453c4083815a 0x240a0bdc3611e3e 0x25843d188f50b5e 0x1b842e286870fa6) (w 0x24240bf8e0d157e 0x240548a370372 0x19c0448f2f1d06 0x5ac2bf83ac8327)) (q (w 0x19c3238193035a 0x3d846bd8f2f1dce 0xbcc1788de5038a 0x2b41b0839105d6) (w 0x3c4c56941938106 0x35ec5e38ee705ca 0xbac1788de51ec2 0x5ee1b0864702f6))) (q (q (w 0xd840bd81930319 0x30620bdc0ad0106 0x26442f08c39041a 0x20c320817b0562) (w 0x1442041c0ad06c2 0x2b41c882eb0716 0x173a0bdc88d0042 0x13242c684ef0876)) (q (w 0x27d20c6cab10d4e 0x2cf437085c919b6 0xbac4848649031a 0x223402e8021015a) (w 0x2b40bd8ecd071a 0x6362bf8f7c82f7 0x1b841728ad913e9 0x1a1c86841938cfe)))) (q (q (q (w 0x636251818c863b 0x1924484831d0325 0x223402e80210bc2 0x43ca0c9c0ad02f6) (w 0x178448481b5031a 0xdd4446805d0042 0x2b40bd80830326 0x148c4fa85d48327)) (q (w 0x242461b89f11106 0x17401085e10c92 0x2b40c9817b111a 0x391c5cd8d488043) (w 0x268441d417b98ea 0x265c4ea825f1736 0x115c4f641939d06 0x2a74346897904bf))) (q (q (w 0x242c41f86050c0e 0x2a3c0c98915124a 0x3a0c40f894f1f62 0x243c4d088428327) (w 0x5ec0d48193124e 0x28b474181c50432 0x3a320bdc99713aa 0xbcc178817b035a)) (q (w 0x20c4cb8a2d05d6 0x23c4282890a82f7 0x18941e94193924e 0xc763f98f1685e7) (w 0x3a6c1d3868718e5 0xdb66078d492226 0x24241d3844f0b51 0x3fc31143ad91be))))) (q (q (q (q (w 0x24744778913075a 0xf4e45988c0875b 0xeb44908e9311dd 0x28b43de836c875b) (w 0x1cfc742436d932e 0xdb61b688d7106a 0x23c46e68bfd10b9 0x6cc0d685e106da)) (q (w 0x5ec32383ad036a 0x24820bdc0830042 0xeb40d9817b0d9a 0x30620bdc0210c8e) (w 0x5ec17580211446 0x288c713417b815a 0xeb632388b086db 0x2372231cb9b120d))) (q (q (w 0x3afc231913f1736 0x118e48e80210c8e 0x11be1d081c714dd 0x242423185170c45) (w 0x191c46e44639242 0x29d441d8e850977 0x6d40d68b9b0a23 0x2484041802108c6)) (q (w 0x171604188ba8b57 0x12c453780e9133d 0x13cc27b8d550742 0x2ada2fec73b01ee) (w 0x1114740864f0c4a 0x191c2fe857f0b9e 0x1ba451687e514f6 0x180c2e28997103e)))) (q (q (q (w 0x13ec23181b5035a 0x2b4010817b0b56 0x8404185111242 0x144623181b5035a) (w 0x1dfc12989b71c7d 0x71c1748391071a 0x13cc27b83a114de 0x1cec79a80f70112)) (q (w 0x265c40f8a2d0fca 0x248405684fb1176 0x16ac288818d1226 0x5ec2f08083035a) (w 0xdb423180ad0042 0x8648e80ad0042 0x6b46a6818d0519 0x84056805d0bc2))) (q (q (w 0x298c0958083111a 0x843208021015a 0x3c7c17882588043 0x20e17583610726) (w 0x222407f80910639 0x224443288491056 0x221c55d8893110a 0x3dec321817900ba)) (q (w 0x6cc0d680ad0042 0x20f20bdc12b036a 0xa3646f88770e46 0x6b401086431176) (w 0x5ee0bd812b036a 0x155c2fc806f17e5 0x128c2bf818d0ab6 0x7643a587ea831b))))))) (q (q (q (q (q (q (w 0x92400d862d0c16 0x8141f68dc30ca6 0x2f4c53d8a0114ae 0x1ce413284531e7e) (w 0x248446f883d02ae 0x63447e9077123a 0xdd425a83928037 0xdcc7bc418d8b2a)) (q (w 0x6340e2828d03b3 0x4ac17886431176 0x840bd808305d6 0xbc403a418d815a) (w 0x1b0c16a801a80eb 0x1746df88bb0bca 0x190c0bd8083111a 0x2b40c6812b0042))) (q (q (w 0xe4c33086e28037 0x1762ca83750baa 0xbac02e80750035 0x1914056812b02f6) (w 0x6e010863d0042 0x201c42f86031b39 0x145c49f9111128a 0xf5a010c92b12da)) (q (w 0xacc08c8681099e 0x28d203ac4a719ce 0x16ec01040838232 0x17846448eb28043) (w 0x2c2459140ad8562 0x8440a91350257 0x171c22e883082f7 0x1c744978c6118de)))) (q (q (q (w 0x1a4c464418d911a 0x81676087d1116a 0x1572146c3fb0c91 0x6c102828d1cd2) (w 0xa3644685bb1d06 0x24a445e83411f1d 0x5ec00d828d11a2 0x11146b18442851b)) (q (w 0x5840dd85c7104a 0x16ec741818d040a 0x1bc0308067111a 0x15b43488810831b) (w 0x2a3c12b85c70812 0x22f46378e6112e6 0x22344688929122a 0xc740c6828c863b))) (q (q (w 0x6c2dd8e8302f6 0xacc2548d72831b 0xc74102818d0012 0x840bd801b111a) (w 0x39f20c6c5bb1d06 0x22c4473828d8682 0x44fc11e864702de 0x5ec4b6878106db)) (q (w 0x16ec741801b031a 0x24a414688bc831b 0x1e040c6828d91a2 0x5ee00d817b12da) (w 0x2c2a0c6c4452001 0x2b21ebc2af0232 0x205458580f72006 0x155a231c0210562))))) (q (q (q (q (w 0x1d425ac55b130a 0x2d6c10285610946 0x842dd801b063a 0x86231888d02f6) (w 0x25b43c0836d0519 0x86231801b0042 0x1e5c6378e1d19c1 0x25b453d87810c4e)) (q (w 0x25144a0884f1ea2 0x1434289910b2222 0x6c23180210a2e 0x2c2465440218b76) (w 0x35044a1417b821e 0x2d6c7c48f8117aa 0x201c71490c4840b 0x3e62146c92312da))) (q (q (w 0x2b418ec1670bc2 0x4ac0bd81170012 0x8414682b1102a 0xba40748c928043) (w 0x1b2472988b882f7 0x2d6c3f88ec10d26 0x6c467896d2052 0xeb2146c021111a)) (q (w 0x27b203dc8b900f6 0x116c13582671c3a 0x31bc3c085710ada 0x1ec4b68b5b0b8e) (w 0x8414688cf1d82 0x58466c40218036 0x86010891c80f7 0x189c3cb8ce10711)))) (q (q (q (w 0x1fc44898e1d0c06 0x144c286896d0f02 0x6c01088cf1246 0x1b642ae4021923a) (w 0x178403887d91f32 0x4202146c333066e 0x233a1b6c33506d2 0x3ca46ef43ad8036)) (q (w 0x37fc0e24463866e 0xcdc1b2836900ce 0x144615882111322 0x3142146c2b10519) (w 0x83c84045ab855e 0x1c146436d86da 0x17161fd88dc851b 0x2a822fec3af1b45))) (q (q (w 0xcdc19982030672 0x182e52183328c13 0x188e46285610e91 0x18b645c906b11f5) (w 0x1986458906b11b1 0x1a46131896d1721 0x188e5ad913f0c45 0x14342a585bd0441)) (q (w 0x13cc47746c98a26 0x1c8e27d85050e3b 0x6c46786911119 0x1cc608b885a8d23) (w 0xda348c6911239 0x235c474886f0ad2 0x1d2e60688ce8e7f 0x6c10883350672)))))) (q (q (q (q (q (w 0x158c38f87448eeb 0x2d6c4d080a308b6 0x25b43e9913f0b8e 0x1c8c24186c88147) (w 0x3dc00890850146 0x22bc83589a502ae 0x1f24516896d0fe2 0x11bc649471f932e)) (q (w 0x213c08b8f4b09ee 0x13ec282851711de 0x1f9438f88c90c46 0x1c36188cd103e) (w 0x443164623809a 0x22e447d89a50146 0x28b42e384551736 0x45c3ef40a3932e))) (q (q (w 0x251c704471f81ee 0x1f7e07b81172216 0xe241628f850981 0x324c33286b3070a) (w 0x1fae3018a6f038e 0x33c670833b0641 0x1d143cb86ff1722 0x26940ab8011210a)) (q (w 0x1fac45c88fb0c5a 0x23bc3ef84f70742 0x13ec282850d0a26 0x1e0402680070146) (w 0x265c516896d100e 0x207c3f287430e2e 0x2e6c2e2855c8147 0x171689f8b5b0ac2)))) (q (q (q (w 0x1cc427b83a10fd5 0x201c3c080070d86 0x13ec40f87e512da 0x18b628288ef0a2e) (w 0x237401b8feb1261 0x13dc24c83a10bfa 0x18b449f81170e46 0x171427d850511de)) (q (w 0x265c3e987a90146 0x188c36185bb12da 0x843ba823d0036 0x1f943f540a38d22) (w 0x25b440f8781100e 0x188e323873e8b8b 0x13cc24186c911f9 0x13ec28290950c46))) (q (q (w 0x1f4c3f887c91736 0x12ea311c96d132e 0x23ec2b482a1089e 0x57c0b3862310ea) (w 0x1712311c1430d86 0x23bc84a84f70742 0x244c5cd84fb0a0a 0x1b0c00d8623119e)) (q (w 0x50c00386910042 0x126c34040a38146 0x231c08c8ca88b8b 0x44fc0b746238a0a) (w 0xabc23181db0c46 0x182a231c23d0012 0x25b43c08463154a 0x11bc0bd44638036))))) (q (q (q (q (w 0x464673872309ee 0x13ec28288ef0012 0x11be40f87e51736 0x62225dd13f0975) (w 0x333c41d46238346 0x71443a826d0672 0xbb45438389070a 0x76c47d87810f92)) (q (w 0x374252896d132e 0x339c391817b0906 0x141449f88ef022e 0x2445c84bb09f6) (w 0x6c231846f119a 0x28c34880210b76 0x44393810c8043 0x42146b78c030e8a))) (q (q (w 0x265c51688e910de 0x145c286851309e6 0xb545cd84fb0a0a 0x340c80c88ec81bb) (w 0x37447d88750ad2 0x32c0a1816502b6 0x28c00480e701be 0x233206ec0210d22)) (q (w 0x374391846f19fa 0x6c00480df01ce 0x156a010c0210146 0xdac30540a38b16) (w 0x86010891c81bb 0x84419a83391f1d 0xbb602080c0821b 0x1a12010c0211241)))) (q (q (q (w 0x152a231c2b30952 0x265c3e48b5b024e 0x11be14680ac824f 0x12ee60180f7024d) (w 0x3b1a26bc4d70321 0x18b6258839b098a 0x1e3a26bc4d70d4d 0x4840848105074a)) (q (w 0x1ef448f86919a02 0x27542e085650ac6 0xf2c3c746c9932e 0x34040908109020a) (w 0x171c3de86c9122e 0x27542e085650ac6 0x13415e88ef132e 0x68c062446f88de))) (q (q (w 0x11be23788fc8d93 0x21aa248c4911119 0x12ea086c569021a 0x6c248810d2106) (w 0x135c370410d88de 0xdb41b580770382 0x413c2b090ab107a 0x6c4468b5b119e)) (q (w 0x1c543448c1a8383 0x204c32590ab1246 0x1246289850d12da 0x196441e86c910b5) (w 0x1a41538de50cae 0xdac19a833300c6 0x124682785170922 0x132c1b384c70321)))))))) (q (q (q (q (q (q (q (w 0x13cc17b8ef90962 0x217c03b81171616 0x413c24880071082 0x70427d8517119e) (w 0x11bc010801b111a 0x1904010410d821a 0x30a086c10d0383 0x448c601446f807e)) (q (w 0x18fc07b84919b8a 0xdac108888d0256 0xac40568333066e 0x43647e8021021a) (w 0x16ec53e82bd16b5 0x12ee00482af18a2 0x2d6a1ebc3d70011 0x12ec06e82bd2156))) (q (q (w 0x84320810d07ae 0x4363168ad481bb 0x42ea15ec48521ad 0x28b401088bb0c7e) (w 0x37606e888d132e 0x372242c7d11245 0x421a06ec0210c82 0x38745af8715080a)) (q (w 0x14344b687810ace 0xaf448d44bb8a26 0x37606e88fc857b 0x38745df85131fcd) (w 0x1e041a08b5918de 0x1e4c61f44d792da 0x387412d8d41040a 0x25e45ad8c6f0ada)))) (q (q (q (w 0x1ef44b687810a0a 0x1e045564205932e 0x1c6d3456d92da 0x412419a462d80e2) (w 0x157454a800900e2 0x195e5ad85610ab6 0xce41d68d05123d 0x37432b89231396)) (q (w 0x18b419a4657875a 0x3f9c4a1460b8c16 0x3b7c70e83390d9e 0x14142dd8ebb0c16) (w 0x25b440987810a26 0xa1e143846e8c17 0x11be0e2884108fa 0x71471582872221))) (q (q (w 0x413c23786710e02 0x120c2b08715088a 0xa54153855f0aba 0x83c038806300d2) (w 0x842dd83350666 0xeb432b881f0ffe 0x182c1eb8aa501ba 0x374446896d0f02)) (q (w 0x843208657075a 0x2d6c2b0856c80c7 0x6c0318287919e 0x3be417b885a875b) (w 0x1e0455283330d4a 0xeb4467851712da 0x18e01080630036 0x246c3cc8e1d1fcd))))) (q (q (q (q (w 0x135c45d43ad9172 0xf5c83a88be87af 0x18c467888d1246 0xf5e01086410036) (w 0xf5a237c2cb1aa1 0x36321ebc01b050e 0x11f627d80830e62 0x156c391858b0e3d)) (q (w 0x23ba26bc50511de 0xf5c282851708fa 0x8432080dd00c6 0xe9c1d68dee80c7) (w 0x81445843ad91de 0xeb451e8ec3118a 0x1e043de84df0796 0x25b44cb8b5b12f2))) (q (q (w 0x223447785050a82 0xeb66f788c4840b 0x128c05681c10409 0x156c2ae84830952) (w 0x37403186650036 0x17842c28bb68383 0x23bc25184f30e3e 0x265c27d8505145a)) (q (w 0x37403180ad16b6 0xa32056c1c10ac2 0xac45958c511e5a 0xfec2b683ac8383) (w 0x1ef447784df0aba 0x120c00d84a3132e 0x23bc28280090ab6 0x2b42ad84a90946)))) (q (q (q (w 0x135a102c0dd00c6 0x28b428288ef0946 0x8142b0899716b6 0x37403180ad0382) (w 0xfa2031c0210c82 0x23ba056c6190086 0x37628287230fbe 0x70646a857510d5)) (q (w 0x21ec437869110e9 0x1ef447e85630ad2 0x2d6c4bc8409132e 0x425431f810c840b) (w 0x1340af8205051b 0x18c01080090286 0x1340ad8c84809b 0xa34477404d80c6))) (q (q (w 0x141401080630286 0x39c38e4205809a 0x13ec031820501be 0x18c7fb804d0a0a) (w 0x8163208b0a809b 0x19040a190951b19 0x39406f8b0a851b 0x19040268063051a)) (q (w 0xa2c331404d8042 0x10941cf8619015a 0x11147168b84815b 0x45c5ee84ed015a) (w 0x1b5c10281c501ee 0x2c54759851106d2 0x184036899116f2 0x39c256800900de)))))) (q (q (q (q (q (w 0xac45a887d917a2 0x18c0a180210036 0x233a056c5e1009a 0x261c3e882bd0ada) (w 0x23f45ad85610e86 0x19044778505111a 0xa2e05680210036 0x6c47e82870909)) (q (w 0x1dfc3fa8970850f 0x37410288bb052a 0x159c49180210ac2 0x1d0c4c387df024e) (w 0x23f403181430516 0x1a12056c287015a 0x155a093c0e501ce 0x137c2e084830ac2))) (q (q (w 0x1cdc3998a150fa6 0x50c03780a1033a 0x244c46f83a70012 0x2b403180210c7e) (w 0x81644688ef0a0a 0x3dc08b8e2d1691 0xcbc2b0858715c6 0x2403781610aae)) (q (w 0x50c10284a316a2 0x1342f080ad024e 0x136010864100c6 0x123c24340639242) (w 0x8163c48384815b 0xa1e0c08525192d 0xa1c145c5b711dd 0xa365618180850f)))) (q (q (q (w 0xe7c6588bab1ca1 0x324a15ec1811cca 0xca4174432f800a 0xed45d382bd065e) (w 0x13dc2a98499005e 0x46c29284f31e0e 0xaf614381810516 0x1fdc5d2432f94ce)) (q (w 0x378c2588ba70992 0xbc1da81711646 0x46c29284f309ee 0x1414382bd065e) (w 0x15f42ae42878302 0x12641da839f195e 0x46c29284f309ee 0xa1e14381810516))) (q (q (w 0x149427b83bb1621 0x604143828b0236 0x1b8c34382f2850f 0x6b402e42bd8dc2) (w 0x284c0be8eb680bb 0x1aac40d8cb90dc6 0x14742918aed15be 0x36047828af116a2)) (q (w 0xc0c084a31e0e 0xbce145811b050e 0xcbe1fa8d9b0885 0xcba1ebcaed0301) (w 0xbcc00283d708c2 0xeec27b81810bc2 0xcbe323828b0236 0x2e6427b849918bd))))) (q (q (q (q (w 0x237a212c18115da 0xcbe197847d8b72 0x191c09f8179036d 0x37241948f1282f3) (w 0x15740b181790c92 0x106c20a85270baa 0xe7455b8cb91756 0xa1c0c0857f084a)) (q (w 0x1784179828b0236 0x1c044914179865e 0x2b3c40387fb123e 0x245c54f891a865f) (w 0x2484373891d065e 0xfd457282e9052a 0xbcc14383d708c2 0x120c0c081790bc2))) (q (q (w 0xeec27b84fb15e2 0x5e623e828b0236 0x11f2143c02f09ed 0x39b20bcc1790c7e) (w 0x128c2f185ff0c7a 0x78c6008c97077a 0x23f20bcc28b02f2 0x5e60bc82f38b66)) (q (w 0x146c384b115e1 0xeee0bc8008865f 0x1a12212c211066d 0x29a2230c4a305ca) (w 0x118456880090afa 0x128c23181790302 0x11841728ad488c3 0x178425181790d0a)))) (q (q (q (w 0x1712230c2f30516 0x1a645d244858d3a 0xacc2538684890f 0x123e3238d8c8567) (w 0x2b4226bc4fb1d1d 0x3ea228bcad91c3e 0x6042ab849909d2 0xa4e14985568b67)) (q (w 0xf5a28bc3f50a2d 0x2b5428b8d530afa 0xeec08c84a50106 0xbcc14581790302) (w 0x15740b3848e8107 0xbd40db43bb8b66 0x11840bc83ba87af 0x20c1fd80070516))) (q (q (w 0x118602283e88777 0x6dc178848f8c3a 0x175c1d78443014e 0x604441839f15da) (w 0xa2c08b808302f2 0x110c05383d682f3 0x220c1cf828d075e 0x20c1fd81790a4a)) (q (w 0xeec2c0857b0afa 0x20e14581170302 0x15ec0418ad9073d 0xa2c0c083bb0afa) (w 0x5e61fc85568107 0x20e179808308f9 0x70c11b8ab11679 0x20a146c57f1666))))))) (q (q (q (q (q (q (w 0x4646be40838c7e 0xfe40b3855c8777 0x20e041847c87af 0x178c0048bf117fd) (w 0x20e321808287f3 0x11f228bc4a51569 0x5e45b440838106 0x2bb420d8b3282f3)) (q (w 0x126444145b38a4a 0xd847898bc68b6f 0x17165fc8b688b73 0x2162305c3f515d9) (w 0x3f442d46199496 0x255a32bcf250c5b 0x182c0c0465981fa 0x216434486588d23))) (q (q (w 0x65a32cc6e7122e 0x259440689870c5a 0x229448f86590d12 0x2243218083123a) (w 0x1ce41328a028cb3 0x3f409f81971086 0x249c43080091e92 0x248a0cbc0831156)) (q (w 0x19c44681970cb2 0x50c22186470112 0x354c2ab855d09ce 0x190c29384fb0d22) (w 0x11f431f8181174e 0x245c14f86188cb3 0xaf604182bd1146 0x24720cbc1971125)))) (q (q (q (w 0x5f44678acb057a 0xc540b48be3035a 0x6da0bec1430302 0x22ec3b181630b72) (w 0x19c10a819702fa 0x50c22186470112 0x354c2ab855d09ce 0xa342ea860b15da)) (q (w 0x13ec5d386430cb2 0x11f431f81810a4e 0x5f614581810b9e 0x11f40be84390aad) (w 0x11f40c0817d0b6e 0x173a0bec2f30516 0x155c0c0847d0c16 0xa4a0cbc17d0946))) (q (q (w 0x155c0cb85c50c16 0xa2c0be81810946 0x6d46df417d85e6 0x604756817c832f) (w 0x9409c811c851b 0x13bc25285510886 0x20c1cf83af15b2 0xa342eb857b0afa)) (q (w 0x20e0c0817d08fa 0x5f423e89ef0301 0x110a041c28b0106 0x20c179417d8aa2) (w 0x60677f8b068107 0xb6a145c1d105b5 0x127c5b4428d8532 0x3d9c16d4293873a))))) (q (q (q (q (w 0x229c1458914857b 0x31c11880868517 0x40447742f38182 0xa2e145888e88fb) (w 0x19fa2dbcd8b13f9 0x229a2dccb3f160a 0x171644d882d13c6 0x14945eb849b1311)) (q (w 0x131c26986828c17 0x196657689f08c33 0x2a32341c3d509dd 0xa4a348c3930622) (w 0xb3c07a46c995f6 0x3f2416f40f58282 0x1bcc3758928859f 0xff620983fc8daf))) (q (q (w 0x375c4668f431131 0x9427b46e78106 0x42ec47e40298052 0x1bc41c387810e66) (w 0x1c7e1a588768e3b 0x1c8e37586ed124d 0x20da393cb1f0bad 0x20c8358a770122)) (q (w 0x152a330c0830cc2 0x23f4398c08302ae 0x1cc239fc9970f92 0x1f7e4a387758f8a) (w 0x287a3f5cbdb0e61 0x20c45289130142 0x1fee44682550fe7 0x1cc240acfa31211)))) (q (q (q (w 0x2443ac48258906 0x20c8398f229083 0x3f9414a8ffa9093 0x55c42fc0a11e72) (w 0x3b1404186f10682 0x23f4467856111be 0xd2c375884890cb 0x21ee0ab88771242)) (q (w 0x22162a590ed0f95 0x18f40da8ba10906 0x55c43d860b1c62 0x22342b08e45062a) (w 0x23f404188650c82 0x98438e48659246 0x248c467883d0682 0x175c44681ad0356))) (q (q (w 0x1c762c78b1f0c82 0x20c1c280fd1271 0x1c7638e8864910f 0x166a432c08318dd) (w 0x232a448c3990736 0x224e04188c520b6 0x92a44ac0831819 0x22ce04181d1143a)) (q (w 0x20c22889dd1799 0x120c3ba8fe4917f 0x237c3208ba1111a 0x1c7431e88910ac2) (w 0xc1449d8e208e3b 0x198c18382008eeb 0x107c20c82890352 0x1c7447e48f18842)))))) (q (q (q (q (q (w 0x21241a088ce8e3b 0x34f41e48c78921b 0x233c48e89210682 0x1e2c515814d10ee) (w 0x15843a18b8d121a 0x23f438e80830e46 0x248466b8c78922f 0x233c1a08909123a)) (q (w 0x1e2c51589d511be 0x1c8c3a18b8d132e 0x1c7448b85610106 0xd2c0a68848922f) (w 0xf5441284ee9093 0x6b42eb8e4d08fe 0x212443b858f0b26 0x1c8c2b08b8d1492))) (q (q (w 0x209604189170e3a 0xc940d080a10411 0x1e5c06b80d10eae 0xfbc1f68349092a) (w 0x2ecc39885b10a1a 0x24843d88cd702ae 0x275446f8909123a 0x265c4c387171492)) (q (w 0x199426c8743171a 0x20f20d0c0830e46 0x20940d04349917e 0x68647e871d0ac2) (w 0xb7a1f6c4a7056d 0x39cc36043ef839a 0x24322d8c58f0b26 0x328a3abc56102ae)))) (q (q (q (w 0x18441d986750c8a 0x20962d88d3d040e 0x120c34389eb0e61 0x15847228989160e) (w 0x22fe070880a9093 0x1ca486c4f30d0a 0x1bc446840b18162 0x1c743ab89178dda)) (q (w 0xecc33a8ca28eaf 0x20c4b649258c22 0x223442f88de9257 0x20c0ab85610c8a) (w 0x2494103485f8e3e 0x163c2c98d3d0b62 0x16c60d0864510be 0x80620c84210401))) (q (q (w 0x217e36085f50cf9 0x229422780fd1029 0x237c48e890910b6 0x3f467f4815860e) (w 0x205617a8814924b 0x6a448481570691 0x1c742d888148693 0xfb22d8c1a10eae)) (q (w 0xbd433e867f05fe 0x1c7e38f8848902b 0x5c46058fa717b1 0xc1c253811d01e6) (w 0x175c48689af05ea 0x1a6c38f81ad1a7a 0xc542f08b3b102a 0x1c742d881a10eae))))) (q (q (q (q (w 0x1c7e0d68fd082e3 0xe4a424c0fd10cd 0x7141b885770ff6 0x237c1a4830505ea) (w 0x167c4488b070d36 0x1c742b085b102e2 0x24720b8c1a10eae 0x1c740b881a18dda)) (q (w 0xd2642f84ee82e3 0x23f21b8c4c709a6 0x22320b8c92302e2 0x1b5c49645b19b92) (w 0x1c7637589208daf 0x1494778887b11f9 0x20223abc1710ac2 0x5c43ab89090dde))) (q (q (w 0x249445241718106 0x23fa3abc91d10b6 0x2d6a3fdc8d9089e 0x3f9447c487b8106) (w 0x5c60b88922921b 0x20c492cd2310ed 0x24e60418b8d1492 0x25063318aef0dbd)) (q (w 0x1cea05ec0bd07d1 0x24e424184f301ee 0x25160418997145a 0x1e2c4a2899d1191) (w 0x175a4abc0830e86 0x3ccc5e6497788ea 0x265c4a28a2d106e 0x6c42eb497b8106)))) (q (q (q (w 0x15844ab498588ea 0x24824abc1710b2a 0x23424c6c8cf0dee 0x268a4caca531eda) (w 0x26344ab499d876a 0x20c5ca889892af 0x24845c5885a933f 0x20c4cb89d51212)) (q (w 0x2364543886c9343 0x29744a249dd91b6 0x25164ab856111fa 0x13cc6bc80e10d09) (w 0x3dc06e894893c7 0x1cc424184f313c6 0x24245ad863d0bc2 0x2e344cb8a49145a))) (q (q (w 0x255c52e83150ac2 0x278a06ec8fd0106 0x13cc10381170bc2 0x242488387310906) (w 0x2e344cb8a4913aa 0x16642b08083062a 0x29744f5c1710b2e 0x251606e894512ae)) (q (w 0x23e447f844f0541 0x3744a288d91206 0x376041856112ae 0x21b424a80d116fd) (w 0x10a479a49458106 0x42141e784b7128a 0x1cc42a685c30b82 0x292451689d51212))))))))) (q (q (q (q (q (q (q (q (w 0x20c0ab8b8d132e 0x20c508819a928b 0x3bc088814092af 0x130640184c081df) (w 0x323a401c39919bd 0xb942dc49f18236 0x178468781390cfe 0x27d430883df1b2e)) (q (w 0x22501c6970d82 0x325c32282010162 0x2c621081bb0616 0x1f7c4f48f330b59) (w 0x4ec09c80c9157e 0x28fc2fa84f701ee 0x26dc05882fb136a 0x1084166837b045e))) (q (q (w 0x131c2ce8a9b0832 0x183c1a48483094e 0x1b0448483fd167e 0x280c0b685610d2e) (w 0x2c618a817101ba 0x8bc00e8dbf1e71 0x19041bd81bb111a 0x1064210833905f6)) (q (w 0x2a6c14a89b5058e 0x30dc33f84a70b3a 0x2c42f08ba1160e 0x280c4018697167e) (w 0x20c18a817101ba 0x19fc253880a803b 0x18446cb85e11d12 0x1b0418a801d1032)))) (q (q (q (w 0x760b880dd0d2e 0x2c637c86fd11a1 0x1cf206ec85f09e9 0xc5448190c30dea) (w 0x19944a2413b8106 0x242209dc9090276 0xadc00d816da19e 0x1b0c4fa8a9b06de)) (q (w 0x129c33f8c370c96 0xc5431e85e10cfa 0x8060418171003a 0x20c18a81571109) (w 0x27640da83fd91fa 0x19f424182011006 0x1904446863d0bc2 0xada100c01d0ac2))) (q (q (w 0x183e27986810222 0x4ee2b084d90275 0x19145d083ed1631 0x296c00d813b111a) (w 0x804866831513ea 0x4ee0418171003a 0x1cf649086f31239 0x178458c83ed0cf9)) (q (w 0x38408e43ed8c8a 0x13cc5cc86810c1e 0x3ccc0508fda8c1f 0x1cf4041893911b2) (w 0x17841d984f701ee 0x120c25382b70cfe 0xc541f6888d0c1e 0x81c2f042b7a19a))))) (q (q (q (q (w 0xe6c1cc867d07db 0x202e39e801a8c1f 0x1584100813b056e 0x4ee041801d02e2) (w 0x5b4100c0830e7d 0x165436185610c96 0x7440c860f0906 0x27aa0b6c13b02e2)) (q (w 0x5b409d859514b6 0x239209dc8fd02e2 0x198a0b6c8db0dea 0x305415bce5b03fe) (w 0x2c5436a8e510c1f 0x740b8813b0d3e 0xff624183fc8e7f 0x18f40da85e113c6))) (q (q (w 0x158439f880313b2 0xc5400e8641111a 0x39445f382b68e7f 0x2c54178869f0daa) (w 0x1cfc0b8801d0276 0x198c1fe8e8890bf 0x27640da81c504fe 0xbc442f8803163e)) (q (w 0x1904446873f0c7a 0x1b5434e801d0ac2 0xff60b8813b0d3e 0x1cfe0418bdb13b9) (w 0x265c5168b4b10ed 0x3dc52d89090106 0x296c49c485f89e6 0x23e401b88fe910b)))) (q (q (q (w 0x1cfc49587d3110a 0x27d452d885f0906 0x1cfe1fe81710ac2 0x1faa1f6c3ed13c5) (w 0x26144bd47eb8106 0x265c5168f5710aa 0x1fac46c8871113e 0xfb4241873d0106)) (q (w 0x200c4058399062a 0x742b083fd0e7e 0x20c0b8813b0d3a 0x1cfe37a890887fb) (w 0x1bd447c47eb9242 0x1fac100480b9206 0xc542b083ed0906 0xff42cc85950d3a))) (q (q (w 0x198a100c13b02e2 0xf540e283ed84fe 0x1a7631e84ef1d12 0x20c398815719e5) (w 0x1a74241880b0e63 0x22345c980f70142 0x296c0b6864105e2 0x165440c82010036)) (q (w 0x4ec36a869f07fa 0x20c0b8801d0ac2 0x8060da89768277 0xff648c86f31229) (w 0x1a7637984531085 0x274a3f5c0fd12ad 0x131c277480b9446 0x107c30885f5073e)))))) (q (q (q (q (q (w 0x20544ed8e390bc2 0x4ec34b86c1167e 0x760b88315003a 0x242409dc52313e9) (w 0x315a40ac171003a 0x233c43b891d04c6 0x22164cd88d090bf 0x7249cc63107d9)) (q (w 0x432404188151012 0x14944844809902a 0xb2435f8940902b 0xc5431e85e1147e) (w 0x10640b886971536 0x1494266859d083e 0x17024a0c01d1012 0x24924a2c0830162))) (q (q (w 0x19142f0867d0906 0x1f4c3e1885f111a 0x205427d8941128a 0x5c400e88090d2e) (w 0x4a242fc0830ac2 0x20c3e98877029a 0x249604185c08253 0x217c0c2812921ea)) (q (w 0xce427d8561102a 0x5c434b84cd1536 0x4a600e88090a4a 0x158446489e9189d) (w 0x133454d833909f6 0x4a447c81710d2e 0x20c00e88090a4a 0x6143d888fe902b)))) (q (q (q (w 0x4a446c88f9102a 0x7429284fb0ac2 0x5c440c81711012 0x7600e88090a52) (w 0x233a094c0831285 0x2234490883d1d62 0x1ec6424884682e3 0x29242a5814b0922)) (q (w 0x2026041888d171a 0x293449686f711a9 0x21264d687d8902b 0x178424186411012) (w 0x20542b0863d1742 0x202600e8e451176 0xa5446782bd1a5d 0x1dcc2a581430666))) (q (q (w 0x15845c687431492 0x5c215ec0830672 0x190404187430f16 0x205471888090362) (w 0x18f45d041718b3e 0x39140b884c71013 0x217e3c58d9882e3 0x223442482bd0e95)) (q (w 0x17845db86410906 0x13342d188bb0c7a 0x20542cf801d02e2 0x225446741718106) (w 0x423a3a5c815057b 0x233c04190511326 0x5c4322888d0e96 0x2924841854a82e3))))) (q (q (q (q (w 0x2edc2418083171a 0x158440a81710bc2 0x1d2e80588e682e3 0x147427785f91741) (w 0x39140b884c71676 0x131c5e041718b3e 0x2c8c143812a9283 0x1c4e2298712850f)) (q (w 0x22ea0b8c17111f9 0x30ac43b4943803a 0x20c5c68a4912ef 0x21f48338c2a92f7) (w 0x248c6df897b0dd6 0x25ec491499b836a 0x3d2407e875c935b 0x248c37588611156))) (q (q (w 0xa246df8083135a 0x38c429382b704aa 0x106420f84831336 0x25f44a085a3176e) (w 0x190431e8b2f111a 0x167c0b889431c8a 0x13bc2fc828e82e3 0x1b5a147c4c70a3a)) (q (w 0x20c248451d8e46 0x120c5db85f9197a 0xa3c28e892312f6 0xa3e2cf8645111a) (w 0x2edc248c4831359 0x147414785e11282 0x23f42cf8e4502e2 0x22ac0a58cb682e3)))) (q (q (q (w 0xa3e041886110fa 0x2322248c4911311 0x124448288711ffa 0x167c0b8863d0106) (w 0x1bc449144919c8a 0x1bc446446d7919e 0x1b5c2484723920a 0x2506615886c8923)) (q (w 0x261c6b787b1033d 0x20c49189770f96 0x3f4508819e9337 0x23ec44f885503a2) (w 0x22346df82f51336 0x124432081b50366 0x38c431e89890906 0x167c2928e450c16))) (q (q (w 0x1b02248c08302e2 0x1a1c41e891d1e2a 0x1e1c5158a7b0d9e 0x233c1aa83870f06) (w 0x237c48b8877125e 0x52c443460b9246 0x21b4428889b0e96 0x1a1c1a4474b918a)) (q (w 0x28ac4bb86cf0906 0x2db43c087830f86 0x3f46e3478386aa 0x21e4423899b8142) (w 0x233c041878310ce 0x1d2e49189170e96 0x1b45a2822f1321 0x1240b581c500ce))))))) (q (q (q (q (q (q (w 0xac46738c971ff2 0x6c43a582f905de 0x191444688bb0c16 0x1244722801d0ac2) (w 0x5c429283710b46 0x2e32305c8fd0b3e 0x7aa3a5c083122e 0x8bc0df825305ce)) (q (w 0x1b427b833106fe 0x42240b583c300ce 0x192429288bb1ff2 0x149458386790d36) (w 0x743058989094e 0x12442cf81711c8a 0x14941b8848685cf 0x13bc241897686e3))) (q (q (w 0x295c39a83a11492 0x20f4229814b033a 0x21dc0418dbf123a 0x223447e892311be) (w 0x182e0da85250c8a 0x23f449181a112f5 0xb9c30589890906 0x391424883711c62)) (q (w 0x5c62cf81710a4a 0xb9e41d81d11059 0x39221b8c2ad1bbd 0x319c68444919eea) (w 0x182e04190908b3f 0x9a4286851304bd 0x1f4438a834f06a6 0x2394419889517ca)))) (q (q (q (w 0x416441e425f8106 0x97e449890904be 0xdc619a83710665 0x20c4f3825f20e1) (w 0x1e0e4d48a9684bf 0x248425d850d0929 0x111c516819d02a2 0x2d6c38a8997079e)) (q (w 0x20c050866509b2 0x78c08d8b22892b 0x33140368ee48977 0x417446748939322) (w 0x6ac0418815111a 0x5c469e8ef113b2 0x125446749778c82 0x205446f89091246))) (q (q (w 0x15843208977111a 0x357c780833292ef 0x1b040c381a7198a 0x2c7c30a89d91ba6) (w 0x25ee2c985251a7a 0x1fcc4d6c05b212d 0x2d7c2a58dc5114a 0x248c5d08d370906)) (q (w 0x2d6c524878109f6 0x233c0418b8d12da 0x22344f388df1212 0x250c4bd88910ac2) (w 0x178459d817112ee 0x224a4eec6410c7a 0xbe4143811b1c32 0x359c4ee82b118e2))))) (q (q (q (q (w 0x5c44bb86411286 0x39ba143c63d0bc2 0x1b3c15286070446 0x1a1c15f86b3102e) (w 0xa54067867f1d66 0x201c38882db05be 0x25b440f81d11456 0x2224424889f171a)) (q (w 0x19942b089030c82 0x23ec45a89051676 0x2152c0830e46 0x37140ce8103020e) (w 0x265c51680a10f3a 0xafe041817303a2 0x1aec19882270cc5 0x1f6417c81c506ce))) (q (q (w 0x222415f889f0562 0x166c20c841f0c82 0x1c8c1528d6712f6 0xa1c46c88b511f6) (w 0x7431e85e11676 0x149c2eb428782e2 0x19746f482c7061e 0xa960d68393050a)) (q (w 0x2924500898f0a95 0x22346df8b8d0dd2 0x107c15b82550512 0x224452c859b0832) (w 0x2cec5db8483054a 0xd7c31e85e112fa 0xa1c32085611286 0x1c9a152c08302e2)))) (q (q (q (w 0x214215fc525035a 0x181e041889b1b82 0x20c4848e990e29 0xcd2303cdbf0c0e) (w 0x5fc0e880fd0e5e 0x1dd448388a110ae 0x42dc041830706be 0x15844468dbf0c0e)) (q (w 0x25ec2cd88f1060e 0x18f42f08b3b1176 0x5c4152801d0c82 0xa1c15282f5050e) (w 0x3bc4103428791fa 0x31e2152c58f0b26 0x28ac3c0854b129a 0x24745c6896d1492))) (q (q (w 0xf244918921119e 0x20542b0867b1a7a 0xa9615280830906 0x267c123897f0711) (w 0x24bc6df82950406 0x5fc0d58333066a 0xf7c6514607830e 0x223440a86070bae)) (q (w 0x13dc07b82a50c8a 0x181e7788d3d0766 0x12ec3ec8b151125 0x167a152c2a50c0e) (w 0x24222cfcc671dca 0x428c38a425f84be 0x24a2303c8df1212 0x242446789d7092a)))))) (q (q (q (q (q (w 0x1256446881511be 0xa9404188150c0d 0x5c400e85611176 0x149441242a5850e) (w 0x2472303c58f0b26 0x57c4d4465d806e 0x622391c331066a 0x17e4277472793be)) (q (w 0x23846268dd48e5f 0x1dd604188db118a 0x1e764678dd51239 0x24242e087dd0f16) (w 0x223404184fb13ce 0x191439786070ac2 0x1cbe1438171054a 0x1dd43abc7571211))) (q (q (w 0x20564f083328eeb 0x3043e58dbf2099 0x15840a1817f0a96 0x7c19987cb8106) (w 0x20964468c590052 0x1f4c04185c11211 0x279c0a1854b0f86 0x209427d83330106)) (q (w 0x166c20c8421102a 0x1cbc24184c70cf6 0xa9430386451176 0x1cbe2b0801d02e2) (w 0x24bc6df8609119d 0x7f454b83371506 0x279c59f86771ed6 0x182600e88bb111a)))) (q (q (q (w 0x1e2c4678f5b1239 0x20c19c85c10fba 0x279c30484fb1212 0x71444681870306) (w 0x22ec397836706c6 0x7414381710c0e 0x182632282a50ac2 0x16e2397c4bb1125)) (q (w 0xc2472487c38cf2 0x26a410781c5102b 0x27846af8333066a 0xcca412c8bb1ace) (w 0x45400f87cb0f86 0x2e6462c80290906 0x108420c888d104a 0x1f0e45d872f1176))) (q (q (w 0x20c2e18a33119d 0x411c0fc883c8f97 0xcda412c20300d2 0x233a40ac007102a) (w 0x1e0c0e28815104a 0xce44468d6713ce 0xd9c6b38cad06ce 0x310c30985fe902b)) (q (w 0x205400183bd038a 0x1f0c0c18367030e 0x359c210841911be 0x1e0a3e1c6071176) (w 0x266c42b481593c2 0x20c46588a11216 0x217407e9024904b 0x2232478c083114e))))) (q (q (q (q (w 0x224c27d87758eea 0x1dd24a6c9e70a5a 0x279c2b0894d0976 0x1dd629684fb0c0e) (w 0x261c4788f5b119d 0x20942e087dd0f16 0x14b427d89e7111a 0x31c2412c08311be)) (q (w 0x1dd419c88250562 0x2cec2cd88bb0f86 0xa9430386450c12 0xa1c0b8801d0ac2) (w 0x2a4484542a591fa 0x7dc4f08783066a 0x3a9a304c35f0726 0x3bc44d185d70622))) (q (q (w 0xef40fb85930b1e 0x22ec1af83930c12 0x14740d6801b0c8a 0x6944d047758106) (w 0x22ec28e85610c12 0x7414387750c8a 0x3162304c171054a 0x2d720f4c51d03d2)) (q (w 0x14fc08a84f90906 0x14740a181e9099a 0x158446f83bd1122 0x69418741e98106) (w 0x6fc1138393077b 0xcd41998215055a 0x2234001835f03d2 0x191400e88bb0976)))) (q (q (q (w 0xa1c15281710eea 0x7a647e8609003a 0xdc40bf85771815 0x237a27cc35f060a) (w 0x223418385610eae 0x22ec1af84f90e5e 0x7415281e90c0e 0x2df20f4c28702e2)) (q (w 0x1b1c69d8353069e 0x180c1e4854b18f2 0x28ac3c087f1100e 0x244c48e8d3d1492) (w 0x2e344b689231242 0x15842cf800b119e 0x2edc24188bb0a3a 0xa1c0f485e11676))) (q (q (w 0xa96041801d02e2 0x1b3c4908d1f1239 0x28ac1e481ed0da2 0x2e344918d3d038a) (w 0x158419c836306ce 0x1fca1b1c0830a3a 0x223446f88cf213a 0xd8c28e82a51092)) (q (w 0x7a42f08b3b1176 0xa960b8801d050e 0xe4c3248e3d0ecd 0x22ec1b182a5035a) (w 0x740b8828703d2 0x68c0548038854b 0xaf201cc9a104be 0x158401c859f0672)))))))) (q (q (q (q (q (w 0x5c414388bb0a3a 0x166c2108419003a 0x7a42f08b3b054a 0xa941438561092a) (w 0xdc418189a08073 0x2e34524854b0286 0x97e041835f0a3a 0xaf67988fc51135)) (q (w 0x28448988b31149 0xccc1018295057a 0x28042a58143066a 0x207c3748a490e22) (w 0x97c424888d171a 0x22ec152803906be 0x14740b8801d0ac2 0x2cec5db8483050e))) (q (q (w 0x23f404181e90bc2 0x152c524874a8073 0x16e433c83330286 0xed45cc89a30906) (w 0x97e04185e10b3e 0x3f441ef90090d81 0x158412f8339030e 0x20c2928d3d0b26)) (q (w 0x7445d86491246 0x5c414381e90072 0x245c6e888d4830f 0x60c4e48b2a84bf) (w 0x27c415988930c92 0x97c0c341838bc2 0x22ec2928d3d0306 0xa1c0f4801d0072)))) (q (q (q (w 0x1d9c324418382e2 0x60c1af81ad0726 0x5c414388bb1ace 0x7a42f08039003a) (w 0x247422787da803b 0x7446f89231212 0x5fc1c9401d850e 0x7600e88fc8073)) (q (w 0x2e820b8c6030b89 0x3dca0c1c4c7099a 0x229a0c3c4c709a6 0x24420f4c91503a2) (w 0x386a12fd0d92042 0xa1e26384d3198e 0x1302152c091105d 0xd344a781cd0e1e))) (q (q (w 0x221c39b895706a2 0x20c37b8cb701fa 0xa8604182a0839b 0xaf63c28eb11079) (w 0xd461308a051d61 0x216c1b1c14b0fd5 0xdc648981d110ee 0x198c12a87190491)) (q (w 0x180414a867f0daa 0x7443888b2105b6 0x26146df8913057a 0x1784320888d06e2) (w 0x284481242bd8106 0xd4441b43718106 0xdc407e8855130a 0xaf447d80a103a2))))) (q (q (q (q (w 0x233c4908641111a 0x27d42c68b1f11be 0x744a1863d0276 0x247215ec8a5131a) (w 0x2841a8c0831b8e 0x19144468995119e 0x4ec1d984f701ee 0x7415e88df13ea)) (q (w 0x20f41368712876b 0x180c0e6885b130a 0x21dc489891d0296 0x265449088cf0cca) (w 0x12562488684839b 0xaf436181cd11f9 0xed44fa813b11be 0x1c1a0e6c8a5003a))) (q (q (w 0xe14133826b069a 0x25c3c58fa10712 0xdc2d68e750fba 0x21dc48e814b089e) (w 0xaf652e88cf1212 0x23e44eb86451111 0x237c15e88c911fe 0x22940e685610c7a)) (q (w 0x13067708b20876b 0x264067850d0f1d 0xb7c30285c1013e 0x2c844ea824905b6) (w 0x1e143c4895b0ed6 0x20c0e883890f02 0x954260873689f3 0x2840e884f91ade)))) (q (q (q (w 0x248448488771226 0x237c45288cf11fa 0x158452e8641111a 0x167420f84190806) (w 0x741da85e1186e 0x144c69944c1839a 0x253c1c286b7069a 0x1f5c133826b0f16)) (q (w 0x180c01b85a10fba 0x232447d88ff11f2 0x297415e88711206 0x178461b859d0806) (w 0xed426088df003a 0x7364528561039a 0x2c8215ec0fd06e1 0x241c49e878503a2))) (w 0x1dac9d71baa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970889757340920266758),(6,1188999232510689289),(13,1116998822741934174),(14,9298253509369731408078),(16,614090803521052000414520320094),(20,118761685377159),(27,1585329197751697487),(28,8154330178673609777307),(33,954875282531164297),(35,109960827576454),(37,131956832059439),(38,614087779472288341232139903070),(40,86446239720610825192726550),(46,139103321989277),(49,74961887142613322904117342),(58,74962366942651357987012755),(61,986399382491603083),(65,95),(66,1013424279059169433),(74,8892344074405005230233),(81,1139531116342124698),(85,124806852133014),(86,34759827421229969580310534),(87,118761684787223),(88,131954281291873),(89,117659959230615),(94,574469467897426504580433453201),(95,435805674616520401644369838214),(108,121508115734677),(110,616567893005273939377871536278),(117,981886983817609243),(119,65289927079803932852248712),(122,534854175943384603354314457224),(134,599232500292500697545736077446),(144,12618090910408166268998),(145,12322934001327489499150),(147,133605830647955),(148,70373106745392),(149,73450729886136376067539078),(157,1139534415615697111),(159,7933036814230610911367),(162,224852074258438),(167,213858971246598),(172,3468199578132176617486),(174,707150362641645626),(182,1117015866715676750),(183,105558351282222),(184,61149356094497314178053301911675215926),(187,1085491220019675289),(188,990912328639299723),(189,8929174493463661822102),(190,66801232157986431163744398),(192,623997044361407791259945992392),(193,8486497687635838484680),(194,139104932995265),(195,1094496219781619895),(198,932356183070220359),(201,9150666047630171045977),(203,8301962680806213541903),(208,16107184253),(222,222104838832168),(224,9298023790046486437952),(228,503638508511097501598698292581171825311783),(230,5030639287365902242464101029036188),(233,31131758528153741401669642),(235,10847144907794660253719),(236,1139516820207960209),(243,126456052433063),(244,8855473083357954695207),(245,55012618834602977764950150),(248,1139544312226996437),(252,4868293345967603203088656224075916),(256,1013428676904624273),(258,235304078811196),(259,8523368657785053659340),(267,1139544862250991793),(272,7464233779847732961745848897241160),(274,136353803935833),(290,747804643539490373091471999016),(300,76473524077542662844252320),(303,138554573062273),(311,33851841631294956146851856),(315,98967926202513),(323,5050921696969480116896857270435992),(325,93700606493217123155705906),(326,1396179110094872614),(327,86447346507247450219020379),(328,1080969475564880016),(329,1094495670428672206),(331,17833685210871661313736710),(334,1135043461982617789),(336,66526963794000),(338,837748700830187535),(340,1139544311555612853),(345,1094498968694874259),(347,9150670557826466250928),(350,355814610286460953),(351,75264524615082322016346269),(359,93693927983660478973173782),(361,1094498966950027442),(371,8486322008206566809616),(374,62871558931738411075223692),(377,515044717463179285298995609736),(390,136352328237208),(392,136351657074840),(397,91276150149420264703877134),(398,601708380223371389323464294539),(402,4722789853673566847002),(407,8929206034605582499975),(418,8486484108109022879815),(420,75264635376620353927962834),(424,8855013651870170398734),(428,37478951172067865624117276),(433,409857805210853401),(438,9334894775043940892811),(440,355814610286460950),(459,36271058496239748084465688),(468,59485062437019035034756677438475403335),(470,8486466157489234174016),(474,2765623197298292877253689018565465838650318895),(476,1040450275608486038),(477,69521315270132644193656966),(478,74960522079073560222245021),(489,9150593984536695742522),(491,990912328303599755),(494,1094495120404390089),(502,8892393620597372362925),(503,1396172513025007638),(504,3099404326940615180298),(505,8276050093369543095791263295307786),(508,8375790192247954292870),(510,1117024664419311718),(518,118207567044679),(519,34456525915544701768908806),(526,435806883542358030672054009992),(530,842270998598467723),(539,864791196094308504),(556,557135888315051691075982991500),(560,4706053881015717925517962442309766),(561,1094498968963309715),(567,139102986346675),(568,132505379938449),(574,117651435364375),(576,1080987070167130256),(578,1139544310817661106),(579,616567590663134072626495529160),(580,856689267197407851383156326406),(583,337599989490933565040269309454190415839366),(584,7969961829223347151000),(586,73450582442805770187096216),(599,73148092724472930144239754),(602,990912328638808198),(605,8966158069546815512711),(619,123709822804049),(648,9335146978823103701131),(651,990912328974688403),(652,138546586230899),(653,963849490866233359),(654,138555110064257),(655,136903762043084),(664,100949475365900790123339790),(665,136903761952921),(674,4722803383716654276633),(684,8117553796212875042955),(694,76472675234545006568734785),(719,8965964399368870273158),(723,563013731606028348),(724,38689205292383034577305622),(725,76471457997163262328856714),(726,4722803382616403951638),(727,100953791849970842697588750),(728,968374537145081902),(729,76473487328187847724949713),(730,1288077327485755417),(731,73450766923757856256327884),(732,616567893005251421378190950552),(739,544988887534731344),(760,108202661326189092844003375),(766,76472638732920062094139546),(773,11879317569),(775,74962293209714411527741620),(780,1094498969097773234),(781,1121530462063894697),(785,56825306493165181198278796),(787,13577366650333038387277),(788,37783396483989687744757812),(789,4132561606655254822952),(790,10200997911),(811,1396199455086567479),(812,9335065929424584671392),(814,1585399016740061263),(816,65894058065304362475282454),(822,916177787583101432530488442964),(833,972895731106586825),(839,1414199006430904349),(840,5111781296717240300404234865836184),(841,4612194976866689835055),(842,162181455118376),(846,9150233649832362909775),(850,9335169527061702738093),(852,1135041812513841332),(868,8966131050149819564232),(870,117657945710681),(875,16913006721),(883,569514684835354494480337461270),(884,28455207006),(895,213856219643910),(896,13651153631026661179442),(897,216055242899462),(898,9335174029561080512725),(899,213308745809960),(900,34456525915544702910005266),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,3449143),(906,576514084926357584),(907,3547451),(910,16644055165),(911,1121520016233603229),(912,3481873),(913,8965964399368534728838),(915,465521977957035217378201403526),(916,25993897478173524536410118),(917,3449113),(918,3514649),(920,3394610782212584554510),(921,3383583),(925,10552519480648845975574),(926,16644964481),(927,15033442425),(928,1139516821147631770),(929,28992077918),(930,213310893555784),(931,3187043),(932,990912328437547147),(936,3186987),(937,599230989209031176004224843936),(940,1288082823433101326),(942,3468204084480583057422),(944,3547439),(945,113809252556943),(946,3186995),(947,106114953126063),(948,1288077327485820945),(949,3383607),(951,16624574905800796888285198),(953,3547447),(955,3416379),(957,14020088509751603503133),(958,1135026965348057115),(959,136355885244595),(965,3547457),(966,3187015),(967,3099395317538511470598),(968,218258695880776),(969,3318099),(970,222656742391880),(971,224306009833544),(972,1441220604597854256),(973,1878064824006098994),(974,175937968144431),(975,6774557567550973927755008600244294),(977,3383631),(978,2810191),(979,3481935),(980,3514703),(984,819740904289173527),(985,157236001693722),(986,186368428949510),(987,3383639),(988,2842967),(989,316947410253454002462005059606),(990,3514711),(992,16980476085),(994,2842911),(996,3514715),(997,58033162144884816790126640),(998,37480131907821365445066780),(1000,68725987041368),(1002,9298276030114096889970),(1004,1099011914909311159),(1005,68725987041360),(1007,414381199000559638),(1010,3449191),(1014,1842015679511912458),(1015,4132561611054912176172),(1018,139104597278781),(1019,1121530463808848081),(1020,1094495120471548054),(1021,8855419053355559501905),(1022,3416435),(1023,3449203),(1025,1008927827197239452),(1026,8302003221998886633617),(1028,8892303539259110441160),(1029,9334921794992907485337),(1031,1441222253865295901),(1032,36573880323514957748928556),(1034,8965959888621209206918),(1035,4722929496601989464156),(1036,139103053611165),(1037,986403780940742794),(1038,9187577559523492823249),(1039,28186771550),(1040,846779546229653676),(1041,38689869442725882091987023),(1056,10551974502760118951953),(1071,238057153364028),(1074,68723839295536),(1085,70375254491224),(1088,819750799357165583),(1089,123709286916303),(1090,8855301932278463569979),(1093,8264925050529462878257),(1097,8965964399369407144070),(1098,8590467132),(1108,3468204084480851525646),(1113,4722830383870988599310),(1119,12483715223),(1141,106114751733806),(1145,1139534415481405600),(1152,986394433816969373),(1158,86446461225628508497600559),(1170,1585337444088905816),(1173,3383424),(1175,1080969473349263407),(1176,12322934001327489499206),(1177,14832836817),(1178,1360113478899417105),(1179,2629919),(1180,9335137996364538454189),(1181,1085473624679514269),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,104579684157854059401461838),(1185,8966113035201688486074),(1186,12987588797361719836760),(1187,157236270161942),(1188,86447346669393527331102742),(1189,4722789856971967348750),(1191,3449209),(1192,544999332492353596),(1193,1008908577555570715),(1194,8855139796093801996316),(1195,30239120113686),(1196,119311441690777),(1197,3383599),(1198,117659959230487),(1199,36574175471427285135523865),(1200,4464634536727109369936),(1201,1585337444088873040),(1202,13872496542763753201752),(1203,1035947773545725979),(1204,9150688575523980214422),(1205,7895909108658951888924),(1207,38690090808156164995727385),(1208,4722789854223926706202),(1209,576527280542302296),(1210,981878737481195666),(1212,576514084926324816),(1216,1892398),(1217,116562259992721),(1218,1013428676904296593),(1219,3547423),(1220,75264118786712700272099528),(1221,11142297321521979711530),(1222,16644571265),(1224,1094478076094898346),(1225,544997683627565103),(1226,136355549544577),(1227,28723642462),(1228,102816619585650),(1230,968386083560824967),(1233,968386083359498375),(1234,157236270161934),(1235,226507985788976),(1236,1094477525801844870),(1237,8965959893570152513674),(1238,185710652966751841188820770839),(1239,118211527385238),(1240,9150512881256066572303),(1241,12322888959833724805134),(1242,102266796662930),(1243,139104596893867),(1244,8043694750228364476572),(1245,8154325639884241059904),(1246,1013430325634900122),(1247,1918668573440794230794),(1248,1139547611231568050),(1249,38689094508320955335622670),(1250,851266649557827642),(1251,106114416181401),(1253,6936818045462168944774),(1254,1085491219751624864),(1255,1121530463808848073),(1256,1139513522008596634),(1257,106114953085081),(1258,3514721),(1259,4169401060405050613807),(1260,1085491219751575712),(1261,139101174472872),(1264,102814874558598),(1266,2580767),(1268,1008926176184377434),(1270,3099395317540793450536),(1271,1013431426891784399),(1272,972895730502393991),(1273,1139534414675706009),(1274,139103322218696),(1275,1139531664957218976),(1276,12953419929),(1277,1139531116141191322),(1278,1094495120471548102),(1279,1139534415481012378),(1280,3481903),(1281,626472924476804481014614909120),(1283,1013430876330262681),(1284,38690090862208706373009430),(1285,176475307655190),(1286,8486466127797655748697),(1287,2810167),(1290,3449175),(1291,2810143),(1292,3468384250458057949206),(1293,2547999),(1295,38689426680315922522431502),(1296,8855473062466562695215),(1297,1139516820342284448),(1298,139103053766856),(1299,9150593984536427307062),(1300,37782510954694209209499677),(1301,3416445),(1302,3514655),(1303,106115557187752),(1304,31133086873890274165309457),(1308,1859791),(1309,18136064257745605194104854),(1311,1139547611231699122),(1312,94018647244934),(1313,842273747645841542),(1314,38688024574640084908032014),(1315,2892111),(1316,3416411),(1319,9298172437973059895374),(1320,1139547611231748312),(1322,2744607),(1323,360331405596770321),(1324,138555109933185),(1325,136355549806721),(1326,136354475802753),(1327,1117015865105063990),(1328,1139543209829310624),(1330,396364600662237198),(1332,990912328639307915),(1333,1134992872366907451),(1334,138548934615101),(1335,13208413754460270542886),(1336,1008926173768187931),(1337,1117019166458519654),(1338,1035930179346415643),(1339,70375052591118),(1341,3481969),(1342,1135030266030686301),(1343,1441222253865197585),(1344,8929070911221921120426),(1346,8486484158686758821927),(1348,203963098349590),(1349,103366642786347),(1351,576527279736995928),(1352,12550840474),(1353,157788509052988),(1354,116011027513491),(1355,842270998531358858),(1356,1859759),(1357,76473561110659443088392348),(1360,38688024574640084908064782),(1361,9298167940976341516444),(1363,226512079945793),(1364,972895731106144394),(1365,13872528070709923864664),(1367,1139531116342493384),(1368,1117027414004408500),(1369,1008885487811026959),(1370,990912328639144083),(1371,9335169527061367455956),(1372,11585073225236054728730),(1374,1103514961828012178),(1375,1080977169931051089),(1376,9298248997517256466510),(1377,1013430327178813600),(1378,1085491220020134095),(1379,9297843626821280489496),(1380,1139544860908855483),(1381,1080959577744744497),(1382,1080943079768596527),(1386,8486470663288824971398),(1387,7969961830324536705174),(1388,1013428127551529110),(1389,1094495120404332698),(1391,1013431426891849928),(1392,118211594215559),(1393,995413729243398294),(1395,114912791191690),(1396,134704738697416),(1397,5132063721434125112150308842307734),(1398,123709622509772),(1400,968389382498336903),(1401,136904298930380),(1402,136352328163480),(1403,121510196502728),(1404,9298280542513307254996),(1405,123709890977992),(1406,13872528070710125060121),(1407,1139544862251253969),(1408,9335147007962980720844),(1409,1139544862251253964),(1411,9187577558973267247304),(1414,1013431426354913487),(1415,8302007728900404797600),(1417,106115020226720),(1418,136355885326525),(1419,58337054090517623562469515),(1420,134156727500975),(1422,74960522106096258303393944),(1423,132506252378321),(1425,1094477526070509718),(1426,123709555318944),(1427,9150598488137598763160),(1428,83022926962826),(1429,1094477526070542490),(1430,869297544030929050),(1431,1974499),(1432,123709823721632),(1433,9335169527061367455961),(1434,783705505234690097),(1435,9150422813659485626426),(1437,133605831188693),(1438,1139544861244612796),(1439,136905573990569),(1440,118211594494102),(1441,819734300642893839),(1442,8154384215269987958920),(1445,1288082823701569558),(1446,120410617782426),(1447,157236001456153),(1448,1094498968359362743),(1450,123709622419609),(1451,1013430876196315281),(1452,563016481593081944),(1454,4722789871818260496410),(1455,563003285842837578),(1456,27506161805062804009533446),(1457,1855551774074085405),(1458,1121520016703504534),(1459,139104597278893),(1460,990912328639299788),(1461,423368604898213902),(1462,175930249584669),(1463,563016480385097815),(1464,8855450584058294812829),(1465,138554371711148),(1466,1139543762806513837),(1467,13355909257),(1471,1288081174434127894),(1472,1040449725517127830),(1473,157783609982998),(1474,4722803380417380696086),(1475,396364600662482970),(1476,1585333595798102089),(1478,27918336094),(1479,4722929486155689426973),(1480,226507516026928),(1482,576512433041326102),(1483,4722789869067065245721),(1484,118761685926023),(1485,4722911480553876996184),(1486,62870636635062723996123271),(1487,1950088878576943126),(1488,8486475169637500305608),(1490,75264635363109005894017224),(1491,1121520017039089872),(1492,1288079527045947421),(1493,130307229155533),(1494,1121530463808970968),(1495,9187564034979104710865),(1496,1139547611231781084),(1498,1288079524361379857),(1499,9298276039463033012434),(1501,986403780672577675),(1502,170430141227058),(1503,4612231017210527318076),(1505,1842129483595890698),(1506,869297544366366874),(1507,1139516821147631786),(1508,100949475365906288218857546),(1509,1040450275608510671),(1510,157235464585233),(1511,1585320401054597185),(1512,133605831123122),(1514,1842040971433844776),(1518,119861331779735),(1519,9003105606939157643476),(1520,1085491220019650705),(1521,123708816728209),(1522,66526762246192),(1523,1085473625149415592),(1524,69290938346567771454956415572857290778),(1527,1139540462862344379),(1528,118209782145162),(1530,12322888959833657655343),(1531,355810761995763734),(1533,9187573047126564462797),(1536,1040449725516931207),(1537,70375052623894),(1538,103367400792108542938767439),(1539,1288077326143430681),(1540,136902151143596),(1541,16711688364),(1544,1139544860908806301),(1547,544983389170769934),(1549,7707632599820903830486333428211784),(1551,1085473625619144864),(1552,5050916744907202214458887868367052),(1553,132506184319054),(1554,9335174029560409325768),(1555,1139547610761887957),(1557,1558314196654506013),(1559,103366642786331),(1560,3039579),(1561,8929206035155875692742),(1562,1085473625686147217),(1563,1139544311555875029),(1565,12322848430735546228806),(1566,1012735900909727103666564030482),(1568,130305953980587),(1571,827043686091145484349154623558),(1572,62871706699349633019265160),(1576,9334894772295564476554),(1577,1139516821147566234),(1578,986391685037965469),(1581,1089975025887764626),(1582,8929066404872709161106),(1585,170436315242518),(1586,12684984487),(1588,118207768879242),(1589,8929215044004330766538),(1590,1085491220020101280),(1595,8929188018558074314926),(1597,1085491220020125856),(1598,1089990971021205705),(1599,8929264583050610270409),(1600,118761684885527),(1601,120960977158219),(1603,73148129640483477639512268),(1605,1139514622124392616),(1606,121510733349021),(1608,1139544862318362829),(1610,1540294300318351379),(1612,9298280542513307295960),(1613,9298280542513911234761),(1614,12684984488),(1615,1072084487061781021328693927950),(1616,1441222257891876923),(1618,3320756248072293531654),(1619,6937411063155531667585166083743820),(1621,1139540462862180509),(1625,139100905865373),(1626,8892393620597372199057),(1627,1288081174165667865),(1628,130306826453197),(1629,9335174031209609765079),(1632,5132066197314388150353245138157755),(1633,986403230916870298),(1634,1094478076094898330),(1636,1139544862318100653),(1637,76473745663681218024734920),(1638,76473745663681217957617864),(1640,1121530462131069129),(1641,9335174027361318961352),(1642,846779544618852499),(1645,8929206035155875651785),(1646,1540279456911474743),(1648,1842034374364004401),(1649,157236001693710),(1650,9334921798840191492241),(1652,1121529913046376658),(1654,1288079527045980215),(1655,851282596369686674),(1656,1094477525197996179),(1658,1139516819335487633),(1659,9335169527061703000269),(1660,1139543212782157992),(1661,76473708765688919074701484),(1662,38690090848694061817856065),(1664,12618090910408166268950),(1667,8966090515553747280019),(1669,8966104026902922125513),(1670,9335174031760506552529),(1671,1139547610023592096),(1672,423368604898238478),(1673,1139544311153000629),(1674,1139544312226742453),(1675,4722789854223926640666),(1676,837755298705260571),(1677,1121520016837714127),(1678,497712046973484638866670493838),(1680,97318457401482),(1681,104575551798932480008347677),(1682,41875347351334291982979126257836023833),(1683,136902151217339),(1684,972895730904776839),(1685,57128644878783260614418486),(1686,1013428126947156118),(1690,224854087524358),(1691,175930249584693),(1692,1747432393037717551),(1693,222657211752454),(1694,123709890822301),(1695,1441222253865295925),(1696,1819489987075645487),(1697,102816485294234),(1698,1139540463198052540),(1699,6715263414508368551990),(1700,708171223601909577270332014686),(1701,133605831155925),(1702,1139543762806513847),(1703,981904030141407378),(1705,120960977551507),(1706,8855450582408893153424),(1707,1013430876330533009),(1708,106115557032093),(1710,106114483200145),(1711,1094478076094660755),(1712,28723388481),(1714,139102986313901),(1715,1121529913046163637),(1717,103366643761299),(1718,544755278406032920444406988938),(1719,157236269916174),(1720,1139531116342476954),(1722,9298023808193931870364),(1723,9298023808193931911324),(1724,8966135548799832473746),(1725,130304208887976),(1727,1094498968963571890),(1728,1094498968963571893),(1729,73450582456316567458594962),(1730,8929066404873044705419),(1732,73147133372170714242826386),(1733,1040449725651321031),(1734,599232499111764944048062873734),(1735,8855274904080005603375),(1736,111829918476942290041921591),(1737,4722789847626051567654),(1738,1396179110363324454),(1739,128107534688406),(1743,13651396827605965365330),(1746,47832447205390),(1748,1089992620221554834),(1749,8486511180284925698087),(1750,86446239810705907484319766),(1751,1013428677307007133),(1752,1139531665762648237),(1753,130304812941480),(1754,9187491979584358441120),(1755,121510666264714),(1756,1049465171377447046),(1757,1035947225669755014),(1758,9335174031210079281335),(1759,113259361722383),(1762,70374046162966),(1764,968374537145409671),(1765,927843788289327131),(1766,1080966175620202523),(1767,123705595469969),(1770,175929444278319),(1771,927847080649941007),(1772,164378196393990),(1773,990912328639283375),(1774,869298644482162856),(1776,6936818041062713081990),(1777,133055739748507),(1778,9335169527061367193780),(1779,824256598612434990),(1780,1135043461848514738),(1781,8080646800015084404883),(1782,38690090862204860700000344),(1784,12550840490),(1785,76473487157030168680571050),(1786,995415378779332754),(1787,1139544858761191562),(1788,1139527816330961034),(1789,1089998668676251814),(1790,136901278662809),(1791,96218677321870),(1792,9298172442926029996188),(1793,102815948431406),(1794,41377150568811382249562590997001109660),(1796,9150566928848098377817),(1799,9187573047676051800214),(1800,131957301805227),(1802,73450730012249808406995078),(1803,6715407572583371096198),(1806,1441220608355999797),(1809,8929070911221920907410),(1811,12953510060),(1815,4722803382067185033238),(1816,76170628652458287555674268),(1817,9298276039463033053394),(1818,98967926169768),(1819,12081045675),(1820,1139547611231781052),(1821,7600878270131204579382),(1823,1139544862250991788),(1824,1139542659738017964),(1825,1139513522210095274),(1826,1135028616763613340),(1828,7969961829223346929810),(1829,6494042137350181625991),(1830,123709286916241),(1831,963872585039691799),(1832,1139540462124204220),(1834,1139531114798727325),(1835,9187564045973885362352),(1836,914332989407846546),(1837,74962293209714411527602344),(1838,1139547610761617589),(1839,842272647798948011),(1841,1085497268139327657),(1842,1085491220020134100),(1843,1139544861982597307),(1845,4908912642396202648349303235002568),(1848,37481017459626041728663592),(1849,1121524415823773900),(1850,4722803382066648162318),(1851,9150404799260976144438),(1855,4722776353871411855374),(1856,1080981022584717456),(1857,1117015867252736089),(1859,7932924208295196156042),(1860,8597218685024632193230),(1861,123159664853081),(1864,76473561182720885484126380),(1865,123153423212631),(1866,1085491218744606873),(1867,1085491219280551951),(1870,8855364996965891448886),(1871,837769596718465051),(1872,1013430323420307610),(1873,8302025744398761451680),(1874,1013428127618662560),(1876,1950129011758063633),(1878,1013431426891849943),(1879,70374582861849),(1881,9298276039463032750258),(1882,73146875099735434166681735),(1883,102265051635847),(1884,120406858768467),(1885,9298167937122211668057),(1886,108202698242195238399959087),(1889,9298194954321929101383),(1890,1974318),(1891,69521204589668203077222534),(1892,16711606444),(1895,74961702814824861019668632),(1896,113256610586695),(1898,8265069165717538734161),(1900,136354877808745),(1904,1085497266528452713),(1905,4612208486017445404701),(1907,56826413428426639160983694),(1909,9298276039463032807607),(1910,1139543211641364653),(1911,1139540463198101692),(1916,842273747646120104),(1921,13872528070710125273191),(1922,1099011914909573335),(1923,1094495120471548039),(1924,1841985993033531402),(1925,990912328102273181),(1927,6899906535768945041562),(1928,279803768429039432424491483185),(1931,103367622207080622914215958),(1932,8154424767462272884882),(1933,76473708779200820958167212),(1934,139100906021032),(1936,73146727512274246242238635),(1938,1396179110363324438),(1942,1094495120404078731),(1943,846779546028318867),(1944,8486430115490425069607),(1945,119857236893723),(1946,10552519480648845975566),(1947,10469466139),(1949,8486186851289478258711),(1950,554663030772318813646223720462),(1952,11437499296285878313007),(1954,235851351547918),(1955,9664061455),(1956,9150620988537844391975),(1957,1094495120403939478),(1958,1094502817254269129),(1960,233104854622302),(1962,170430141227046),(1963,10551960980966120595481),(1964,1139544311555645621),(1965,11806492730053185994799),(1966,968358042658816138),(1967,1008919572671488015),(1969,126449676312647),(1970,990912328639324364),(1971,126447528566823),(1972,11142869348493644128270),(1973,1080969475564880044),(1975,1013431426757140633),(1976,16711516313),(1977,1099011913835569335),(1979,124806113878154),(1985,1824024376048820300),(1988,1837537373954220104),(1990,2176950012070290743302),(1992,1013428677307007121),(1993,1013428674152865937),(1994,9150548933144977547322),(1996,8966135553199758000274),(1997,792729753094307879),(1998,28411970635968100255842318),(1999,1013428677642551441),(2000,213858702778378),(2002,12013895848),(2003,7121240444704224657556),(2004,1013430876934668495),(2006,1819479541178261514),(2007,1121528813467697312),(2009,8301994203254759858316),(2010,123709823328401),(2011,1139547611231649980),(2012,9335174027911947329752),(2014,1693419988130340967),(2016,596758433233548811791408177292),(2017,1396146124410445865),(2018,767614100285683728870908674075),(2019,1121520017106231513),(2020,2176963526717933445159),(2022,9187564039926302974112),(2023,1121520016233693344),(2024,1121520016233332893),(2025,459421591307386920),(2026,222654258888719),(2027,950361788171845811),(2028,1139544311153205436),(2030,2029376059480614297610),(2031,1080981566971125846),(2032,1139534415280013472),(2033,1292559484488859662),(2034,1288079526509109295),(2036,13872496542763753201729),(2038,1121520017038999712),(2040,157242377297946),(2041,235857458683918),(2042,238052857880624),(2043,120409073868934),(2044,76169411027718040785748122),(2047,12214525975),(2050,1441222253865148433),(2051,47832447205402),(2054,842267148361449518),(2055,13824811023),(2056,27203745788116975902408719),(2057,58337607614445821954859142),(2058,2140020494574620327942),(2059,702640709861343247),(2061,1121531013698519208),(2062,106114953125934),(2066,1288081175776452630),(2068,508958439301939247),(2069,139104933027954),(2070,76473745663672971553325268),(2072,38689205319407381858934843),(2073,9335174031209408135340),(2074,1080943082922696719),(2075,9335137985368885264541),(2076,8264961052936457568282),(2077,1121501870599700534),(2078,27505460707176517778759686),(2080,599219805427547978290001461420),(2086,238050575859726),(2087,576512433712390161),(2088,9298239962829606625341),(2089,981870491076804751),(2091,25390246441301327309316143),(2095,1837521980522823709),(2096,8043627195683057139850),(2097,15089729419808250069021),(2098,14315218390085811142728),(2100,138542827675707),(2101,576512435457318934),(2102,15033442369),(2108,19647221518752543628550150),(2109,981902378725490711),(2110,235851351302158),(2111,238050106335270),(2113,10469728283),(2114,4722803383716654194714),(2116,119857237680263),(2118,37782510950181813489213480),(2121,8707655931444491026493),(2124,62870046285209169762017416),(2125,38689869402176441069002778),(2126,131945757810735),(2127,8154420235271450837128),(2128,1094478076094881946),(2129,131947905556559),(2130,131955220553809),(2131,8486204883282321530908),(2133,138553095626845),(2134,1099011914909302966),(2135,93698687838172068329078806),(2136,11438017216840095686703),(2142,106111194562672),(2143,106111530041441),(2146,13873068568094002118772),(2147,931005871798895159291025457210),(2150,1139544862251032757),(2153,131951059410991),(2154,74055672591451736891768982),(2158,927843781712404495),(2161,1288072928096919569),(2164,837755302261776400),(2171,9335147007960497430700),(2172,869297544030847121),(2177,62266542601580739373162518),(2178,8855473044873370263623),(2180,1117012566838542363),(2182,7140022261010161706786314215211100),(2183,837748699420811279),(2184,9298275989428407902297),(2191,9298122867041077305433),(2195,8486186877131357364311),(2200,8965959893569615552647),(2207,4722875442960160981071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e044ad80a10491 0x275c48e44c18712 0x158446f863d1212 0x223400e81cd0b2a) (w 0x1dc40a44f98c8a 0x68c020899d0192 0x3f441e89af10b6 0xdc412a826101ee)) (q (w 0x223448981d10982 0x165452e85990c82 0x73446f801d1032 0x216a1b8c94309f2) (w 0x113c041891312be 0x13064908909123a 0x24842b083b51239 0x13044ce859f111a))) (q (q (w 0x29742cc837111be 0x250c1b588190b2a 0x229427c801d039a 0xaf442b41cd919e) (w 0x216c0e882bc86e3 0x130645283b59226 0xccc10890890011 0xd842538679178e)) (q (w 0x1d9c09e839289f3 0x2a6c27c8ba10a7e 0x191454c81831eb2 0x250c0e6836113ea) (w 0xc4471f413d803a 0x107c307453f86c2 0x19247ac859d0832 0x744fa85e10306)))) (q (q (q (w 0x2842278e748aef 0x237c47e8877123a 0x15dc31e8a5b1212 0x7344fa813d111a) (w 0xcca09ec01d1286 0x14fc08e86792112 0x19d42ff459b86c2 0x175c0f2821707be)) (q (w 0x6cc4ce83030726 0x81c27b84a70b36 0xe6c1d986450c7a 0x166e1b0839915da) (w 0x226c798836310a1 0x6cc26088d910da 0x2bb432089d9111a 0x12521b1c59b0732))) (q (q (w 0x202a27cc53f09f2 0xd8c32484f90366 0x2bb42cd85e11eb2 0x250c09e83991006) (w 0x2d7209ec01d039a 0x3cec16d43638106 0x17fa27cc08316d6 0x124408e83e315c2)) (q (w 0xccc33b867915d6 0x1a7c58e817f1abe 0xecc2ca83610a7e 0x89c39143e38c7a) (w 0x6944ce839313f2 0xd8440c859907c6 0x13e46a3843287c7 0x1f743e987730f46))))) (q (q (q (q (w 0x36fc46f8909221a 0xed452f44f98106 0x47427b83a109f2 0x125433c8df70006) (w 0x237c14a85e106c2 0x228a1dac641111a 0x1adc3ac824b0bd2 0x216c3b08987129e)) (q (w 0x44343ee87d71242 0x20c6df890909f2 0xdc437a886089f3 0x29cc52f81d11a22) (w 0x36fc1da84fb09f2 0x357c0d48641111a 0xccc14a8c530406 0x17847ac8b1d02fe))) (q (q (w 0x16541f188df06c2 0x740e68943027a 0x25821b8c0830ac2 0x13ec4908909157e) (w 0x14fc34386790922 0x5fc0d4833306e2 0x3d642ca8361163a 0x73409e83e30bc2)) (q (w 0xdc60418943003a 0xe4c4fc82272025 0xdc41b081a5133a 0x73409e85991032) (w 0x10ca09ec01d1286 0x280a0e6c0830142 0x217c3ee43718a4a 0x13ec48480b1128a)))) (q (q (q (w 0x30dc54d8b070672 0x158432086450bc2 0x4f41b888030d2e 0x133414343b5803a) (w 0x2c455f87ca850f 0x398a058c909125e 0x2c21f1c1c50c2e 0x3dac0fe80b18192)) (q (w 0xf8c78e81bb111a 0xd941b484190842 0x2a6c2ce83390db6 0x1a5c4a18561050e) (w 0xed400e813d06e2 0xed66458a9a850f 0x4f434b89430306 0xed21f1c803003a))) (q (q (w 0xc041f18349098e 0xdc4143852d167e 0x7409e86971286 0x422408e8d96850f) (w 0x422408e434993ea 0x2a6c58384c701ba 0x314c6b583491006 0x2cfc17f83071af6)) (q (w 0x399c20f851f0d82 0x250c143818506c2 0x37600e813d0d2e 0x267409a81390e4d) (w 0x28fc2dc82b51b2e 0x185471f85e10472 0xdac28f86c10c22 0xa1e40c85990d2e)))))) (q (q (q (q (q (w 0x35ec10b803918a5 0x1b0430a828705fe 0x330440c851f0c36 0x16642cb859506d6) (w 0x250c09e869701ba 0x27c45204039803a 0x27d409d8cc51322 0x37615987d9162a)) (q (w 0x39346df8351119d 0xd940e281fd07d2 0x3dc08b8af51c7e 0x265427b8675111a) (w 0x4ec1d982070be6 0x178454c8b2f13ea 0x61c00e859101ba 0x264208bc9430072))) (q (q (w 0x1f6458a8cc512ea 0x264209ecb2f0566 0x2c2103ccc500da 0x7dc0fe82f70376) (w 0xce41b28369038a 0x12ec004888d040e 0x106400e85610c8a 0x4f40c3859d0842)) (q (w 0x2c601c8943022e 0x372458a82070011 0x2c42f086490fb2 0xe44a1813d0562) (w 0xfe42fc8ad48163 0x1d4253810f0566 0x45c0588005000e 0x1f040e240758072)))) (q (q (q (w 0x8544ce8af48163 0x26441038dc9073e 0x1d42cc836b1126 0x744a182b1030e) (w 0x2fc486a40758072 0x37409d85e10bf2 0x1904401857681bb 0x37dc06e8a5b0c7a)) (q (w 0xd8410382b1178e 0xe44a1801b003a 0x96206ec08300ea 0xccc17880dd02fe) (w 0x250c1b080390562 0x3b2203ac01d00ea 0x12ec004820706d2 0x178434b8f73094e))) (q (q (w 0xe403a89431b7a 0x60c735401d803a 0x239201cc01d1742 0x20c6f640759582) (w 0x43e74382e881bb 0x67a08bc0830335 0x20c26f413d8106 0x66e041819c830f)) (q (w 0x15320ccc0830331 0x20c2a5419d8106 0x9660418548833f 0x16fa143c0830b85) (w 0x20c27142b38106 0xd4604184e48693 0x153a1b8c08309c1 0x20c21843b58106))))) (q (q (q (q (w 0xfe6041843287c7 0x10d2217c083085d 0x20c4e144318106 0x10d60418a768867) (w 0x252a25dc0830eb9 0x20c5b544cd8106 0x13860418b5889bf 0x2e52271c08316fd)) (q (w 0x20c5cb44e58106 0x1526041897289f3 0x207a2a5c0830e85 0x20c5c6454d8106) (w 0x15de04189968a9f 0x311a2cdc0830dd1 0x20c61e45a18106 0xc9604183248b73))) (q (q (w 0x30ea2dfc0831805 0x20c3cf45c18106 0x171604189788b87 0x348a2f4c0831451) (w 0x20c38a46078106 0x183e0418cb68c13 0x3cd230dc083102d 0x20c5df46758106)) (q (w 0x1b3e04189708d8f 0x2f92368c0831ead 0x20c2e346db8106 0x1ba60418f508b8f) (w 0x2fa2349c0830d25 0x20c7ce47138106 0x1c660418d928e2b 0x287a391c0832061)))) (q (q (q (w 0x20c84247278106 0x1d0e0418d168e5f 0x41323a5c083193d 0x20c2a247578106) (w 0x1d7604189928a8b 0x40a23b3c0831a21 0x20c84d47758106 0x1e260418b9a8f07)) (q (w 0x5623cfc0831151 0x20c39d41598106 0x14604180508e77 0x2a3a3e1c0831a91) (w 0x20c88147cb8106 0x1f660418dac8faf 0x6a3f5c083171d 0x20c026401b8106))) (q (q (w 0x1fce041904e809b 0x44fa010c0830041 0x20c67e480b8106 0x205e0418a18902b) (w 0x409240fc08320d5 0x20c2b648258106 0x18e04180628adb 0x205a041d07d0aed)) (q (w 0x2bec01c484981fe 0x221e3de834890bf 0x231a448cb2f0cf9 0x198a449c8f70de2) (w 0x22a61c88c0b0c66 0x224478c9870279 0x2cc1b880310f7e 0x224c18581fd12ba))))))) (q (q (q (q (q (q (w 0x2bcc1eb80091152 0x26d40f38b1f0baa 0x14e427d86bf058e 0x14d4292863f077e) (w 0x3b4448941e78c82 0x79c17a86d68617 0x19fc5ef80e90c7a 0x14944488483165e)) (q (w 0xfb20f3c5351996 0x1af40f343ed8c66 0x224680d8bde83cf 0x40ca0f3c1e71cc9) (w 0x401c4524893859a 0x79c29785ce9153 0x250e7b18350922f 0x14bc360865b122d))) (q (q (w 0x79e48f81e70d32 0xd4221bc4370cc5 0x2dcc3314699942e 0xd4248bc1bf03ee) (w 0xf1c2304945874e 0x15fc5978bde878f 0x27d2230c6970b1a 0x118429286c10c2a)) (q (w 0x2cbc24a44618d2e 0xe6415f8e050946 0xbd418384730736 0x369444d42bf8c2a) (w 0x9745fb449591ae 0xd5c3ca81bd0396 0x1b4c5fa8501080a 0x1e9c1d3884914ae)))) (q (q (q (w 0x20b443388ad1456 0x137c39a8739113a 0x72e6df8495027a 0x9764768da51145) (w 0x214c280cda51095 0xa540a1825d0396 0x36fc4ae86850abe 0x21d41a588b88397)) (q (w 0xd4476186d31da2 0x1cd439b8a2b142a 0x19e419888ef027a 0x8641ff81cb0906) (w 0x18946bd863b0006 0x25743318dbf078e 0x223431f8b2f0c7a 0x804320838d0722))) (q (q (w 0xc142b0858113b2 0xc1c23983c90732 0x1b0434d868705ea 0x118436b82bf0c2a) (w 0x24ea0e5c91f03ce 0x39140e282bf835a 0x1b0434d83050396 0x79c23086d70c2a)) (q (w 0x1aec1f641cb923e 0x224415f85a30832 0x2cec57d801d17be 0xc140e5863f165e) (w 0x247c0f384610dae 0x2cbc35e8bde8397 0x72c292852f123e 0x79c0e5853515be))))) (q (q (q (q (w 0x3f1c64d8afa8397 0x79e0e58665030a 0x39942e7839d1841 0xe4433142bf8c7e) (w 0x105423687530d7e 0x14bc2928c6b190e 0x199431f81e7057e 0x122c4a041e78396)) (q (w 0xafe46b88e711b2 0x227a1e3c5af11dd 0x1cd43bb8ab905ea 0x241442a8c070696) (w 0x72c799818510e2 0xfb60f381ad0366 0x118608b89471a31 0x3b0c1d38c2b10e9))) (q (q (w 0x18fc24584d9057e 0x1cdc5248a1506a2 0x122c31e84610e6a 0x6b40e581e7030a) (w 0x79c1f688b4857f 0xafc17a895c87db 0xafe0d984d907da 0x18fc01c43ed91de)) (q (w 0x196c5d3452f9cca 0x2eb4360852f098e 0x13cc64d82ff0d52 0x79c0c283ed0a4a) (w 0x2e9a1f6c1cb0cca 0x12c426384c90fee 0x79c5ee80e30966 0xfb61f681cb0cca)))) (q (q (q (w 0x13bc64d863d0785 0x72c33281851732 0x23ba297c2bf11de 0xfb415f852f0a4a) (w 0x130479842bf8c7e 0x2ebc73243ed82b2 0x18fc4c48039174e 0x199464d81e70c7a)) (q (w 0x79e29281850396 0x18fc6df895d07d9 0xe3454082030c7a 0xbd40da888d05fe) (w 0x72c33282bf03ce 0x2a020f3c6410366 0x248a15fc36105fe 0x83460541a18342))) (q (q (w 0x24409e42bf857e 0x1306047813c87db 0x62a057c0af07f1 0x14543cb418b80ee) (w 0x15fc5d3450f8a1e 0x16be49b819a8a5f 0xa1a31dc11b1a51 0x2ea32dc4470aca)) (q (w 0x29541fc40bb88ba 0x187e6cb861e8d37 0x1c32354c1490335 0x58c78746bf81f2) (w 0x1fde7f1813c8da7 0x1c08f4853811e 0x3543c748918006 0x291c143489d8972)))))) (q (q (q (q (q (w 0x15dc4ea82b291db 0x152a159c6f50a0a 0x252e0cc8937930e 0x5024a6cfc90491) (w 0x80206cc5d301b2 0x29c84c41418a6e 0x2586115821492bf 0x113c4b18a4707f1)) (q (w 0x25c63888f5492db 0x390a49ac2651269 0x3dca4b9c1c51df2 0x37c19b49758906) (w 0x1a1c4ba4977855e 0x26cc3d28c0492eb 0x33141148c648f4b 0x7aa4bccb231656))) (q (q (w 0x25ee6ba8d77037e 0x233a4bec48b06c5 0x283c1a4497fa0da 0x263e3de81209313) (w 0x1b824c9c48b0769 0x3224cac6a3059a 0x24724cbc22f046a 0x267e467899b8df6)) (q (w 0x1eaa3e2c7c50769 0x1a6c1f647578eae 0x18fc148469b8122 0x37c454042918c8e) (w 0x270e35d86de9343 0x26324e4c63f133d 0x321a4ebc97f15e6 0x164467b49dd8afe)))) (q (q (q (w 0x278e4e488de93bf 0x275c2c886bd1921 0x275e4bf898d0dae 0x266a2f9c5f30bc1) (w 0x174a4cdc8cf13ae 0x1a6a4ebc5950356 0x1b5421b469b81fe 0x279e74486c0886f)) (q (w 0x27647f049eb975a 0x399435d84369407 0x1a84351899b163e 0x15fc47e44378dae) (w 0x12ae73584aa940b 0x30c40cf4a118d42 0x284e14a81430ce2 0x285e1f18a551799))) (q (q (w 0x3b123abc75707c5 0x198a50cc99f0142 0x15fc4bf4a1d9f72 0xe9c34d4a1f8dae) (w 0x28a63188caa8d37 0x11cc350881d19a5 0x25fc2e78e6508da 0x267c4cd86d7143e)) (q (w 0x39944bf481d931a 0x266c4cf8b3f0d42 0x287250fc6d7131a 0x294401c8c7d03ee) (w 0x27a201cc63d0c2e 0x1ce43d383c7086e 0x198c4ae8445027a 0x2cfc36a81f70612))))) (q (q (q (q (w 0x18f417c86171432 0x263440e8a1f0072 0x1b5c4e4899b133e 0xbec5008f688073) (w 0xa044468739036e 0x28743208d6f04aa 0x2c7c30a863d10ee 0x28642c6859513ea)) (q (w 0x267c4bf8a03131a 0x39921e3c6d71336 0x1b5c31883c7184e 0x267c4c6897f1336) (w 0x1a8464e86e4878f 0x1a8c36044379cca 0x173c21b865f038a 0x1b544e7839e886f))) (q (q (w 0x10dc2c685910162 0x10de22283e28163 0x266c36b83c70161 0x267c4c6897f0072) (w 0xe64f1881d11fa 0xe4058c92b134d 0x185e047819a878f 0xc8a32fca250dc1)) (q (w 0x1334467432393ca 0x122c1a844cd8072 0x1cec23088b48daf 0x207631f88de8e77) (w 0x166a4bfc561050d 0x7ec30e498d94f6 0x142c07f837083f7 0x266e13686528c3b)))) (q (q (q (w 0x1c4a4cfc6ed11cd 0x1ef41a847138ad6 0x15dc516819a934f 0x1e6c2a749c98142) (w 0x1bfa4e7c48b0f37 0x10b41a849e382a2 0x183a216c3b50332 0x34f40bb49e98296)) (q (w 0x159c4924a199d2a 0x28ce6ae89c6943f 0x1b0251ac35f0669 0xb2c86645f58bea) (w 0x28f607482ba946f 0x261222ec45d050d 0x3ed44fa89858a6e 0x26841168de49483))) (q (q (w 0x8cc71c89a0948f 0xb0438449a1844e 0x1b8435088828e13 0x2cc41cf4a4b8b9e) (w 0x355c0da8b570526 0x294e3128e66949b 0x29760e186a31c7d 0x286252fc6871fd1)) (q (w 0x13c0004a19834e 0x79c60f8c0a94c7 0x29ce72f8df094cf 0xccc34281271e31) (w 0x29e6238866294ef 0x131c2a980e70959 0x2cbc16988209507 0x2da2169c2ad0386)))))))) (q (q (q (q (q (q (q (w 0x438c4334a87898a 0x2a360da81ad105a 0x922547cafb0ba5 0x140c3cb4a9ba1a6) (w 0x24450b4a9d89fa 0x1bcc55588a2942f 0x11243cb4a9f9156 0x38dc1c94449889a)) (q (w 0x1bbc2ba8608889b 0x27d42e483e8954b 0x221c2bb4aab8b96 0x186a55dc3a7155b) (w 0x191c470461b8d12 0x20fc0478091111e 0xc1c01c488f836a 0x156c3bf83329583))) (q (q (w 0x2b3e2bf83611592 0x2b462ab8e590ab5 0x217a569caed0b9d 0xcda56ecba70a4a) (w 0x2b7e1088dff00ce 0x153a570c0390b7d 0x15ac43b4ae58072 0x22f2575c9230ad7)) (q (w 0x152a577c8ff02ae 0xa7c1924af5973e 0x5244f28198960b 0xcec670468f8d1e) (w 0x2c2e19d81bc9613 0x1c1a1e3c381078d 0x6547d083210676 0x152c38b829709ca)))) (q (q (q (w 0x27414bc3810072 0xc5c1c24b11812e 0xe0401c81ef05b6 0x32402f8086862f) (w 0x1044624405f818e 0x59454a881a8193 0x37c66a4b1b800e 0x2ce607e881e9643)) (q (w 0x1e7a23dcb7108f5 0x69c2ea4b47811e 0x3948294b498b2a 0x2d66163844c96a7) (w 0x12ea5adc0a10861 0x1a6467144bb811e 0x2a8c2af46998216 0xe9c40b4aa38aba))) (q (q (w 0x205e48988ef11be 0x285443d8eb906e1 0x6ac7f64b5d8a9a 0x23f25b5cd3d17c6) (w 0xe9c36b4b738916 0x25864b080c28daf 0x30945bcc3691b61 0x184c30881c513ea)) (q (w 0x16445bc4b7b9bf6 0x147c299811e96f3 0x2dfe0af8f0e96fb 0x19c25c5c0390aed) (w 0x13242584b7396e6 0x2e3e07b8ae0971b 0xe1a11dc20f0475 0x23525c9c8d120a2))))) (q (q (q (q (w 0x2e2a5cac92904c6 0x29545ad4b97945a 0x3b544854a55904a 0x57c53e4abf957e) (w 0x1e405f4b9b82ce 0xd5441440798006 0x37637a80dc973f 0x4f25d1cf450aed)) (q (w 0x222c25d4bad81fe 0xdbc52e488b9072 0x2ece2b38722975f 0x110a5dcc987022d) (w 0xb2c71f49339266 0x26364c68654977f 0x6a5e0c697042d 0x23c5d64bd385ea))) (q (q (w 0x2eb6414884710de 0x2f4a4cfc99f11c1 0x2f5e17a8bd38e7a 0x2f5a38ec71d1245) (w 0x1aa45d64bd78c7e 0x2f6638e801a975b 0x2eb609e8bad1c9d 0x237a5a3c149168d)) (q (w 0x1bac4724bd797ae 0x2f762bf816a97b7 0xbe017802d1645 0x2c82013c0272261) (w 0x2542114c9770452 0x34ec46c4be58a16 0x3dc44881171e5a 0x66c389873497d3)))) (q (q (q (w 0xe1443588c911aa 0x2d422d7c0390b5e 0x25dc07182291eee 0x17ec0954229800e) (w 0xba44bc81271532 0x8a615880050452 0x17a2055c2b10155 0x209c42288290a0e)) (q (w 0x146c04788391062 0x2914467451b925e 0x260c441892f0a36 0x3e642aa86490886) (w 0x3bac35e82fb09ee 0xe419c836906ce 0x2f444bc81c70452 0x9c017888d16a2))) (q (q (w 0x19fc16881c503c6 0x17a615882e903ea 0xbec497851b0f3d 0x110c77589831106) (w 0x2a0c0b185550dc6 0x2d445e881431f32 0x80c013802f0562 0x166484447139322)) (q (w 0xc4c75989a30dc6 0x1c4c31d84a30d7a 0x17a44c88d7b0c92 0x25e4114802f03c6) (w 0xb445a882e903ea 0xc4e44682b10cfe 0x23144738ee310d9 0x59c321836911b2)))))) (q (q (q (q (q (w 0x4ac0e2820702be 0x20745eb83130012 0xba40fa89790452 0xb443438b510906) (w 0x4ae15880ab0cfe 0xda446c8ee311cd 0x7144f08ff710da 0x77c323816f1322)) (q (w 0xb44095823d049e 0x2d4433f84830d0e 0xba44bc81f50156 0x2a9a055c2b117ae) (w 0xe446281170e66 0xac41b38ff90286 0x4ae5eb81c306d2 0x220c497851b0999))) (q (q (w 0x42242aa84431306 0x3dc01780270236 0x17845a882b117a2 0x2e6c2d68ab28627) (w 0x110c22289831106 0x1bc03384ed0b5e 0xc4c004811f02ce 0x2d445e88eeb05f6)) (q (w 0x191c321888d0bc2 0x3dc11480390256 0xd9c7fc81430672 0x2f5c0e183690562) (w 0xc7411480088257 0x10ca189c2b10452 0x24bc41c88cb011e 0x192422189831106)))) (q (q (q (w 0x13b40108511111a 0x12142f08b511b7a 0x57c037806706fe 0xce407b8bd70072) (w 0xac4166881d0256 0x8a400480ab0626 0xbe40108ab28627 0x214c418431d9542)) (q (w 0x260c441892f063a 0xe408f84ed0886 0x2f440e282f701ee 0x1784446864916a2) (w 0x2403480710422 0x2f5c1898b2b0406 0x2ac09583390452 0x1a615882cd103a))) (q (q (w 0x80c5f4874f0489 0x45c04d81431656 0x1e04399895b0866 0x98c0f682f70706) (w 0x238446281c50012 0x17943228643111a 0xe416a82cd00d2 0xce407b822917ae)) (q (w 0x1a640e80ab0256 0x1edc4a889750c39 0xe0c47287810a16 0x214446b826305f2) (w 0xe447088c5038a 0xdc447a411f97ae 0x9165dc89510f7e 0x9144278eaf118d))))) (q (q (q (q (w 0x110c17c88831d06 0x120c3438555038a 0x19fc5e88f990286 0x190c2f089ab16a2) (w 0x2f5c01c888d023e 0xbc00182290562 0x2f944724027804e 0x214446b868705f2)) (q (w 0x191c58c816f038a 0x46c1668027047a 0xce409580690226 0x3dc40e82b117ae) (w 0x2f5c57040278156 0x9c662814301ee 0x427405840278156 0x233c31f802f8072))) (q (q (w 0xf4061406997ae 0x2bcc52589dc8157 0x132464341138afe 0x37ca08fccf716d2) (w 0x2bb4732412b8386 0x4ac31c416f8afe 0x1a8432f42459c22 0x158432e43138736)) (q (w 0xe0e2828924863b 0x334084817514c5 0x2f3404883ed0172 0x247453c883c82eb) (w 0x35c2219c26304c2 0xda242c39b0932 0x2232266c44f0442 0x16cc3a9451183be)))) (q (q (q (w 0x146e2e988f3099e 0x16663008ebd11dd 0x31522d7c6111449 0x1a5c33e45b386d6) (w 0x79e0f380388bd3 0x2c02169c64105a5 0x161c67b463b873a 0xeee00283ba8cbb)) (q (w 0x3d6a32fc6f11941 0x302c01c46f18df6 0x117637c845c8df7 0x132389c6ef143d) (w 0x29a40bc404d8dea 0x1d3e1cc899c82f3 0x40122d5c0070b55 0x6fc03c47538dee))) (q (q (w 0x121e1cd848680f3 0x245a0c1c39b0305 0x70c539479f83fe 0x231e11789a08f6f) (w 0x1faa122c2450c6d 0x186453b46378dde 0x11ee1cd847a8c33 0x20523f5c0391725)) (q (w 0xda452346fd8dfa 0x10ce12a8432902b 0x15b248bc6b91421 0xe41c3456d8dee) (w 0x1bec28e43878702 0x136356804c8def 0x1e224a8ca2f0071 0x1be44b647898de6))))))) (q (q (q (q (q (q (w 0x186e375861a92b7 0x202a4b6c73d2189 0xe7423d480b8df2 0x20560e1881488f7) (w 0x3c1a48bc697122d 0xe841a849758a5a 0x26766708f8892ef 0x25ba4d0cb150d01)) (q (w 0x1dcc5de49a38c06 0x2b2454186809357 0x3724f0c3610666 0x284648480dd8a0a) (w 0x59c2124a1f9242 0x1b8420f8e38884b 0x184c3088f1d073e 0x42c4a246138d2e))) (q (q (w 0x28be1d38698928b 0xd340298013081d 0x338c3d98f55177a 0x1e2c4c38773070a) (w 0xbf40d2844c8027 0x103e20a86e2869b 0x1b82522c1ad0ba5 0x291e1ba858b023e)) (q (w 0x6cc4c38c0710b5 0x13140c38a030f7e 0x27741d38b690906 0x23bc48988770afe) (w 0x197431e88bb1212 0x1b345eb8427148e 0x1ab400d86f50366 0x5be24c816e948f)))) (q (q (q (w 0x13145648a471405 0x2da40b789dd023e 0x19745eb84270afe 0x1cfc00d411f8d5a) (w 0x15fc491473f9242 0x23de69288f6948f 0x1cfc00d86eb148d 0x1bac47b8862948f)) (q (w 0x291e523892091ef 0x23de0d981b511ed 0xe9c34d84d714c9 0x1dfc5b444d78122) (w 0x7146bd8b79178e 0x2b2439f8bd7084e 0xbc45ec8a4717de 0x1054581469b85d6))) (q (q (w 0x1a7634e891c94c7 0x714371863507fd 0x1c6a982eb071a 0x2f645238bd7084e) (w 0x5244604a6985e2 0x29ce6e686f310fa 0x29de42186f3107d 0xff41d38fdf11e9)) (q (w 0x71c54d888d0c8a 0x1a9c251889105d2 0xbac1c68b3d0efe 0x35540d98bd90036) (w 0x1cfc0da8bd7084e 0x28040488a5715a2 0x15740b48bcd0e72 0x1a7453b8a1707d6))))) (q (q (q (q (w 0x291c00d8a7317ae 0x1cfc0d681b50d36 0x118c67b42eb94d2 0x23d21fecad116d2) (w 0x24640b784d789ae 0x47c32e88611086 0x18f42f083fd0366 0x6b40da869b05d6)) (q (w 0x109c39f8a4717b2 0x135c48c411f97ae 0x216226bc8611086 0x23bc30e8187074e) (w 0x2eb439b8a1509ae 0x399444684fb0142 0x47c14984a30c82 0x18f42f083fd0906))) (q (q (w 0x6b40da869b05d6 0x2f645eb84270366 0x2a1a08fca470e7e 0xa4e4798c6d08da) (w 0x291c5ec89f71c4d 0x18cc72d411f823e 0x240c375890485d7 0x2114375884287fb)) (q (w 0x216c366884888db 0x18f448988ef074e 0x429a26bc14b17ae 0x211c2858a650c7a) (w 0xd12319cbd710de 0x21542858a650c7a 0x2f5c31984d711d2 0x1cfc08f81b3035a)))) (q (q (q (w 0x396a1a2c6f3123a 0x1b8c291838f05e2 0x2f6408f801d0b9e 0x1cfc1a28bd7084e) (w 0x7456942f1923e 0x109c178862f123e 0x1cfc5ec811f17ae 0x126c404411f868a)) (q (w 0x17342e58e65123e 0xd1439f811f08e6 0x1bcc48e8bd7084e 0x19946a68bd8823f) (w 0x2484379891d023e 0xdbc689411f8036 0x6c3208a7685e3 0x47c05080911056))) (q (q (w 0x6e39f8bd7036a 0x47e11a82371f81 0x298449d8e01056d 0xade13f8393046e) (w 0x389c00d8a6117b1 0x21f437988788037 0x22f437988c0868b 0x6e00d8bd286df)) (q (w 0x1922239c1db1119 0x1bb443c44d784a6 0xbd400d452390fe 0x447c552896a8037) (w 0x1ff45b942f58b8a 0x215407e889e8b9b 0x215c07e84e48c67 0xdac2cf469b9142)))))) (q (q (q (q (q (w 0x1a7607e88248b3f 0x209439b871105b1 0x23640ab88b085b3 0x23f40ab88ba8d9b) (w 0x3ccc19186748e7f 0x22ec53588ce8647 0x215c59c88b69013 0x66a415c8f91142)) (q (w 0x1a1233ac67501d6 0x2142424c4a7056a 0x3f416f48919672 0x42ac01b88de91eb) (w 0x3edc6d98bb09277 0x291e13680b0942f 0x1aca4b6c68712d9 0x296c485890f127a))) (q (q (w 0x29a6044819a94af 0x2ec2535c80b124d 0x22c253ccfb7046e 0x224646c889b1122) (w 0x20c445780911745 0x2a1e01c88c9118a 0x2474550c263078d 0x2382569c8cf1567)) (q (w 0xe9c0c34ae18142 0x2cae296885a9603 0x157a59cc6471119 0x1ea5b9c55d1b52) (w 0xe842f7407b87f6 0x744044864d0886 0x2e4e22288b31316 0x221e3b883a1110d)))) (q (q (q (w 0x283e1708a0f06a1 0x228a5cdd10511c1 0x27c40044bad8216 0x234422788c49763) (w 0x2f4e22788bc9773 0x170e21784070b85 0x2f5e07380e51381 0x61c66e8e3b1759)) (q (w 0x112c7c44bd986e2 0x23ba4b1c92512c6 0x2f9627d85051e0e 0xcd25f4c1631d41) (w 0x11d45b54beb84a2 0x11e423d44759fa2 0x2cc45744bed9c9a 0x2fb24ebc59513ae))) (q (q (w 0x2f8c7528aed08d6 0x14944e6885e95d3 0x7463e8ea4939b 0x2fb64fa857f0b22) (w 0x233a5f8c0b1119d 0x16347394bf38712 0xcd445d4bf78b22 0x270a5fcc143029a)) (q (w 0x247a4e1c22f0466 0x8bc1198bfd9c72 0x1ffc6c888a497ff 0x23f424586070f8e) (w 0xa7c5448d908c0f 0x211c43888670202 0xc1c36086870c0e 0x35942bf85950ac2))))) (q (q (q (q (w 0xd42303c01b1386 0x181c5ff47b98f72 0xcfc12a81288c0f 0x1e6a544c039119e) (w 0x21c4433848b053e 0x35942bf85951512 0xe44e186c10d0e 0x211c07f87de9513)) (q (w 0x16542b088710916 0x2a2417d8d650afe 0x15840a6897c9807 0x1e043998c06980b) (w 0x301442a88c9101e 0xe454482fb1806 0x35942bf8bff0c0e 0x203e5028d648c0f))) (q (q (w 0x19c414a83311175 0x2a265fc819e940b 0x2a243e387ff1409 0x1584113880f0916) (w 0x8bc6b286c10d0e 0x122c50947c79386 0x21a443883350662 0x16542b082270f8e)) (q (w 0x270c36086870afe 0x2ffc303822f1aca 0xe45f8460791de 0xf542eb83910f8f) (w 0x38e43038c3313ea 0x1634117823304aa 0x3792303cd650afe 0x19645f6480f803a)))) (q (q (q (w 0x70c40748698b22 0xfa400f848e901f 0x190c1d78ad903f6 0x8cc0df89f5101e) (w 0x6cc2e5827d0afe 0x3594303827f10d2 0x181c6f2448f845e 0x172e0e18233045e)) (q (w 0x190c0fd80bd0521 0x220c32c863f075e 0x123c4fa85cb003a 0x35942bf85910b1a) (w 0x28b40ba40bd8c0e 0x166c2bb81290e42 0x7ee2ca887682eb 0x7660ec8a6114ed))) (q (q (w 0x17a075cf3301d5 0x211a021c2830086 0x2846b7886f0b6a 0xa4634b8b3e80bf) (w 0x28b444d8bcd1059 0x123e2df85770216 0x172e39b87111e49 0x23ba32cc1c71bf5)) (q (w 0x273c48f480f9fe2 0x273c471486991de 0x2152437c8d711b2 0xe4474890315fa) (w 0xe44958aa69387 0x16d442749cf919e 0xe444a4a05918a 0x208414a84de9427))))))))) (q (q (q (q (q (q (q (q (w 0x266e229899a9513 0xb8c2ff808909ad 0x173c1ea83df0336 0x28b42f18c2515e6) (w 0x109c00d80390aee 0x21bc5798a4a89af 0x6c14a803909ae 0x1a1c5bc8b8d16ca)) (q (w 0x35ac318823316ce 0xcc417283350286 0x135e1b486e3045a 0x44c6128af31761) (w 0x2de435084d702ce 0xcd46b5863116ce 0x44e1b486e3045a 0xcc43bf8b791ec9))) (q (q (w 0x173c1b486e3045a 0x70c5b381131562 0x94c0548e8089af 0x24722f1c1df0c8e) (w 0x109c2358b350ca6 0x111401c88cf0c92 0x190c23d90888ca7 0x178c2cd8a7b0ca6)) (q (w 0x270a23dc01b0072 0x3a044378a4100be 0x28b444686530c86 0x29ec2a6894f0aee) (w 0x270a02fc0390b36 0x191c7408a4110d2 0x2dfc2a6894f00be 0xe40df847b0012)))) (q (q (q (w 0x8cc31286870036 0xcd419882951ad6 0xda43718631045a 0x44c55885cf0d4e) (w 0x17e26b81c316ce 0x17c4b4801b171d 0x50c5b381c30226 0xda4371822d066a)) (q (w 0x22343c58dd480bf 0x152c467891d0c8e 0x8ea089c01b0072 0x2de40308af30c0e) (w 0xcd40b5806186d2 0x37943248f2f041a 0x15fc2ca83690386 0x19220b5c11300be))) (q (q (w 0x418419a80671dce 0x44c0b58233045a 0xda402f85950afe 0x8ee5768c7e82d7) (w 0x26dc14a868710dd 0x25f40a183350666 0x238c4fa823b11ae 0x15841b48b7911b2)) (q (w 0x30bc3cd447b8afe 0xda426bc48b12fa 0x1a1c00d80390ac2 0x23ba2f1c8ef00be) (w 0x26dc19a814312fa 0xe42b083690bc6 0x178e48f805f0036 0x78c1db8b7b1bc9))))) (q (q (q (q (w 0xdb42d58009045a 0xda40df81c3066a 0x17c4fa816b0c8a 0x80c050824683c7) (w 0xb8c1db8b7a86db 0x70c6f280610012 0x17c4fa816b06d2 0x16d442a406183c6)) (q (w 0x18944cd88371482 0xdb41988d6b00c2 0x166c5168a7b1402 0x23a444482631716) (w 0x1b0c2f189bb11fe 0x19142bf83690b76 0x17c089816b08f6 0x27d2030c01b0072))) (q (q (w 0x2de40b580610476 0x395a030c05f0afe 0x181c2c689f5163e 0x184352863115e6) (w 0x17e1b48b7900be 0x8b4371859517b9 0x26441038cc50452 0x1c9202fc36900be)) (q (w 0xd407683ab0f1a 0x4b409784bd0586 0x305c39b80d70e56 0x4ba01ac50b027a) (w 0xd439b800f0e56 0x142c07e8767027a 0xd60f38522801f 0x243a030c3a90bd5)))) (q (q (q (w 0x2a4a06bc8e514d6 0x140c82f40ed867e 0x3852089c287179e 0x199464d412d800a) (w 0xcd4156844c82d7 0x3e8438d41e38666 0x340cd8867009e 0x6c05d80b90492)) (q (w 0x1c84500874b145a 0x10d42bb854b10d6 0x99437485c5011e 0x21e44aa887f0d26) (w 0x24dc354400d816e 0x36006804f811e 0x97c006804f10e5 0x13e4498fb6801b))) (q (q (w 0x2e624d852109e5 0xdea05dc5971fb1 0xaa453c8fb71b7a 0x131c2a9859c840f) (w 0x1712114c6e10cfa 0x22a4477423b8a0a 0xa544da83350286 0xb0e3d484308493)) (q (w 0x13a1b6c98515f5 0x11a4497437b94f2 0xd6c85043a988d6 0x14dc23285d08757) (w 0x11a600d88ce876f 0x11ee24581570769 0x12f64778b4f10b5 0x223229bcd2112c1)))))) (q (q (q (q (q (w 0x1a6213864700d2 0x165e48d835510e9 0x2c601c892f0161 0x20e22e6c5cd0a9d) (w 0x20d441b88270a8a 0x17463de83708a8b 0x3ad22f1cdb70b9d 0x6ac23a45eb800a)) (q (w 0xe1412a90928c0f 0x46c57846538712 0x39c07189788d27 0xac61588b511f32) (w 0x2a3a374d0bf0071 0x2a4446471b930a 0x5d613681748e43 0x2682392ce331731))) (q (q (w 0x2e9c55f472b99de 0x9b4467474b888a 0x384677478d907a 0x21a629285d6906b) (w 0x33ba341c6831741 0x1a5c2f4867f094e 0x22262f090ac90df 0x3eda449c0fd128d)) (q (w 0x17d4277486f90de 0x22a689389068beb 0x4f408b808d029d 0x53e0d58ae8811b) (w 0x275c7d9807f1d21 0x16542ea8be31c9a 0x238e69f8f8c80ff 0x183a474c0fd10a5)))) (q (q (q (w 0x2bca307c0fd1706 0x214a49bc5d316ae 0x58c5e2495584ca 0x19661d0865892c3) (w 0x5de74a8afb02ed 0x3ebc2be8fcd15f5 0x28044a68b4692d3 0x3c2a4a6c6a90e72)) (q (w 0x112c3cb499b8b16 0x143c43d85c50ac6 0x26862bb89d50cb6 0xfac2b088ed07c5) (w 0x155a476c55f0ab6 0x1ccc1f587d312fe 0x23b40a1819b0eae 0x23b662086e28eaf))) (q (q (w 0x3f42df831905b9 0x30a4bfc54b0ee6 0x26ee1ff84170822 0x281a4e1c44f1549) (w 0x17c09549d78366 0x4142164a4b841a 0x170454e442d891a 0x1afe35f850e891b)) (q (w 0xf3c28682c513d9 0xe143e586b3043e 0x24ac3c0854d129e 0x77c0f0804c879f) (w 0x225418c84e483bf 0x7861c080390b7e 0x15b2042c1b30109 0x16042e947cb8a16))))) (q (q (q (q (w 0x14fe00d853e93db 0x1a0a535c261104d 0x2b142e78e650936 0xdec5fb8a50951f) (w 0x2a9e1ee8afa9527 0xcd2562ca13109d 0x47484482ff1af6 0x38e41488d0715b2)) (q (w 0x15fc1b0801b003a 0x2a9e553801c8523 0x2ba604880af07d9 0x6c54986971111) (w 0x158c2b287449113 0x161428f85b695fb 0x35fc48f45898b12 0x21840c2885c966b))) (q (q (w 0x218c59fc6f50df2 0x3c6c71f46ef8dde 0x39dc518882c96a3 0x97424a80a90ece) (w 0xa544d4895d0a02 0x2fac198814300ce 0x191c477808904a2 0xe641df40a98c8a)) (q (w 0x245f780310c72 0xd8419681270c32 0x1d9c73b8a6484bb 0x226a30cc8ef0a02) (w 0x2392518c82d0122 0x28325abc8430122 0x2d5c44786f31e06 0x1ef440383491d06)))) (q (q (q (w 0x28c45de87710ed6 0x6c4ae88ef0c32 0xc41d083bf1a3a 0x9743a082951352) (w 0x27e400d83930166 0x7d471f86970d0e 0xd847ac81c503fa 0x7d405482530422)) (q (w 0x27e471f81c50d2e 0x3d64320864706c2 0x2a600d86451532 0x7f654186791591) (w 0x83479782490661 0x2a61b0801b0152 0x9d413890f70389 0x2a61b080a904f6))) (q (q (w 0x6c15f864116a1 0x4aa124c0a906c2 0x6c0548249041a 0x12543d583f88153) (w 0x30c55f8dbf11e2 0xe845bb83c107aa 0x1405a86491bf6 0x2a400d888d12ba)) (q (w 0x1be46d5888a8493 0x7a43b7425d911a 0x223412e9035114e 0x14dc0448f3c84bb) (w 0x6a44c188030092 0x23bc48f85cd04ba 0x97600d895d0406 0x9d645386f91141))))))) (q (q (q (q (q (q (w 0x4ba1dfc4e51149 0x1cb44848b3f0a0e 0xefc13a82dd0ee2 0x10e421e83e90066) (w 0x190c12e855f144a 0x1d0414a8c7711de 0x92400d895d0152 0x1a1c115820f16ea)) (q (w 0x1aec5f784d3089a 0x379418389b70d7a 0x1d0414a81c3045a 0x89c711800503ca) (w 0x2a400d83610256 0x1bbc42b4033837e 0x7968038274825f 0x23845c386590579))) (q (q (w 0x9d459f86f90a0e 0x223448485bf0036 0x2dd4477864912ba 0xc1c4db86bb0152) (w 0xd840e1822d1bca 0x6c09580330286 0x71c6fd81e88457 0x141c5c389570742)) (q (w 0x92600d8b3f0df2 0x9244ab86431b55 0x23bc4ae85bf04ea 0x50c115888d0036) (w 0x1aec0548b750066 0x8b46f28307136e 0xd8400d812b0386 0x23fc4aa88368067)))) (q (q (q (w 0xe843dc819e8457 0x50c84480451556 0x25da0cfc57f0ac2 0x1144008aab0f7a) (w 0x388c14a80050ce2 0x8ac245819f0e82 0x6d42bf888d12ba 0x1aec1838033035a)) (q (w 0x11343438bef1bca 0x4ac10189b7045a 0x6c477891f16ea 0x6fc0e180a906c2) (w 0x26dc34b83108067 0x183c45240458036 0xa540a1801b10b6 0x11459683610662))) (q (q (w 0x231c58e419f8066 0x70c1b0801b0726 0x2d541f080d88457 0x4224092808513ea) (w 0x11342ca857f1ad6 0x6c0d981e313ee 0x2de401981c306c2 0x401c45540d9833e)) (q (w 0xa54343903901ba 0x50c2b083310dbe 0x27dc22683070466 0xd84477839303c6) (w 0x6c06c80330386 0x261c440819a833f 0x1ad44068249a00e 0x97681c86f50a0a))))) (q (q (q (q (w 0x8b45f785611421 0x23bc12e82950662 0x6bc06c80a906c2 0x369212ec01b033e) (w 0x3744508839011e 0x8b414a8bef0ac2 0x9740a18c530e82 0x2a444680d911de)) (q (w 0x37600d819f035e 0x40e41c182490fb9 0x296c14a8b2d0286 0x33244f089b70ac2) (w 0x23bc06e86871592 0x6c06c803306c2 0xc1c0cf81af0152 0x24d431e892681bb))) (q (q (w 0xcc47aa82031e92 0x1ce414a87111402 0x23c09e84df0e6e 0x37445588430216) (w 0x22341b088ef060e 0x67c0d780a90036 0x30c22285ac81bb 0x200c8448b530092)) (q (w 0x38e411c85610722 0x7940bf81b912ba 0x70c18781851f6e 0x3645968143037e) (w 0x11419882950456 0x23bc1b0803301ba 0x261c5a7419f8036 0x22449285010fba)))) (q (q (q (w 0xf4360803109f6 0x2430985f90bf6 0x67c0b38583144a 0x6e405985611ad6) (w 0x1a5c2f081e502fe 0x6147db81fd0bd2 0x50c0df81c3061e 0xa5411580d9165a)) (q (w 0xcc06e80450662 0x40e400d88ef06c2 0x2cb41988143052a 0xcc06c80dd008a) (w 0xc61b0801b11de 0xc41b086971c7d 0x3c844104033830a 0xd8400d86a31502))) (q (q (w 0x38fc01980310152 0xce0c283610062 0x11647f86f911f1 0x3663fb8a8b09bd) (w 0x29dc17389a31075 0x40d404788271086 0x25c206cc0d901bb 0x4f4510873703a2)) (q (w 0x36600d80dd01b2 0x1ac4328868714a5 0x1cdc39c894f14f6 0x4f430186f304ca) (w 0x22ac41688a71146 0x257406c8e771102 0x2a41b088ef111a 0x226a06cc01b0066)))))) (q (q (q (q (q (w 0x228c53283a70c7e 0x23bc73b88811096 0x6c05480d90066 0x80c38890ae81bb) (w 0x74409e81590e6e 0x67c31f8dbe833f 0x1d9c14a882083cb 0x79441d8859011e)) (q (w 0x364018836101ba 0x6c4ae80a9111a 0x3763db8b1c81b3 0x6d461a8e411639) (w 0xc41b0801b01b2 0x6c06e40d98066 0x79601980a906c2 0x23944288f311345))) (q (q (w 0x7f6470889b11ba 0x2082115c87b0d35 0x2a40188361177e 0x36452d84348473) (w 0x92600d803312ba 0x15141e282831739 0x108c20d8cb90886 0x2fbc31c8399082a)) (q (w 0x1a1c3bf8a1f0ac2 0x28404781fd1c7e 0x296c1b082490112 0x3640188239038a) (w 0x23bc01980a9111a 0xc41b088210036 0xd8441041fd8152 0x92600d88a48473)))) (q (q (q (w 0x242212ec01b12b9 0x18fc0fe42bd81b2 0x275482f89248623 0xb7c4ab8771028a) (w 0x25bc04d886d0c0a 0x2374472819f0352 0xc44798883302da 0x3a0c0f2888d06c2)) (q (w 0x6c47780d90066 0x5b615e825d0152 0x299215ec08f033d 0xaf448c808f001e) (w 0x5b405b81b902e6 0x3a0c0f2888d06c2 0x2a447780d90066 0x284544400f84ba))) (q (q (w 0xc4007888d06c2 0x2142007c25d0152 0x21640cf80a10c7e 0x7f44468361001e) (w 0x6c452825d0152 0xb7444385fe801f 0x38fc5a882950cee 0x7d40ff863d1042)) (q (w 0x1edc0e240b786c2 0x6d4741895d016e 0xcc01880a911de 0x2de124800f0036) (w 0x36fc4ae84df0491 0x6c446800f0c86 0x208414a80a9016e 0x37401880a906c2))))) (q (q (q (q (w 0x2a41b0801b0066 0x443a007c03113f2 0x405c2df84350292 0x18fc39e4031886a) (w 0x20f423581b51a1e 0xce050808f11be 0x2a60a482cf0c1d 0x3f4205bc6f90dd1)) (q (w 0x28ea06cc58f163e 0x5341a589cd08fa 0x3ebc06c88771c02 0x18f442d891303a2) (w 0xa7c4b48ac111fa 0x6140e581e7217a 0xe400d88a50d5a 0x37648e80b71212))) (q (q (w 0x6c45281570c1d 0x4ec63d416d8072 0xa7c0b6413b9406 0x5b601c801b114a) (w 0x15fc31f82931405 0x1cdc38880a8833f 0x6b443b86d101fa 0x242401c801b114a)) (q (w 0x262416f40a9816e 0x18f448981d1074e 0x237c27d88ef0202 0x2a431f8a030276) (w 0x242401c801b114a 0x27d404a40a9816e 0x216c0d98e951406 0x248437589230152)))) (q (q (q (w 0x242401c88bb01ba 0x216a04ac91d016e 0xa540a181b30c1e 0x3c5e38c530276) (w 0x2dc484801b114a 0x2482054c039123a 0x2a449186eb14ce 0x80c01c891d012a)) (q (w 0x27d204ac0b71212 0x1494540837b0522 0x3c02e830714ba 0x1d9a054c01b06c2) (w 0x20f48698033129a 0x6b40da885b10ee 0x22ec00d88a50366 0x1cf437689230152))) (q (q (w 0x2dc48480950c96 0x393209dc0390406 0x3f2448f8a9b0c76 0x22ec00d88a5053e) (w 0x343c01c82030152 0x248c325873d0276 0x2dc48480950dda 0x1ce43888a0105ba)) (q (w 0xcc07e813d0e6e 0x1bb4491801b114a 0xe405b8909012a 0x192c39e830710b6) (w 0x2f2019c039012a 0x24c3d240958a4e 0x2f62228a4f1236 0x23944d887a51231)))))))) (q (q (q (q (q (q (w 0x247c1fe80bd0dd6 0x13146a5846d16d2 0x31b4593844508f2 0xc0c2f0863f0baa) (w 0x192c60f81c50c7a 0xe447784fb0a3a 0x4ee5ed88e6817b 0x6e642286ed107d)) (q (w 0x6c45686ed114d 0x17cc52841e58072 0x107c0bf851f0452 0x2a0434b8e391f6e) (w 0xd840078c5314ba 0xe400d825f14b6 0x229c37988aa82ff 0x21820fac0390036))) (q (q (w 0x29640d988630dd6 0x92401c41fd8072 0x4be097803883ff 0x3e9205bc0b71211) (w 0x8a601c828504fe 0x97645686eb1155 0x1d6c388862d05b9 0x6e412fc08f048e)) (q (w 0x95414a86f704fa 0xe4019830703ca 0xae213ec2290a3a 0xe400d8bc105fe) (w 0xd145a38a768523 0xa4e01c81ad036a 0x3e9c0ec8b470689 0x7dc07280db038a)))) (q (q (q (w 0xdbc14989b5058e 0xcc01c801b0522 0x36e13e822904aa 0x6c58e809513f1) (w 0x29da04ac039001e 0x6cc0da862d10a6 0x95401c81f5012a 0x149451e8490812b)) (q (w 0xb2c04a8bc1060e 0x6c06d800f042e 0x9f411480330072 0x18fc00e4095816e) (w 0x205482040db93fa 0xb1c01c801b0572 0x3c5908b6483b3 0xae415d8a3d03b2))) (q (q (w 0x76616380390036 0x17246bd80a91111 0x2a61828fb71c72 0x23c132876710b9) (w 0x7d453b81f784be 0x6d40d980330152 0x50c56741f58072 0x35bc5e68897113e)) (q (w 0x219c0da882d151a 0x85e01c801b035a 0x36fc42d87671149 0x6d40ec81f50c7e) (w 0xe4c16380b70366 0xa5411e80390036 0x1d9c12e41d9812a 0x6c23681fd011e))))) (q (q (q (q (w 0x6e20fac039036a 0x7d40f381e503ee 0x2dc01c81b3036a 0xa5401980390726) (w 0x24a204ac1d9012a 0x1fdc1328d8f0d1e 0xd40dc862d03b3 0xe40d981ad036a)) (q (w 0x6e201ac1e50a3a 0x14e422c41d983b2 0x10a0facf9f1c9a 0xe472685d50b22) (w 0x246c37689148087 0xc146ac852283ef 0x147414a803903b2 0xc1c05a80be83b3))) (q (q (w 0xd40ec8005000e 0x6fc1ae823519de 0x6c477810b0dee 0x147414a823d0072) (w 0x190c4cf80a103ca 0x19e42fb86c0806b 0x2d62928b6509ee 0x71405a835d1069)) (q (w 0xb2401c801b060a 0x377201ac0350a3a 0xd405ac2b9060a 0x147416480390036) (w 0x2fe1ae86f6806b 0xb2401c801b0572 0x2fe05f803883b3 0x8d40dc81b503e9)))) (q (q (q (w 0x1dbc1be808f037e 0x23bc441810b0e3e 0x3840748b6519d2 0x7440ec80bf19de) (w 0xd42f081f70c92 0xe400d851d03ca 0xb2414a8033047a 0x279430b4035812a)) (q (w 0xdbc5398a77063e 0xe41c68094817f 0xc1402180be8373 0xae431d81c50372) (w 0xd41b0837506e6 0xa5401980390036 0xd604a82c90672 0x25401a838b0071))) (q (q (w 0x72c33280b4806b 0x25416480390036 0x23dc2e94043806a 0x4b458a84cf1242) (w 0x178431f867d176e 0x384074863d0072 0x7141ae8cef0572 0x25416480390036)) (q (w 0x97205ac043006a 0x137a05fc0390036 0x18fc09d80a10c5a 0xa5401c8303017e) (w 0x10e0218035016a 0x22ea05ac57f0ab5 0x2d419c80330646 0x33bc074837501ca)))))) (q (q (q (q (q (w 0xe4021801b06c2 0x18fc0cb41b9812a 0x3a5c01c86d90baa 0x6e431e85e10cfa) (w 0xd8467782b901d2 0xe400d80350086 0xd605b80950592 0xc7c3bc87111b29)) (q (w 0x247a021c1d1053e 0xcc05f80431bd2 0x3742f285e1006a 0x22ec021c3390c96) (w 0x37601c8d27012b 0x1d6c388862d05bd 0x18fc09d80930496 0x254423681d10606))) (q (q (w 0xe404a80dd017e 0x18f448940938066 0x246a049c093012b 0xe044e2863d0086) (w 0x2f42ec40bf8072 0x6fc3cf837d18f6 0x5dc15b40bd816e 0x6c05e81c5061e)) (q (w 0x71206ec0b70072 0x3741838305023e 0xe40da8b13017e 0x2fe05b809308f2) (w 0x37601c81b51625 0xf9c31e83070c41 0x8dc08f89970cc6 0x11e401c81b5038a)))) (q (q (q (w 0x47e05b809301ba 0xe40da83050179 0x2dc04980dd08f2 0x10c4604093823e) (w 0x2fc37583051232 0x24c1af811f0c7a 0x79c38e40438072 0x10c05b80390726)) (q (w 0x10c13f86fa8087 0x1a1448f40438072 0x10e021871c8127 0x70c0df83bd14c1) (w 0xc3a05ec1850036 0xe400d83930366 0x2f9c68a8039030a 0x2a1205fc0391a2a))) (q (q (w 0x2840ac88bb0e62 0x2c7c31e808512ba 0x7400786810906 0xbc459e85610b1a) (w 0xd4019801b0d3e 0x2dc40e84270072 0x18c431781c50086 0x2fe02180b7017e)) (q (w 0x1b8206eccf90085 0x216a08fc04305a2 0x22ea09dc8fd02da 0x2c7c042813b1042) (w 0xe408f857f0b1a 0x18bc3188035047a 0x247c06e80b70086 0x1f043534035817e))))) (q (q (q (q (w 0x2dc0c28d450dbe 0x2fc01a80390086 0xd601c804313b6 0xcc45d80a10645) (w 0xdd41b08339103a 0x85a05fc0430072 0x1d7c516885b0d3a 0xe40d981850496)) (q (w 0x47e34e885a81bb 0x4ee38a863d14e9 0x3f409d863d1171 0x3740ff81d110b6) (w 0x2fc0cf81b30142 0xe419c836106ea 0x10c05b881d0066 0xe41428392817f))) (q (q (w 0x4ec7b380dc8277 0x10c01a80bf03fe 0xcc40e80a1016e 0x1b2448f40358c7a) (w 0x247449a883c8087 0x22f437c88b6817f 0x21e437c887281bb 0x176c33580928277)) (q (w 0x172c44941598906 0x994474416d81fa 0x27d45798201107a 0xd448e80330b22) (w 0x2dc01c830710b6 0x20f40da8936832f 0x216c0cb80fd12aa 0xe405b891d060e)))) (q (q (q (w 0x1cf40ff80350066 0xce01a81a1006a 0xd61a1829b0641 0x1cf205bc9c1123d) (w 0xcc44681978c82 0xc1452e81c48373 0x614019888d04e2 0x3720e5c1b90072)) (q (w 0x2234332816d057e 0x6c0c282750066 0x318c4e0416d8072 0x1f7c39b84830e22) (w 0x15840bf80dd1126 0x247c34b8fb7136e 0x9d409780fd02da 0x614182801b038a))) (q (q (w 0xe4c0dc830705fe 0x2a20b6c0390396 0xe40dc82ff030a 0x11842e588ba8153) (w 0xafc48f83070c5a 0x6b40dc801b0152 0x22340e5839302da 0x5b60ff80390066)) (w 0x1b420e5c0331671 0x18cc45a88550b96 0xe400d889f10e2 0x3b3))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,27202970889757340920266758),(6,76171182081769100989030417),(7,139102583791803),(9,1072094763853616483907611844637),(13,1581239),(14,1094496220117393614),(16,74962256289190918019350625),(19,133603213631566),(20,118761685377159),(23,131954280767535),(24,6862891436135250518038),(25,1056815),(26,11585073224685896048666),(27,1585329197751697487),(28,1572993),(33,8302021238599506788466),(34,1080987070502019162),(35,109960827576454),(37,131956832059439),(38,1035928528602734689),(39,9335174031209676865708),(40,10552519497144875737110),(46,139103321989277),(47,1139534413333717165),(48,7261360160768925175141195976376392),(49,9150620989088540393569),(52,1695927),(58,9298276038911934242894),(60,53199119357152700186869899),(61,986402131270672523),(63,76473413541193956875018385),(65,70374851321870),(66,1013424279059439769),(70,1752057489169498129),(73,124258908258418),(74,1974374),(81,1139531116342124698),(84,9335146999714160058497),(85,62871559003791606865297543),(86,34759827421229969580310534),(87,100953275899579284265820174),(88,1080969473349394479),(89,117659959230615),(90,1139534415481421978),(91,1139547609016713330),(92,1094492921246458006),(93,1139544310683238557),(94,1139543209829310621),(95,1360219038525284394),(100,7564079388915934544008),(107,9150666047629634240600),(108,9187564039927443488925),(109,8966203108843570520262),(110,1080987068354535482),(117,119859250954267),(118,1292603466162069533),(119,65289927079803932852248712),(122,534854175943384603354314457224),(134,599232500292500697545736077446),(135,7932924208295196278922),(137,1010265462251799771552684711965),(139,19193348118),(143,1288113061613723695),(144,12618090910408166268998),(145,12322934001327489499150),(147,133605830647955),(148,70373106745392),(149,9335142475223409205418),(150,8966153565948462940307),(151,123155503915032),(157,1080987066341269532),(158,19193315342),(159,7933036814230610911367),(160,1013420430030217361),(162,224852074258438),(167,123709487816849),(172,97863179329587),(174,707150362641645626),(181,9298280541962477576307),(182,139100838436955),(183,76473450434699150415782092),(184,61149356094497314178053301911675215926),(186,2596428230920333345336762521042961),(187,1085491219952566425),(188,120960977617035),(189,8929174493463661822102),(190,66801232157986431163744398),(191,8855446064512862789761),(192,623997044361407791259945992392),(193,1035949424760234190),(194,139104932995265),(195,1540279456911474758),(197,66496823744058005491163275),(198,932356183070220359),(201,9150666047630171045977),(203,16644432001),(204,157231907782670),(205,19193348110),(206,1558296054712582170),(207,1139543211977171104),(208,16913399937),(220,2031745),(222,222104838832168),(224,9298023790046486437952),(228,503638508511097501598698292581171825311783),(229,1695873),(230,1504246261309030447),(233,31131758528153741401669642),(235,10847144907794660253719),(236,65893320060437823386181722),(239,824254950284402785),(240,35738087776278),(241,8965986917917568270490),(244,8855473083357954695207),(245,55012618834602977764950150),(248,1139544312226996437),(252,4868293345967603203088656224075916),(253,139103322218524),(256,1013428676904624273),(258,235304078811196),(259,626472924476808984062875590812),(272,7464233779847732961745848897241160),(274,136353803935833),(277,67706561197879582339563570),(284,9334921798841399623852),(285,576527279267176528),(290,8929305125891811532982),(292,1581110),(300,1558296054712647754),(311,33851841631294956146851856),(314,1080987068086100022),(315,98967926202513),(323,1585337444088905808),(325,93700606493217123155705906),(326,1396179110094872614),(327,86447346507247450219020379),(331,160950038792278780000107315206),(334,1135043461982617789),(336,66526963794000),(338,837748700830187535),(340,1139544311555612853),(344,8966135553199758074039),(345,544988887400505424),(351,76473745659151227903459503),(353,1932087675817869326),(361,133606837543093),(364,2914833289116559654934),(371,8486322008206566809616),(373,614091104940949280307501441192),(374,62871558931738411075223692),(376,1139544311153041589),(377,515044717463179285298995609736),(378,76170222544830299038818384),(389,126457662332999),(390,136352328237208),(393,1139547609620979900),(395,792375319292005981896594251817),(397,91276150149420264703877134),(398,1585399025061601359),(402,576493191252230170),(407,8929206034605582499975),(420,1540279456911376406),(422,869298093652418713),(424,1540278906820018198),(428,37478951172067865624117276),(433,576511335945879578),(438,1013431426891325585),(440,1540279456911474710),(445,1139547611231650008),(449,12987084355170791555159),(451,175926223011888),(459,36271058496239748084465688),(468,8301976199303757439023),(469,1094480824873951386),(470,8486466157489234174016),(474,1558295504352788506),(475,8302025738900263403673),(476,1040450275608486038),(477,8486488680436113793171),(483,532528),(487,2596448042192571219455787569389608),(489,9150593984536695742522),(491,990912328303599755),(494,1094495120404390089),(497,1504246261309063182),(502,157235464552465),(503,1396172513025007638),(504,3099404326940615180298),(505,8276050093369543095791263295307786),(508,1504246261309030414),(518,118207567044679),(519,1139531665762771132),(526,435806883542358030672054009992),(530,986391134678147211),(534,856757880895007686586643202067),(535,1504246261309063238),(536,1504245711217672206),(537,8707908154457053339695),(538,8590114830),(539,1504317179809054734),(548,1837530776011939919),(558,1585329197751697425),(560,1288131758479073302),(561,1094498968963309715),(564,1499200),(567,139102986346675),(568,132505379938449),(569,100616656707630),(570,1121520013012082833),(573,12765664862997775466555),(576,1080987070167130256),(578,1139531116678127770),(579,75264598469620858474914005),(580,856689267197407851383156326406),(582,1010260020941895359852878356550),(583,7600878292673944543258),(584,7969961829223347151000),(597,599232500292505204447992463560),(599,73148092724472930144239754),(602,990912328638808198),(605,216198623187353617),(606,157244525314074),(608,157233317068817),(614,61151627521332319459810089664795762760),(619,465521976776258930930501771351),(623,30239925387278),(624,68727597850712),(625,157234122432534),(626,70372435574806),(636,576508584750628889),(647,1837521980254421017),(648,100616522227758),(651,990912328974688403),(652,138546586230899),(653,76473598085216232627986592),(655,136903762043084),(663,9335174021314005098704),(664,100949475365900790123339790),(665,136903761952921),(667,62870562857093628412641416),(671,76473708774696118665044120),(676,70376865300568),(677,3539072),(678,3440768),(679,3408000),(684,8117553796212875042955),(693,85770296336475),(694,1139531660124684353),(699,3506304),(708,75264598429083513623601309),(715,9298194926832661831741),(716,108207458002074610195423279),(717,3473536),(719,9335146978822566682758),(720,100957481194278136622710854),(723,563013731606028348),(724,38689205292383034577305622),(725,9334894775044343546003),(726,4722803382616403951638),(727,9335174025712856965339),(728,968374537145081902),(729,1139531114798792861),(730,1288077327485755417),(731,73450766923757856256327884),(732,123624987840968476690931730),(735,8590147606),(736,1504253408134668358),(737,826972057088732343383112613958),(738,70375254458448),(739,66526963761232),(741,1292596318933803030),(742,8043356940669060571186),(744,1932092624492707862),(753,8302016736649281101962),(756,1139547611231699154),(757,8929061901823173116039),(760,108202661326189092844003375),(762,75264635322574959376261330),(766,76472638732920062094139546),(771,136904298438801),(772,70375254491216),(773,11879317569),(779,157233317101585),(781,563016481593196636),(782,1540297598853333017),(783,8855486620552029077654),(785,56825306493165181198278796),(787,13577366650333038387277),(788,37783396483989687744757812),(789,4132561606655254822952),(790,10200997911),(793,981884784526180375),(795,68725987016733),(797,1139544312495481045),(809,96722773211589328304603201),(811,1396199455086567479),(813,12987084341976249262157),(814,9335169527061702992077),(815,175930249584699),(816,65894058065304362475282454),(822,916177787583101432530488442964),(826,1288149352678916110),(833,8486475169637500330190),(840,5111781296717240300404234865836184),(841,968389382498607239),(842,162181455118376),(844,391858252256043022),(845,8264961083725534986290),(846,1288072927828631577),(850,9335169527061702738093),(852,157234122432526),(863,29319734988387194905903110),(867,563016481593065532),(870,981897980947316763),(871,576493741612089370),(872,1288061932712206361),(873,8080516178031825715357),(875,103367400792108542871592982),(877,8120705072),(883,569514684835354494480337461270),(888,1441214007528095791),(894,544997683829080129),(895,213856219643910),(896,13651153631026661179442),(897,216055242899462),(898,9335174029561080512725),(899,213308745809960),(900,34456636623030742931537938),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,3449143),(905,1585335794821455960),(907,3547451),(908,576487143736950822),(909,8302021240245686837393),(911,1121520016233603229),(912,79724190687278),(913,4722803382617142648891),(914,76171477315281166639186055),(915,4722830383871055749134),(916,25993897478173524536410118),(917,614091709883496945490031198354),(919,576514084724908058),(921,3383583),(925,1288149352678916118),(927,14631256091),(928,1139516821147631770),(929,576493741612023834),(930,213310893555784),(931,3187043),(932,990912328437547147),(933,75264487699076176057335889),(935,118210990121095),(936,3186987),(937,1441218405574451217),(939,66196436832925989313568782),(940,1288082823433101326),(942,66528037314607),(944,3547439),(945,113809252556943),(946,3186995),(948,1288077327485820945),(953,3547447),(954,62126769537071),(955,3416379),(957,14020088509751603503133),(958,1135026965348057115),(959,136355885244595),(961,4722884429816101527578),(964,66528037625944),(965,3547457),(966,105562780868657),(967,3099395317538511470598),(968,218258695880776),(969,3318099),(970,222656742391880),(971,224306009833544),(972,1441220604597854256),(973,576524531696025650),(974,175937968144431),(975,1135039612081275049),(977,3383631),(979,3481935),(980,3514703),(984,819740904289173527),(985,157236001693722),(986,186368428949510),(989,316947410253454002462005059606),(990,3514711),(993,86446682568592477694132326),(994,1292583126337929242),(995,1572912),(996,3514715),(997,9335043359741347110937),(998,37480131907821365445066780),(1000,68725987041368),(1002,9298276030114096889970),(1003,7600896313669523464214),(1004,10552519508142810587158),(1005,68725987041360),(1007,414381199000559638),(1010,3449191),(1013,96723363809152957745594416),(1014,1842015679511912458),(1015,4132561611054912176172),(1017,70373106638865),(1018,139104597278781),(1020,1094495120471548054),(1021,8855419053355559501905),(1022,3416435),(1023,3449203),(1025,1008927827197239452),(1026,8302003221998886633617),(1028,1135012671697158205),(1029,62128917250127),(1031,157244525559834),(1032,36573880323514957748928556),(1035,8486466157482254483478),(1036,139103053611165),(1037,986403780940742794),(1038,1974350),(1039,70374851567638),(1040,846779546229653676),(1041,38689869442725882091987023),(1042,157235464757270),(1045,67707889516604967598686304),(1056,10551974502760118951953),(1060,1094498968694907027),(1071,69521536658088626178605256),(1074,68723839295536),(1076,1121520016703488160),(1079,626472924476808984064419119286),(1085,70375254491224),(1088,819750799357165583),(1089,123709286916303),(1090,8855301932278463569979),(1092,76473745663672421663121594),(1096,65894058065325254807388238),(1098,8590467132),(1102,28110587807869520008265734),(1108,8486511163792654278743),(1113,4722830383870988599310),(1119,12483715223),(1137,792320313167213510221227057158),(1141,106114751733806),(1142,9335043406478376927403),(1145,1139534415481405600),(1146,170427993604121),(1152,986394433816969373),(1158,86446461225628508497600559),(1163,5132066197918740406717715165331656),(1170,1585337444088905816),(1173,3383424),(1175,1080969473349263407),(1176,12322934001327489499206),(1177,8154438275511772299406),(1178,1360149213027319825),(1179,9187491979582747443345),(1180,9335137996364538454189),(1181,12987642854858214482017),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,104579684157854059401461838),(1185,12618608822165887901718),(1186,12618036865013211848759),(1187,157236270161942),(1188,86447346669393527331102742),(1189,70370489188366),(1191,3449209),(1193,1008908577555570715),(1196,119311441690777),(1197,4169401058206027399182),(1198,117659959230487),(1199,62871780292669494613074056),(1200,986394433817034909),(1201,123323420685049545634807887),(1202,13872496542763753201752),(1203,1035947773545725979),(1204,1121528813467689120),(1205,7895909108658951888924),(1206,1693489815776788710),(1209,9334894775044209459368),(1210,9187573043827760636039),(1212,1094477526070411414),(1213,41874576557865098696580131602163679366),(1214,4722884447410435317786),(1215,576494291367944217),(1216,1892398),(1217,116562259992721),(1218,123708548259985),(1219,3547423),(1221,11142297321521979711530),(1222,576522881690370096),(1223,15827824379233628250182),(1224,1094478076094898346),(1225,12765664862997775466522),(1226,139104932823221),(1228,102816619585650),(1229,1139531115805499549),(1230,309519165554836406650746077233),(1232,15053119678231719043097),(1234,157236270161934),(1235,1932092074401251350),(1236,1094477525801844870),(1237,238050106335282),(1238,185710652966751841188820770839),(1239,118211527385238),(1241,12322888959833724805134),(1242,102266796662930),(1244,8043694750228364476572),(1245,62267169880960587116134536),(1246,1013430325634900122),(1247,1918668573440794230794),(1249,563012082338488349),(1251,106114416181401),(1252,70374046162970),(1253,6936818045462168944774),(1255,1573053),(1256,1139513522008596634),(1257,106114953085081),(1258,3514721),(1259,1013430876330533017),(1260,1085491219751575712),(1261,139101174472872),(1262,626470808192510343313691885772),(1263,9335169527061703041229),(1265,1751950284638208006),(1267,75264635318065312367788238),(1268,1288079524898250777),(1269,75264635367604908268863694),(1270,1013430327178428573),(1271,1013431426891784399),(1272,972895730502393991),(1273,1139534414675706009),(1274,139103322218696),(1276,12953419929),(1277,1139531116141191322),(1278,1094495120471548102),(1279,1139534415481012378),(1280,3481903),(1281,1139543211977146528),(1282,86445797025779051504599087),(1283,1013430876330262681),(1284,38690090862208706373009430),(1285,176475307655190),(1287,26297162157928486757777430),(1289,12885434428),(1290,3449175),(1291,9335174031209676570792),(1292,132506251927705),(1293,2547999),(1294,626472924403049029917168238768),(1295,1117015860675575895),(1296,8855473062466562695215),(1297,1139516820342284448),(1298,139103053766856),(1299,9150593984536427307062),(1300,1139543211641249949),(1301,3416445),(1302,3514655),(1303,3800421137437027655694),(1304,927841588460568591),(1305,869287097596584081),(1306,869297543829495962),(1307,1139542660073562291),(1308,1859791),(1310,1089987120515678387),(1311,1139547611231699122),(1312,139103321661585),(1313,842273747645841542),(1314,1013430876934512797),(1315,70376328011793),(1316,3416411),(1317,9335142496114465693869),(1318,8966131050699977924753),(1320,1139547611231748312),(1322,355825057190502422),(1323,113648177709826071799431264),(1326,1139547611030061237),(1327,13873054991866326212673),(1328,1139543209829310624),(1329,9335151511563413455051),(1330,396364600662237198),(1332,19194306586),(1333,5608458752491461664792),(1334,138548934615101),(1335,13208413754460270542886),(1336,1008926173768187931),(1338,1035930179346415643),(1340,1139547611231649965),(1341,3481969),(1342,1135030266030686301),(1343,1441222253865197585),(1344,8929070911221921120426),(1345,121510397894811),(1347,8043708263226202521664),(1350,708169711669853796233432752182),(1351,73451135908183874486337751),(1352,12550840474),(1353,9335174031210415136984),(1354,116011027513491),(1355,842270998531358858),(1356,1859759),(1357,11142914363599129722894),(1358,1837521980254511180),(1359,113648177664763679797346358),(1360,7583834159),(1361,76170591763467142023053466),(1362,68725986951197),(1363,8966131051249465434318),(1364,972895731106144394),(1366,576509136654090262),(1367,1139531116342493384),(1368,1117027414004408500),(1369,16106659887),(1370,990912328639144083),(1371,9335169527061367455956),(1372,11585073225236054728730),(1373,4722830402015615115286),(1374,1103514961828012178),(1375,1080987069696835665),(1377,1013430327178813600),(1378,105563317305368),(1379,9297843626821280489496),(1380,1139544860908855483),(1381,1080959577744744497),(1382,1080943079768596527),(1384,8117553796211801292946),(1385,16107700271),(1386,8486470663288824971398),(1387,7969961830324536705174),(1388,1013428127551529110),(1389,1094495120404332698),(1390,75264118786712700137881800),(1391,842270998598590603),(1392,1080977167783157775),(1393,995413729243398294),(1394,3408064),(1395,114912791191690),(1396,100955858448327420332859409),(1397,138548934844507),(1398,123709622509772),(1399,1080983769819512859),(1400,968389382498336903),(1401,136904298930380),(1402,576490992228941846),(1403,121510196502728),(1404,9298280542513307254996),(1405,123709890977992),(1406,1747449987975569480),(1407,1139544862251253969),(1408,12618036865563303231567),(1409,1139544862251253964),(1410,4722884429266077171738),(1411,9187577558973267247304),(1412,15089945594790528114737),(1413,14905261979072161218600),(1414,1013431426354913487),(1415,8302007728900404797600),(1416,23878683279861125979897871),(1419,58337054090517623562469515),(1420,134156727500975),(1421,986401580642582675),(1423,132506252378321),(1424,103366643605651),(1425,1094477526070509718),(1426,123709555318944),(1427,9150598488137598763160),(1428,83022926962826),(1429,136903762042904),(1430,869297544030929050),(1431,1974499),(1432,123709823721632),(1433,9335169527061367455961),(1434,1017933926738837618),(1435,9150422813659485626426),(1436,1695790),(1437,133605831188693),(1438,1139544861244612796),(1440,118211594494102),(1441,819734300642893839),(1442,8154384215269987958920),(1444,1139534414742790297),(1445,1288082823701569558),(1446,120410617782426),(1447,157236001456153),(1448,9335169527061635629228),(1450,123709622419609),(1451,1117005966950203407),(1452,869298094189404320),(1453,1504245711217672239),(1454,66194370797589734380724246),(1455,563003285842837578),(1456,27506161805062804009533446),(1457,1855551774074085405),(1458,1121520016703504534),(1459,139104597278893),(1460,990912328639299788),(1461,1121520015696437393),(1462,175930249584669),(1463,563016480385097815),(1464,8855450584058294812829),(1465,8929210537655118545042),(1466,1139543762806513837),(1470,9187455941986816770182),(1472,1040449725517127830),(1474,4722803380417380696086),(1475,396364600662482970),(1476,1585333595798102089),(1477,3506368),(1478,1103514964244193426),(1480,226507516026928),(1481,487334531986583714675317283691045404925994),(1482,9298239982621621100591),(1483,2351296),(1484,118761685926023),(1485,8855473096552094556231),(1486,62870636635062723996123271),(1487,5756032738067560767504),(1488,8486475169637500305608),(1489,70374851567630),(1490,75264635363109005894017224),(1491,1121520017039089872),(1492,1288079527045947421),(1493,130307229155533),(1494,1035927976699158551),(1495,1139547611030102197),(1497,4722929486155488092219),(1498,1288079524361379857),(1499,9298276039463033012434),(1500,8855365002463449587776),(1501,986403780672577675),(1502,170430141227058),(1505,1842129483595890698),(1506,869297544366366874),(1507,1139516821147631786),(1508,100949475365906288218857546),(1509,1040450275608510671),(1510,157235464585233),(1511,1585320401054597185),(1512,133605831123122),(1513,8855274878243026100282),(1514,1842040971433844776),(1515,1139547611231117459),(1516,103371644007166285533864018),(1519,9003105606939157643476),(1520,1085491220019650705),(1521,123708816728209),(1522,8966103982366392066137),(1524,1013430325232271517),(1529,175934746394672),(1530,12322888959833657655343),(1533,9187573047126564462797),(1534,1139547610761625714),(1536,1040449725516931207),(1539,1288077326143430681),(1540,136902151143596),(1541,16711688364),(1544,1139544860908806301),(1549,7707632599820903830486333428211784),(1553,132506184319054),(1554,9335174029560409325768),(1557,1558314196654506013),(1561,8929206035155875692742),(1563,1139544311555875029),(1568,130305953980587),(1576,9334894772295564476554),(1577,1139516821147566234),(1581,1089975025887764626),(1582,8929066404872709161106),(1585,170436315242518),(1588,118207768879242),(1589,8929215044004330766538),(1590,1085491220020101280),(1597,1085491220020125856),(1598,1089990971021205705),(1599,8929264583050610270409),(1600,118761684885527),(1601,120960977158219),(1603,73148129640483477639512268),(1606,121510733349021),(1608,1139544862318362829),(1610,1540294300318351379),(1612,9298280542513307295960),(1618,3320756248072293531654),(1619,6937411063155531667585166083743820),(1625,139100905865373),(1626,8892393620597372199057),(1629,9335174031209609765079),(1633,986403230916870298),(1638,76473745663681217957617864),(1640,1121530462131069129),(1641,9335174027361318961352),(1645,8929206035155875651785),(1649,157236001693710),(1650,9334921798840191492241),(1652,1121529913046376658),(1654,1288079527045980215),(1656,1094477525197996179),(1658,1139516819335487633),(1661,76473708765688919074701484),(1664,12618090910408166268950),(1669,8966104026902922125513),(1670,9335174031760506552529),(1677,1121520016837714127),(1685,57128644878783260614418486),(1686,1013428126947156118),(1690,224854087524358),(1691,175930249584693),(1692,1747432393037717551),(1693,222657211752454),(1694,123709890822301),(1695,1441222253865295925),(1696,1819489987075645487),(1697,102816485294234),(1701,133605831155925),(1703,981904030141407378),(1705,120960977551507),(1706,8855450582408893153424),(1707,1013430876330533009),(1711,1094478076094660755),(1712,28723388481),(1715,1121529913046163637),(1718,544755278406032920444406988938),(1720,1139531116342476954),(1723,9298023808193931911324),(1724,8966135548799832473746),(1728,1094498968963571893),(1729,73450582456316567458594962),(1730,8929066404873044705419),(1732,73147133372170714242826386),(1733,1040449725651321031),(1734,599232499111764944048062873734),(1738,1396179110363324454),(1743,13651396827605965365330),(1746,47832447205390),(1749,8486511180284925698087),(1751,1013428677307007133),(1754,9187491979584358441120),(1756,1049465171377447046),(1757,1035947225669755014),(1759,113259361722383),(1762,70374046162966),(1764,968374537145409671),(1765,927843788289327131),(1766,1080966175620202523),(1767,123705595469969),(1770,175929444278319),(1771,927847080649941007),(1772,164378196393990),(1773,990912328639283375),(1776,6936818041062713081990),(1777,133055739748507),(1778,9335169527061367193780),(1779,824256598612434990),(1781,8080646800015084404883),(1786,995415378779332754),(1787,1139544858761191562),(1788,1139527816330961034),(1790,136901278662809),(1793,102815948431406),(1796,9150566928848098377817),(1799,9187573047676051800214),(1800,131957301805227),(1803,6715407572583371096198),(1806,1441220608355999797),(1815,4722803382067185033238),(1816,76170628652458287555674268),(1818,98967926169768),(1823,1139544862250991788),(1828,7969961829223346929810),(1829,6494042137350181625991),(1830,123709286916241),(1831,963872585039691799),(1832,1139540462124204220),(1834,1139531114798727325),(1837,74962293209714411527602344),(1838,1139547610761617589),(1842,1085491220020134100),(1843,1139544861982597307),(1848,37481017459626041728663592),(1855,4722776353871411855374),(1856,1080981022584717456),(1857,1117015867252736089),(1860,8597218685024632193230),(1861,123159664853081),(1865,123153423212631),(1870,8855364996965891448886),(1871,837769596718465051),(1872,1013430323420307610),(1873,8302025744398761451680),(1874,1013428127618662560),(1876,1950129011758063633),(1878,1013431426891849943),(1883,102265051635847),(1885,9298167937122211668057),(1890,1974318),(1891,69521204589668203077222534),(1892,16711606444),(1895,74961702814824861019668632),(1900,136354877808745),(1904,1085497266528452713),(1909,9298276039463032807607),(1910,1139543211641364653),(1911,1139540463198101692),(1916,842273747646120104),(1922,1099011914909573335),(1923,1094495120471548039),(1924,1841985993033531402),(1925,990912328102273181),(1928,279803768429039432424491483185),(1931,103367622207080622914215958),(1938,1396179110363324438),(1942,1094495120404078731),(1944,8486430115490425069607),(1947,10469466139),(1952,11437499296285878313007),(1955,9664061455),(1956,9150620988537844391975),(1957,1094495120403939478),(1958,1094502817254269129),(1966,968358042658816138),(1967,1008919572671488015),(1973,1080969475564880044),(1975,1013431426757140633),(1976,16711516313),(1985,1824024376048820300),(1990,2176950012070290743302),(1992,1013428677307007121),(1993,1013428674152865937),(1994,9150548933144977547322),(1996,8966135553199758000274),(1997,792729753094307879),(2000,213858702778378),(2004,1013430876934668495),(2006,1819479541178261514),(2007,1121528813467697312),(2010,123709823328401),(2011,1139547611231649980),(2014,1693419988130340967),(2017,1396146124410445865),(2018,767614100285683728870908674075),(2019,1121520017106231513),(2023,1121520016233693344),(2024,1121520016233332893),(2025,459421591307386920),(2026,222654258888719),(2027,950361788171845811),(2030,2029376059480614297610),(2034,1288079526509109295),(2040,157242377297946),(2041,235857458683918),(2042,238052857880624),(2044,76169411027718040785748122),(2047,12214525975),(2050,1441222253865148433),(2051,47832447205402),(2054,842267148361449518),(2055,13824811023),(2056,27203745788116975902408719),(2058,2140020494574620327942),(2062,106114953125934),(2069,139104933027954),(2070,76473745663672971553325268),(2073,9335174031209408135340),(2075,9335137985368885264541),(2077,1121501870599700534),(2078,27505460707176517778759686),(2091,25390246441301327309316143),(2095,1837521980522823709),(2097,15089729419808250069021),(2098,14315218390085811142728),(2100,138542827675707),(2108,19647221518752543628550150),(2109,981902378725490711),(2111,238050106335270),(2113,10469728283),(2116,119857237680263),(2118,37782510950181813489213480),(2127,8154420235271450837128),(2129,131947905556559),(2130,131955220553809),(2133,138553095626845),(2136,11438017216840095686703),(2147,931005871798895159291025457210),(2158,927843781712404495),(2164,837755302261776400),(2172,869297544030847121),(2180,1117012566838542363),(2184,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x474014802b04a5 0x321c6ed89af094a 0x18d411685cf073e 0x2cf418986e30d7a) (w 0xafc48f81d90afe 0x6c51182710152 0x1740dc830702da 0xe4019888d0396)) (q (w 0x6145d78305038a 0x2c62014c0390372 0x247c16e8697052a 0x1b4439b85cb0e22) (w 0xc1c09780fd01ba 0xa413a8033111a 0xe400d81b9030a 0x2234106817e8057))) (q (q (w 0x120c6ed405d8066 0x3c943b687fd0ce2 0x247c3438635053e 0x162c53c86e10dc6) (w 0x17406e802b0276 0x288c183812f01fa 0x9d40228baf038a 0xc1400d816d0052)) (q (w 0x6e40c28033111a 0x24429840298072 0xe44ed80288057 0x22340cb8039060a) (w 0xcc76240298066 0x247a014c0290342 0x4b448f403399e2 0x234444281288073)))) (q (q (q (w 0x3ed2022c029117a 0x149c7c8871b003a 0x2a601489c880bb 0x123a052c0a51119) (w 0xa44c640dd8052 0x4be01487d6825b 0x15da09dc0291b89 0xd0444a416d8052)) (q (w 0xa40ba417f8052 0x65e76c891c82eb 0x15620d0c1510859 0x2bd20dcc3fb191a) (w 0xa4582829f0486 0x766251891e8397 0x247a0f2c2ad123d 0x19f448f41e78cfe))) (q (q (w 0x7de340891e83eb 0x247a0fec6650d4d 0x19ec48f41ff9352 0x85e0148388841b) (w 0x12c2114c6650575 0xa449242378cca 0x97601486b48487 0x1ac212fc0290d6d)) (q (w 0xa435942758052 0xa1624d891e84fb 0x12ca148c49f123d 0x12a448f42938cca) (w 0xab6253891e8537 0x193a15bc679123d 0xa436542b98052 0xa1e01482868577))))) (q (q (q (q (w 0xe1215ac2b5123d 0xa432a42bd8052 0xb2e0148434857f 0x2ac2167cadb123d) (w 0xa42d443118cca 0xc7e3328af88627 0x247a191c02910f5 0xa42724343976e)) (q (w 0xd2e591891e868b 0x2e121b7c02909f1 0x199455b43758052 0xe1631d891e86fb) (w 0x30ca1c4cbfb123d 0x30dc48f438b8cca 0xef6014892a8723 0x152a1dfc0290a91))) (q (q (w 0xa42a643c18052 0xfa6014854e87cf 0xc921fec0290b35 0x2cec48f43258052) (w 0x108e5e8891e882b 0x16fa0f8c1f1123d 0x199463f442d8052 0x10f64fe891e886b)) (q (w 0x247a226c665190d 0x199463544599976 0x11f63328c7c88db 0x247a247cccd123d) (w 0x199466d449597be 0x127e01488228937 0x247a251c6651665 0x342c48f44a79a96)))) (q (q (q (w 0x12c60148d3e8953 0x3632259cd83123d 0x360448f44cf8cca 0x13e601485c489cb) (w 0x3622280cd67123d 0x19946c245078cca 0x148e3328c988a3b 0x378a298ce0f123d)) (q (w 0x357c48f45458cca 0x152e51f891e8a93 0x247a2a6cb19123d 0x3c1448f454f9e0e) (w 0x15de01486088ab3 0x1a922c6c0290b59 0x264448f458f8cca 0x166e3328de48b23))) (q (q (w 0x247a2d4c66519f5 0x3cb448f45ad9af2 0x171601486ce8b7f 0x247a1eec3dd123d) (w 0xa473f45c99e96 0x176e7a6891e8b97 0x247a094c0290251 0xaa448f45f39f6e)) (q (w 0x17de7cc891e8553 0x1c8a2fcc0290e31 0xa471745fb8052 0x18160148a7e8bff) (w 0x306a304c0290e4d 0xa4397460f8052 0x186601487428c27 0x1eea310c0292009)))))) (q (q (q (q (q (w 0xa486346358052 0x193e01487828c77 0x1fca328c66516e9 0x121c48f46558052) (w 0x860148020890f 0x812231c463123d 0xa440f42058052 0x1976332865c8cb3)) (q (w 0xcba0bdc66502f5 0x1994086432f8cca 0x19ae775891e821b 0x247a031c02900c5) (w 0x7448f4127824e 0x19de01488b2803b 0x247a33cc66518b5 0xa41b145b78b6e))) (q (q (w 0x1986014866086c7 0x1d20c0c6650301 0x19944ef40758cca 0x196e014865a8cf7) (w 0x25f233ec0291fe9 0x1994257467f8052 0x1a0633289dc895f 0x12aa342c6651501)) (q (w 0x40b448f44ab8cca 0x17a62f4891e8d1f 0x2af234bca51123d 0x293448f469f8cca) (w 0x1a960148b048d47 0x20a353c0291575 0xa450440838052 0xb4e169891e8d63)))) (q (q (q (w 0x2d721c1c0290705 0x199412246b38052 0x1ad6014894a848b 0x2eca35bc0291559) (w 0x9c48f46bb8052 0x4e0148012804f 0x247a17ac02905e9 0x199462e46c992f2)) (q (w 0x146e332851a8d97 0x1e6a367c975123d 0x19945c646d18052 0x4ae332812a8db3) (w 0x2dca374cce9123d 0x29e448f46eb8cca 0x13e027891e8ddb 0x247a377cbd7123d))) (q (q (w 0x40cc48f459f8b3e 0x1bd60148b928de7 0x247a178c2f1123d 0x78c48f46f7942e) (w 0x1be6014889483c7 0x1a6a37dc029148d 0xa45d1469b8052 0x1c6601489628e2b)) (q (w 0x247a38dc0291121 0xa4089471d97ca 0x1c8e014882a8227 0x3b2393c849123d) (w 0xa426b40ed8052 0x1cb60148bf289af 0x247a305c0290c15 0x2ec48f472f90de))))) (q (q (q (q (w 0xeae1d5891e8177 0x1732395c72b123d 0xa44d045cd8052 0x17ae33285ea8e63) (w 0x247a1bdc37b123d 0x2e448f47378ff2 0x1ce60148ea88173 0x194a39ec02911c5)) (q (w 0x199451e46538052 0x1c96392891e8e87 0x247a103c207123d 0xa44bf42b18562) (w 0x1d5e01487568eb7 0xf3a3afc6651495 0xa411d43cf8052 0x1d9e547891e8477))) (q (q (w 0x247a3b5ca93123d 0x222448f476d954e 0x16262c4891e8edf 0x8aa332c66516a1) (w 0xa4018422b8052 0xc606d891e8053 0x3ed202ec05d123d 0x221445e40db86da)) (q (w 0x1dc66aa823686db 0x24423bcc5771211 0x15246f04783a222 0x1e6e2bb89108a93) (w 0x9f23d2c1d91035 0x4a446747ab8d12 0x1ee60d9862c8f6f 0xd123ddc45b1e21)))) (q (q (q (w 0x131423647c1853e 0x28541f3446d8aae 0x264a3ebcd010aaf 0x1bfc0aa819b00ae) (w 0x171c19183cb15fa 0x28b43eb81050212 0x7d22e3c16d0f92 0x6ac7c947f38906)) (q (w 0x1fe60a1842c8fef 0x20060d68ea31489 0x34f42c984651d49 0xf02232c1ad1002) (w 0x1e8c5744593930e 0x346c6d748018e66 0x7238fc1ad0e3e 0x106c371480d8b02))) (q (q (w 0x78a20dc36b1692 0x1b142bb41e386be 0xe1c31090628d8b 0x21f44698843153a) (w 0xef419187810a0a 0x1b7c3438a1e8c43 0x15fc2b08631045e 0x111477085ee902b)) (q (w 0xe9c1f382b30fca 0x190444681d10ac2 0x242446f89130c62 0x205431f863d1242) (w 0x85a159c57f11de 0x95437385ef9416 0x18fc3208295111a 0x18f407b89390cc6))))))) (q (q (q (q (q (q (w 0x2b8c2ed83dd166a 0x289459782b303b2 0xace2c3863105aa 0xf762d681270ab5) (w 0x16b64778e93077d 0xefc2d684fb1cc9 0x2cbc1ee81d91242 0x3bb45b3868703e2)) (q (w 0x7c631882b305aa 0x1e2c159c2bd119d 0x343433143dd8782 0x161c1178cd30c2a) (w 0x7c4376902b17fa 0x194c41841f18c62 0x198c1408e350462 0x70c2bb844508a2))) (q (q (w 0xf043c58615037e 0x18c430586628b5b 0x181444645db8c2a 0x176c23888390c82) (w 0x160c40e85ad1196 0x18c42b0857f144a 0x7c432883c10f16 0x11de23b8cb48b07)) (q (w 0x19c40a184831ae1 0x185445d829f0c9e 0x2d9c1f387ff0d0e 0x3bb431886e30672) (w 0xe1a302c1f10b06 0x190444688cf0866 0x1a841e0878b0c0a 0x160c3718b670672)))) (q (q (q (w 0x160e0f886510c62 0x42c4302c6f9115d 0x190444683c10ee6 0x163c1b483390ca2) (w 0x7c631e81f10b06 0x166a2c1c3790b1d 0x11da328c1c306d2 0x165437146538c2a)) (q (w 0x232a373c3790c62 0x61431885db0b5a 0x15843738819103a 0x15843bc45ad9452) (w 0x28a437385ad088a 0x18222c1c5830b5b 0xebc01845db811e 0xe0c27d88ef003a))) (q (q (w 0x2ec46590370646 0x15842ca83bd0fa6 0xde431885830dc6 0xa1c484403183e2) (w 0x182c3008663088a 0x253c3e9803104fa 0x16542b083e7077a 0xde436f86870dc6)) (q (w 0x742cc40318c62 0x2ee31f847711ca 0x2f42d680311241 0x200c7288e5a8063) (w 0x70c371830f0366 0x9fc0c28631037e 0x7c416a837314c2 0x188446540bd8062))))) (q (q (q (q (w 0x245c7444185878e 0x17e421986150d72 0x4ac26b820311de 0x22340e8881d084e) (w 0x19042b086870d42 0x23f41b486e30dbe 0x7c431882d51176 0x1812095c0bd119e)) (q (w 0x18c42c786510672 0xdcc095891286e7 0x53447e412b817a 0xf0438b833f1572) (w 0x2f446781f10256 0x4ae31e803110ee 0x210a0a6c0bd07b9 0x234c48c80bb0caa))) (q (q (w 0x233a05dc3e70fca 0x9f430086630c16 0x7c41f3894f0176 0x18f4320888d0d0e) (w 0x1b7c2698b1f13ea 0x53419c8bfd0dc6 0x2ee05e812b0c62 0x18fc00e818511dd)) (q (w 0x106472d82550502 0x2ec401859d0806 0x1b7c5fe856109a6 0x4ac0a683390dc6) (w 0x18c40f88031017a 0x427a018c1bf0432 0x52c0544047808e 0xb740eb82da8177)))) (q (q (q (w 0x4ae0e586b4817b 0x2cd409380e10b91 0x1af418841278966 0x5361f5842e8297) (w 0x17aa0c2c4450571 0x1eec2bb41d78236 0xc4608d832e8503 0x27b2197c2650bb5)) (q (w 0x260c22143738356 0x23c1654379814e 0x10660ab87c48807 0x251a213c4031079) (w 0x5f42e744198832 0x10ce4d3816c82fb 0x17620c5c1a30315 0x14223bc46b0362))) (q (q (w 0x134e44684b38b26 0x330a26bcacb070d 0x70c11445838ff2 0x163e3658a97042a) (w 0x24b2260c4c11079 0x14146d545999d76 0x27e47b545ad9e92 0x31e06080c70462)) (q (w 0x31c21c84670b05 0x9400f80b301ee 0x18fc32380e3024a 0x8d406140c780d2) (w 0x2cc09c80c68463 0x99425d40c780d2 0x229441e891303a2 0x3dc4468235923a)))))) (q (q (q (q (q (w 0x1a432186470c7e 0x1cb2063c0c704cb 0xef44eb83a90f02 0x223420084430902) (w 0xc059839d0c8e 0x1a40928025005a 0x38c06384ad1bea 0x16b4170402d8c7e)) (q (w 0x1ef43b98371144e 0x108c0b683c1052a 0x190c583888d0bc2 0x18fc1cd88ef0c8e) (w 0xa4c264802d08ee 0x31c6a78df5095a 0x38c24180f70166 0x38c594402d80d2))) (q (q (w 0x260c260888c8167 0x28b405984430c8e 0x13b424c80f702da 0xcbc41e40b3805a) (w 0x22343218234818f 0x18fc05983790c8e 0x1264276806901ee 0x3c9445d40b3805a)) (q (w 0x22943b986470b1e 0x155407180f70782 0x76403480b307f6 0x106444b40b3805a) (w 0x62c39d4293913e 0x72c45d43a980a2 0xea40a18199114a 0x191c446816d145a)))) (q (q (q (w 0x38c07b8003023a 0x13b41c584c70996 0x1a401680b309d2 0x13e43ed8e088333) (w 0x1c8c5818b070efa 0x110c31f8445085a 0x2407b8025022a 0x1b6424d81990802)) (q (w 0xe2c263839d01c6 0x190c05984e909da 0x163a0ccc069005a 0x3dc323842d0286) (w 0x72e0cc806901c6 0x10b40a180710d95 0xa1c5818a7c88cf 0x119c221863f088a))) (q (q (w 0x10b41de87d314e2 0x20f2233c2cb0112 0x50c04784670316 0x474446842d0596) (w 0x6640e580030c8e 0x1b641ce84cb098e 0x1a407180f70716 0xb405984ed09d2)) (q (w 0x23c17382de8333 0x190c323888d1102 0x72e1e082cb0ee6 0x47407b815f0316) (w 0x62e07180690006 0x119e15b8b031aed 0x6bc233806f066d 0x26e402080c10186))))) (q (q (q (q (w 0xfdc0388065073e 0x72c4c180a706f2 0x2cc07b818b0083 0x13b40cc82850c7e) (w 0x1a4001811d005a 0x18fc020406f81c6 0x260c4af4041850a 0x4c409980410396)) (q (w 0x2cc27680f700de 0x4740168199050a 0x10607180690006 0x1dc0d182ed15ed) (w 0x72c4c180a706f2 0xde40e5406f850a 0x104037859d07ee 0x66414280b301ee))) (q (q (w 0xc08e802d09da 0x22ea020c0e300d2 0x120c2b088fd0fbe 0x4c4099895e80df) (w 0x191c44683a900a2 0x10b4516814301d6 0x134a028c0f702da 0x1bc02889830c8e)) (q (w 0xa1405980f70082 0xc08e802d0332 0xb7a020c0e300d2 0x34ac19a405183a2) (w 0x227c450829304b2 0x1f243b9814300a2 0x120c0b683c1085a 0xce41c787b680df)))) (q (q (q (w 0x45a060c255066a 0x22e406081430f8a 0x30c03788fb0832 0x100444684170192) (w 0x4fc323853707d6 0x120c07b801f004a 0x10432180b300d2 0x66414282651306)) (q (w 0x1040718009005a 0x1264441817c804b 0x1be2f184428083 0x1bc23584271119) (w 0x3dc3238b290082 0xb427684e901c6 0x2c342eb4041804a 0x175a037c1b313ae))) (q (q (w 0x104001811d0272 0x13a401280e300d2 0x4e42e940b3805a 0x13a40598883098e) (w 0xc08e8025005a 0x9607180690082 0xb6219818d0ef1 0x8bc3118143022d)) (q (w 0x4cc01f8a3303f2 0x39240d1895f018a 0x10ec22080f700ee 0x13bc004816d145a) (w 0x8d40128b990c8e 0x2f2c07b8647111a 0x14ac277403f804a 0x7da020c1b9075e)))))))) (q (q (q (q (q (q (q (w 0x135407886ab136a 0xfa059c18f0312 0xc092863f0036 0xd7c259403f8036) (w 0x10444681a50312 0x57c259407d80fa 0x14841fb837900fa 0xfc275813712b2)) (q (w 0x94323888d0082 0xc08e812501ee 0x94c446403f8036 0x1f611b801c8083) (w 0x4740d28b1713f1 0x47409a801b0006 0x1ad2060c01b0006 0x326060814301ee))) (q (q (w 0x6c0f5827113f1 0x36fc06440e38006 0xfc18180e3111a 0x474060806700da) (w 0xc0c519801b0006 0xfe00d8003023a 0x9fc17540679eba 0x6b459240c18732)) (q (w 0x3543da84968193 0xe9c3538433096e 0xb2c2168053013a 0xdc424180b681c7) (w 0x5b41a287bd052a 0x178459a40f18202 0x4c62b0837a824b 0x139c6dd413389f6)))) (q (q (q (w 0x2f2c01283b8826b 0xdec648851e826f 0x286423f413fa056 0x29044f9841b0baa) (w 0x2da20bec5951662 0x20241ee41898b4a 0x25c0aa819a8317 0x63e07c8f08831b)) (q (w 0x2e9a0ccc1510fd9 0x7409f41b99c9a 0xce437c8468827f 0x235a0f5c5910397) (w 0x392a0fbc851169e 0x2f3441d41f984e6 0x96c387422f91ba 0x60c2ad426584ae))) (q (q (w 0x354c0b441838932 0xf9417942738aba 0xa4e237822884ff 0x1fea175c4a70d1d) (w 0xbb619184f90ad2 0x1bfa179caa111c1 0x3e8204cc09f0132 0x92c04fc0a900b2)) (q (w 0x33c1608d390132 0x249c16f82db0db6 0xbcc55088a703d2 0xff450083e70e22) (w 0x66a04cc3811426 0x3e847ea824b00b2 0x33c1608d391a82 0x2804516828b05be))))) (q (q (q (q (w 0x5b450986db0e22 0x8f40f483e707fa 0x7a61c08927114e 0xf041e3824120fd) (w 0xdf2145c10b0596 0xda419a42c19882 0x14c2e0878e871f 0x2d842e58259076a)) (q (w 0x966245850909fe 0x1be21d4c10b01c5 0x3e8457e43b5867e 0xc8c516844b031a) (w 0x45a1dcc16d09f2 0x2e2a1f2c2dd1436 0x1be20e6c1cd0f52 0x1aa21fbc8d106da))) (q (q (w 0x11430c8a2d047e 0xdb443c88bd02da 0x3960728124808b 0x13e2092c7e90c19) (w 0x275a11fc6b70856 0x275410244018b02 0x10bc2a18b00840b 0x2e6c0b687a90f7a)) (q (w 0x281a20bc8e1122a 0x10660d38daf1ede 0x117a20dc6551119 0x3e843d6818d0116) (w 0x109e2b18afd0f22 0x52a21dc11109e5 0x1c01f414b85a2 0x1f603e8df4807f)))) (q (q (q (w 0x141a060c1bf0181 0x6c54642d18036 0x81e00d820688cf 0x1a4206cc0d91f5d) (w 0xc54330446f8036 0x26e04d870c88ef 0xe1a240c6551051 0x1d840cd831b8636)) (q (w 0x2e2c1e08a2d0f16 0x126e17781c4892f 0x129e04480a71535 0x2bea256c92f0f8d) (w 0x178409344b395b2 0x22940858432896f 0xfec2bd855c8977 0x12cc25d88ee8983))) (q (q (w 0x157c2ae8483004a 0x130444184430742 0x20b225dc06907f6 0x130645388a108ba) (w 0x223422e80c7120d 0x31e0b689d50982 0x20f4063841b11a1 0xfec321855d0ac2)) (q (w 0x31e32384bb00d2 0x248c467865f1175 0x31e31f80c688bb 0x1ec41e800d1175) (w 0x111422183af0bfa 0x131c323888d0ef2 0x15842af80070dd6 0x361fd863f0aba)))))) (q (q (q (q (q (w 0x1b2c10180bf1119 0x1c1e08761001a 0x36034863f0c8e 0xb205fcdbb1265) (w 0x5b44ea84c10216 0x18fc00681d911de 0x1a42ae85610906 0x10ca006c3fb0abe)) (q (w 0x23bc1d0802d92ba 0x15f42598443010a 0x120c012800d13de 0x1a41fd855f0aba) (w 0xfec2af400d818e 0x1240d7818a810b 0x6fc11380c5168a 0x2a8c21080730426))) (q (q (w 0x1d246468a251986 0x191c00683fb0006 0xfec57d855c8093 0x7a4536877480e7) (w 0x246c37a879a818f 0x1b1c490418b915a 0xf043b0818b03d3 0x249a0c5c3e70fca)) (q (w 0x62e0c589290d8e 0x22942bb86f5127d 0xa5434d891d0456 0x27e40c583390666) (w 0x83c10180c7119e 0x1d842b080070d96 0x6041f387e50782 0x190c5128443026a)))) (q (q (q (w 0x1242ae807b1986 0xfec001808500e6 0x191c31f888d00d2 0xde41d786ea8093) (w 0xfec00380490736 0x257c5514049801a 0x260c2ae80bf1f22 0xc1e283db0732)) (q (w 0xa441bc8643059e 0xfec00680490abe 0x23bc0d1802c80e7 0x16944c2802c80f7) (w 0x23bc241807300f6 0xe641d0855d00d2 0x190c1678003078a 0x1242af829106f2))) (q (q (w 0x61a016c3fb001a 0x5b408587bd144e 0xe8447784830866 0x15742bf82cf0abe) (w 0xde46dc802d0d2e 0x15743218291017e 0x3402482cf0abe 0x3603483fb0006)) (q (w 0x2234016cfff0469 0x191c034863f11de 0x1260068643014e 0x1242af80250965) (w 0x36aa024c3fb0e92 0x13dc27d84a70646 0xf043b0863f0882 0x1a42ae85610c86))))) (q (q (q (q (w 0x1240068647111a 0xfec2af802507f6 0x1ce7f9816c8093 0xb203dc6991149) (w 0x23bc00680a70c7e 0x191c44680690092 0x185c41e400d8c86 0xb6446816d145a)) (q (w 0x1264778fff0859 0x59c2f08143024e 0x2292042c069001a 0x3d0445d40a780d2) (w 0xf043b980a71226 0x59c323888d010a 0x42c216400d801a 0x36321800c810b))) (q (q (w 0x170428184fd0f99 0xff43d38577179e 0x156a053c3bd0fa6 0x1c9c09340bf83b2) (w 0x1e242068a6e818f 0x17841068c00826b 0x5b433485d08303 0x40608083bf068a)) (q (w 0x62e1e584091139 0x2334468802b1061 0x83e32c8902841b 0x84e45885b51099) (w 0x1b5c1d38c952021 0x1166e68044844f 0x259458086870fe5 0x8d622787568457)))) (q (q (q (w 0x5b21bcc3550df1 0x15b2161c3a70586 0x1c3439843c58ac2 0xb2c0cc842c87f7) (w 0x28b40c68731031e 0x101c2bb419982da 0x5b43d4844707c6 0x10b404e89e28843)) (q (w 0x28b40c6818f0596 0x274244418f82da 0x55c45744418336 0x109c22044899192) (w 0x2bf2213c42d0336 0xf8c00a83cd0dfe 0x6340a88547085e 0x251c04e872887c7))) (q (q (w 0xee2217c18d134a 0x28b40c68fa120ca 0x113c213444182da 0x1f2451684470896) (w 0x7bc137442782da 0x1b6c16d833b067a 0x3f409d44a7857a 0x12ee144846e8967)) (q (w 0x130646084e11185 0x1b1a265c47d1a79 0xfc00444d38ad6 0x1dc403384f489ab) (w 0x20341ea83e101de 0x175c2328a191a7a 0x19e29385d30b02 0x174c3b6806f161d))))))) (q (q (q (q (q (q (w 0x271a037c5270bae 0x437435a40efa1f2 0x3bc07589810256 0x217c06d805d0606) (w 0x174c40280f71f22 0x3be0a085270bae 0xb7a095c3570d8d 0x5060e8813501ee)) (q (w 0xd0a1abc11109a9 0x2d041cf43438bc2 0x174c265801c89ab 0x8da265caed1b5e) (w 0x9427740e781ce 0x132e2658ea4804b 0x88415c86c504f9 0x244c49081970a26))) (q (q (w 0xd8a15cc4bf123a 0xd5a1b1c42d1902 0x8221abc4f31732 0x1c2c38387551f86) (w 0xd402a83471f42 0x41c08186a50c9e 0xa7c5a586a90292 0x3f0c0a08fd2806b)) (q (w 0x2984511891d111a 0x714491868d0432 0xbf438086d10ce6 0x6941ab84830606) (w 0x22ec14f803510ee 0x1dcc4c3801b114a 0xc1c49083c10e2e 0xf9c3f283e90ffa)))) (q (q (q (w 0x27e42a28b2c806b 0x248c3438ac9069a 0xfa43fe87010da2 0x2f1a0a0c48306be) (w 0xfc2104c35f069a 0x88c3f7805b006e 0xd8c289850d0816 0x1f6c2d382bb16be)) (q (w 0x248c85586890fa2 0xa544b088fd0412 0x24841ab84830282 0xef440987d3060e) (w 0x18a413e4141806a 0x15d4289850d0c1e 0x1a2431b8aa50ef6 0x8261de8813100e))) (q (q (w 0x37dc6fc82fd03f9 0xd845e3874100da 0xa5414c82091246 0xc1c490801b114a) (w 0x7f60a08877006a 0x1a1c27984830da1 0x1d040368df718d2 0x13ca036c361178e)) (q (w 0x8663bf869f1642 0x914111c03113f1 0x8647338ac9083e 0x1b600d836100da) (w 0x248c2ba812b0411 0x50443b81fd00da 0x248400d88a5006a 0x202c46f4035860e))))) (q (q (q (q (w 0x2474095c64300db 0x50601a84fb0c7a 0x13e422280c113f1 0xd44ac84fb060e) (w 0x3043c4891c8183 0xc1c49081411226 0x2fa01ac03509f6 0x42ac43b812702c6)) (q (w 0x248c19186370ac2 0x178401a801b0183 0x158417889d28283 0x22940a080310646) (w 0x22920a0c0350036 0x1d120fec01b0446 0xa547e28421013e 0x28409d87610ee6))) (q (q (w 0x7441e087d50152 0x18fc44682d311be 0xd400d88a50c82 0x143428989130bc2) (w 0x7f418389210282 0x42ac0ab8362813f 0x27c45d812711fa 0x6c0a084fb03fa)) (q (w 0x2bc204fc5e1006a 0x189c7c14141822a 0x33943f089230182 0x20f42f681af0bbe) (w 0xf9c19787f10fca 0x6c45281d1077a 0x24742f080351242 0xc1c04f81971226)))) (q (q (q (w 0x113c15c803683fb 0x1d143a385df00c2 0x30431385130a1a 0x178449084d91246) (w 0x1fc43e98197123a 0xf9c3f283bd100e 0x133446f40619226 0x1e2432385130a1a)) (q (w 0x1f4c3f880610d86 0x2474490801b077a 0xd40fe888d1226 0xae2030c307013e) (w 0x1e2427d83630b7a 0x55c1de87f1100e 0x18445d812711fa 0x1784489809f123a))) (q (q (w 0xd418389210036 0x196432d844080c3 0x5a204fc3bd0fa6 0x2fc0bc83570222) (w 0x27c47e81d90e6e 0x4dc46f80370ac2 0x6c45284fb0a26 0x18401a83071242)) (q (w 0x4ac1de87d31176 0x18f403040c180c2 0x248a060c0c1123a 0x21dc62988df1386) (w 0x16fc01f8167001a 0x247408a81110012 0x18401a80c10c7a 0x2e0427d806c807f)))))) (q (q (q (q (q (w 0x24740ec803f0e6e 0xd603080350c7a 0x15941f184410859 0x144c1508a2d0f52) (w 0x237c405844f02da 0x23f4321803f923a 0x2484030863d006a 0xd600d88a5060e)) (q (w 0x261c3d9814303c5 0x3c49187130fba 0x23f42ff8877034a 0x229401a88ef0216) (w 0x196445d40618036 0x1414183892080db 0xd447780610183 0xd4477810b00da))) (q (q (w 0x18647e801b114a 0x3c85580c10c69 0x18400d88a50216 0x1b601a88ef11fa) (w 0x22ec14f8157200d 0x23bc47e806100da 0x18600d88a5006a 0x229401a808511dd)) (q (w 0x50c359406d8036 0x2294085806d010b 0xd447780610036 0xd406088ee80c3) (w 0x7c4dd403580c2 0xe8427b811d0006 0x156c1f584a51262 0x20f40a182790aba)))) (q (q (q (w 0x1d64420842d0112 0x28b43d4856101fa 0x237c227816d0aee 0x22943208647123a) (w 0x16ec74584fb0036 0x247200fc03510b6 0x7c030c80b0c82 0x237a00fc64711be)) (q (w 0x2bf2030c0610c8e 0x113c3988577031e 0x247428a88fd11be 0x18401a885b0c82) (w 0x23d200fc647003e 0x1dcc452891303a2 0xd442d801b0782 0x186321801f111a))) (q (q (w 0x216c00d84b31149 0x223403088df006a 0x1b84491401f803e 0xd62b086870d12) (w 0x19b46ca85e70bb9 0x1f8c82f856506b2 0x6f438787930f2a 0xb74640867080c3)) (q (w 0x7cc84680610532 0xef4403803504fa 0xf043b983e90ffa 0x233c286851309f6) (w 0xce428288ef003e 0xa344084035843e 0x111c446891303a2 0x18fc46f86410c7a))))) (q (q (q (q (w 0x18613e864d123a 0xb6c33385ed0129 0xf9c3f283c10ee6 0x4dc489406d8d5e) (w 0x111c13788df03a2 0x1b40f783cf08ae 0x1abc3468281123a 0x87c01a857700c2)) (q (w 0x233c39688ef0df2 0x1e0400f85050a1a 0xf043b983bd100e 0x544216403589f6) (w 0x41426e85b880c3 0xdec2d7869680db 0x142c07f820e812b 0x122433f88c88183))) (q (q (w 0x4ae07188fa822b 0x17c4170829502b1 0xf14191415983a2 0x63e11f82ca82d3) (w 0x263a0d2c58b10e5 0x13e20f1cd610b8e 0x14c00a83230316 0x1ef41b8842d0596)) (q (w 0xa44374401582da 0x236c00a83488317 0x560b686a70f7a 0x5446e818f120d) (w 0x63e84686f8802b 0xb0a00fc01f1211 0x2b404b819b00b6 0x1e9c2e0844b1602)))) (q (q (q (w 0x13e40848987142a 0xf041f383fd0646 0x23e20f9c3a70d4e 0xfb441741fd92a6) (w 0x228c3b4883a8413 0x113c2038ca6841f 0x7ca10ccbc9006e 0x87e47788b107a6)) (q (w 0x226a111c1090e19 0x2b211fc10b03e6 0xe9c04e84330b82 0x1f4c0c988e5006e) (w 0x14140b687a9077a 0xb2c21680530a06 0x2374405891480a7 0x1b424680368503))) (q (q (w 0x239422784dd051b 0xef43e9819300a6 0x14e282816d0f52 0xa6647e81e3119d) (w 0xa8634382950b99 0xa0215cc23f0029 0x5d211fc015047e 0x5fc45d417588a6)) (q (w 0x22b467688c285a7 0x42c36b42f1920a 0xd1e27d87d685fb 0x23ba1a4c5050f11) (w 0xe0c472407380e6 0x38c472434d806e 0x1a5405e43579232 0x1ea40368a9c817b))))))))) (q (q (q (q (q (q (q (q (w 0x15dc214819c80db 0xd6640486f8833b 0x22921afc4fb15d1 0x27544908b89013e) (w 0x53c477437182da 0xfa6520862c879f 0x2c2a05ec1ef0179 0x1c2c15e8753067a)) (q (w 0x101e550898087e3 0x223446f81570151 0x1541358fdc8817 0x1c5432c833d0676) (w 0xa7c2e28325078e 0x10a60ab88ab124e 0x27e04f85130771 0x1fa1dcc63d1239))) (q (q (w 0xf3c230407f8356 0x2904426862d1e2e 0x11061368b90879f 0x1e5a225c09f0cb1) (w 0x101c1dc44579612 0x101e52088328773 0xa1a230c3b9119d 0x1c62246c4470ae2)) (q (w 0x1ea41af44b38a1e 0xf040b684f9130e 0x99c1358b1086bf 0x732266c3c70596) (w 0xd3449344dd8742 0x2a7438c434d8706 0xd7e228835e89c3 0x1b84273c3390df1)))) (q (q (q (w 0x13ae55088bc89d3 0x2294276c10b0f81 0x1e5c286871889df 0x23ba27ac48d1712) (w 0x428c3ab45078e6e 0x41c09e45098142 0x147e2e488ee8a1f 0x249a042c0850859)) (q (w 0x53c6df45219542 0x5b4516813d025e 0x14de27d856c8a57 0x4f409783731b7d) (w 0x21422a1c16d145a 0x4f409d8dbf1f6a 0x66c83c831a8a8b 0x15f475685b68637))) (q (q (w 0x2bfc47945478af6 0x146e2bf819f0a36 0x3a84236816115cd 0x11b62c085d50ba6) (w 0x2d522aace4d1079 0x3413981b707ea 0x138e271886a84e7 0x3f9407b85eb1119)) (q (w 0x237c4908659009a 0x5b451688fd1212 0x89414c89208ad7 0xa66230856a844b) (w 0x227c45083711135 0x2a214cc8bb0532 0x22ec76288df1e6e 0xffc00180628ad7))))) (q (q (q (q (w 0x237c05481430aba 0x162c320888d1212 0x118414c865d0ad6 0xdc447e4063914a) (w 0x2f34253429985aa 0xa640fe890f121a 0x1e0445d829f11be 0x1c440b68a2d077a)) (q (w 0xed443b429987ce 0x19c434384e886e3 0xf9c3ff8b690906 0x13a62c58370894f) (w 0x197445d829f094e 0x18fc32580630532 0xa66101825280c7 0x82253cf9b1119))) (q (q (w 0x22ac44680f70bd6 0x5b451685211292 0x15c65508aee8ad7 0xbce2b880a905e5) (w 0x8ec28281e30ff5 0x75c02641e391de 0x22340f188a50ae3 0x1184031856b05e6)) (q (w 0xbce214890283c7 0x66c35280890531 0x71c00b81ef1f1a 0x9540f0833b067a) (w 0xbcc36d82bd05b6 0xb5414f8099111a 0xef43c0806303c6 0xf9c388816d145a)))) (q (q (q (w 0x71c09a401788c2 0x4d60eb8ad502f6 0x122c58083a704b1 0xc5c4df417b820a) (w 0x1a9436d868d0436 0x23bc09a88a114ae 0x223404e80f702f6 0x242c38a8659031a)) (q (w 0x243c48388db121a 0x18c00b88f903fa 0x28b41de88070f02 0x5b43e487bd0f52) (w 0x11841f387e50e22 0x4d60eb8020802f 0x223457084b10635 0x1e04026800b0ae2))) (q (q (w 0x1d840b68a2d077a 0x1434110417b8782 0x113c40580371712 0x5e00b88ba83c7) (w 0x84188822511dd 0x229400b846100c6 0xd601a86fc802f 0x18c490891d002e)) (q (w 0x15c444640179212 0x230445c84eb043e 0x4d402988ee83df 0x246406b8521111a) (w 0x64c0f988ee80a7 0x7bc470891502f6 0x1a2c3e640d780a6 0x116c140896502e6)))))) (q (q (q (q (q (w 0x8ec2828eb70812 0x15c447784af069a 0x14c06b8aa1111a 0x1b0c0108003000a) (w 0x11841de88070fa6 0x5e00b854100c6 0x248448e80351149 0x223200bc063002e)) (q (w 0x5c01ac6471566 0x95414c401780c6 0x5e00b890880a7 0xef43c0865f1245) (w 0x5c06bc8bb00c7 0x21d450c8858802f 0x1c2c045819a826b 0x23407d80f90e7a))) (q (q (w 0x2360de870704de 0x20f207cca411051 0x98443b859517c2 0xcfc1e38641111a) (w 0x248c37c88bb002e 0xdb437d80f882f7 0x616312818481f3 0x290420c8157045d)) (q (w 0x105c33f419391f6 0x7be57788ff0832 0x2b3441f82690119 0x20ea046c85d00fe) (w 0x614372407f80fe 0x3ef427d86870b9e 0x1bec03f86030f12 0x1e0443b8595011a)))) (q (q (q (w 0x28b41de88070fe2 0xcec19f833902da 0x23ba03fc3c7067a 0x13ec293878903de) (w 0x146c2e984450326 0x3e42ca81a71692 0x5b4516833f00fe 0x248400b88bb0df2)) (q (w 0x5e491846102f6 0x13ec36e81850b9d 0x29ec7de825f0d0e 0xaf43c28787129e) (w 0x149c477407f8c06 0x233c1698016811b 0x3e61f18036802f 0x1d9c7ca417b889e))) (q (q (w 0x230450c856d09f6 0x297c37041858b2a 0x39345988ece8327 0x1654520814f0356) (w 0x2fd431f88b08357 0x157405f83eb11de 0x1c7444682430ac2 0x1f4c45c804d0c82)) (q (w 0x7be0b687a9077a 0x5a42f0812707a5 0x230400b85bb03de 0x9cc458412788c2) (w 0x13ec4268b011482 0xa444778e650f96 0x15fc0cf848303b2 0x49c45b8185016a))))) (q (q (q (q (w 0x1ef445c88c1002e 0x22c2093c46102da 0x12142b085fd006e 0x13ec1e980bf087a) (w 0x230c46085bb0f12 0xce452f8b3c830b 0x6140f7c8b70df2 0x1f4c4038127117a)) (q (w 0x230446188b9077a 0x5a2093c01708c2 0x5a20c2c04d0e3a 0x61425b88ef0a0a) (w 0x2d4051887282d3 0x4d609a890683fb 0x12020d2c57f0349 0x87e43988471482))) (q (q (w 0x2f8450c8655104d 0x1ea45fa821f1846 0x78209ac13502da 0x4d476241e18216) (w 0x18740d2855d07d6 0x7f424181d911de 0x50c00b846102d2 0x4d60b687bd0292)) (q (w 0x76405f85850685 0x191c20d845e82d3 0x2c040c388e7074a 0x156c5e184830f5e) (w 0x1acc2b08409032a 0x23bc2cc823b0706 0x1f4c0a185bb02d2 0x5b43de8a2d077a)))) (q (q (q (w 0x23ba0b4c91b0c96 0x156c05f84830c3a 0x244450c858110c6 0x52409a887f02d2) (w 0x24840b687bd02a6 0x5c39f8143024e 0x12a4436413588c2 0x21e4191803709f6)) (q (w 0x2fc0518d710ac2 0x28e1de87d303b2 0xf2c3e684c3077d 0x10242ad8483030e) (w 0x141411d83830ac2 0x5242a080a311de 0x5b43de83bd0fa6 0x1cfc0a181271242))) (q (q (w 0x2142051c135002e 0x216420d802b0c8e 0x6ac0d3882710ba 0x118479b89091d42) (w 0x23bc30e82910f52 0x7f4241801703b2 0x5b43de81430292 0x50c09389210146)) (q (w 0x2ca051c1350e7e 0x240d1872b00ca 0x172416781110042 0x1c7442281d9017e) (w 0x1e2422085990f06 0x196494891b0b76 0x2ce161819501c5 0x239c1fa83b7073d))))))) (q (q (q (q (q (q (w 0x187443181a70166 0x120c14883eb11de 0x16042ad855d017e 0x246c43f80651222) (w 0x5b43de81350146 0x49c0a48921077a 0x5c230873f0a82 0x65418940658286)) (q (w 0x28e282844f12b6 0x44607b810b0a3d 0x66c09ac63f21b9 0x54e762816d145a) (w 0x22da0b4c3390325 0xb1473841879482 0x1e2431d826b04ce 0x54c45e86db0c0a))) (q (q (w 0x19400b83bd100e 0x54e23088b91182 0x25c1358267052d 0x2a446f4193878e) (w 0x6ae320888d034b 0x241c42c8a411075 0x87e31f81aa83fb 0xc92045c08b07e1)) (q (w 0x372414a83c700a6 0x1fa029c04d03be 0x201c484822f02d2 0x1fe0b68a2d077a) (w 0x242472685370b9d 0xe4400e891d00fe 0x66c04480530bc2 0x223410f816d145a)))) (q (q (q (w 0x24842308017034a 0xd32029c06502a6 0xef43e98505078a 0x24747de81fc80ff) (w 0xef44038461179a 0x5b4516842d01fe 0x7dc0458406834b 0x125434381a50117)) (q (w 0x178403f8909070a 0x28b408481050336 0xef40b6842d0f02 0x5c230805311de) (w 0x1940a98921043e 0x23fc04f88a680a7 0x228c22588fa813f 0x1fc43e9809f03c6))) (q (q (w 0x144c22b409f877a 0x184c37c83c70a1a 0x238446e88d90f12 0x20fa04fc42d013e) (w 0x64c453890b07d2 0x28b40cd8011179a 0x23720d2c42d02da 0xaf40d288e102d2)) (q (w 0x201c3c0801d114a 0x5b4516880f077a 0x5c2308053013e 0x1940a98921043e) (w 0x191c3ae888c80a7 0x14c490821f123a 0x2232029c92300ca 0x27e0cd8641026a))))) (q (q (q (q (w 0x4d639b84fb0f11 0x23bc727807f030d 0x22c4048882f026a 0x22f407b88b91182) (w 0x3943498008826b 0x7ba072c00d03b2 0x4d407288ef0692 0x28b40cd809f117a)) (q (w 0xef40b6842d100e 0x230446188b9024e 0x5c029806508c2 0x13ec512856c813f) (w 0x3960ec87371682 0x7dc520818511b5 0x23940cd8dbf01ca 0x10b40548a2d01ee))) (q (q (w 0x18fc320888d02da 0x1a1c1df892081cb 0x1cdc27d85e10ab2 0x173a093c42d01ee) (w 0x7f458084fb0aaa 0x9ac0964135979a 0x13fc3a681d50892 0x8ac386870314de)) (q (w 0x241c49e8097074e 0xb5446d890b1ebe 0x8ac5f1883e825b 0x120c26d8b6915a2) (w 0x3fc5e6813503fa 0x22c1c2857f0bc2 0x118c490807f025a 0xef440387810bc2)))) (q (q (q (w 0x441f387e50f7a 0x4140b68a2d0336 0x10b4072812711de 0x27c49180e5006a) (w 0x14c032801708c2 0x28b425b880e80ff 0x14c03f806502da 0x5e1698461002e)) (q (w 0x159c3e884fb06c5 0x4245b6800080a7 0x2cc071805b019a 0x1961de87810a82) (w 0x38747ea8d41078d 0x329203fc3bd0f02 0x26cc218840500b6 0x34c1f787088117))) (q (q (w 0x1be41a2871106a6 0x3b40cd409f87ce 0x3964ac8ad68167 0x96200bc017119d) (w 0xe9c0d086d70212 0x1ef43d48a2d093e 0xafa076c16d0f92 0x49e1de87f10f1a)) (q (w 0x4b63e784210af1 0x22c209ac26b042d 0xf342d0415397a6 0x6160bf892882d3) (w 0x6aa0c3c09d0a1d 0x69647e88bb02ae 0xda01cc1190071 0xfec21741ab840a)))))) (q (q (q (q (q (w 0x4404b810d0196 0x196438a8a2d01ee 0x22ec16a84d902da 0x22ec20581d711be) (w 0xe9409040cb8772 0x1c343cb8a9d0502 0x158c02b8011020a 0x11ec32c87150c26)) (q (w 0x1f2445d81570bf6 0x32c477816d0f7a 0x15e47e81a50772 0x1f744c380af0279) (w 0x202a057c7d30f46 0x113c0b6865900da 0x17ec2b286bb1252 0x32e17c86f680db))) (q (q (w 0xd042b381ab1239 0x22ec17780cb1246 0xdea090c8df003a 0x1b447341ab85d6) (w 0x1aec2fd85610356 0x178445d812111de 0x15c0d280170772 0x4aa02bc90911fa)) (q (w 0x4c4461406da0f6 0x202c3ed857709f6 0x22d445888bd02a6 0x1c2c19e8fac8243) (w 0x6343528ab90206 0x4446f88a51fca 0x28b40ab86590e2a 0x22ec1e0871702da)))) (q (q (q (w 0x248a098c05711fa 0x178400e872f00a6 0xbc20d2c8bb02ae 0x5b42b08a2d0356) (w 0x6ae47786bb0bf6 0x6962f088bb034a 0x1e0409f865f1209 0x1b4477413f877a)) (q (w 0x69445a88d9027e 0x22b40c988e680db 0x1c5402980111252 0x178400e872f0cb2) (w 0x6ac036812102ae 0x23f403681210bc2 0x15c1dc80170262 0x714018891080db))) (q (q (w 0x242c18483010cbe 0x1c543c081070326 0x228439183bd0cb2 0x1b445b88db11f2) (w 0x287202bc01700ae 0x1b651285290c2a 0x2ce43a8a750165 0xfac5ad80190e79)) (q (w 0x50c12d82570aba 0x4ec24b87810f52 0x13a41de816d0152 0x190444680a11176) (w 0x48654e83228033 0x14a40b541318ac2 0x133c005873c827f 0x1e0407b825b04ae))))) (q (q (q (q (w 0xef4054813b092e 0xeec320888d0142 0x55e02b83b91176 0x22a0b5c4e11235) (w 0x42469a816b074e 0x1084165819b020a 0x28b41de87d30a82 0x1c320d2c16d0f52)) (q (w 0x111c2158121192a 0x2740b687bd0aee 0x5fc48d41ab812e 0x77e54e81f283ab) (w 0xe9c2e08c950e1a 0x27404b81ab03aa 0x5b43de87a9034a 0x6ae64182c2834b))) (q (q (w 0x486090816b0ac2 0x640ab81a511dd 0x661dc80571176 0x94a059c58b0165) (w 0x6440388cb303b6 0x6ec0b080770aba 0x2d9c2c5887680e3 0x1be418c86d10d0e)) (q (w 0x3dc56a81c50906 0x28b4165819b0d52 0x1de17c81d702da 0x55e1de87d30639) (w 0x20f413b807100f1 0x1c140798009038a 0x55c48e880b09f6 0xbbc17d80770112)))) (q (q (q (w 0x6445d835f0776 0xbe40eb80570772 0x197c4944071802e 0xef43e98781006e) (w 0x14544ce886480ef 0xbec42d89230962 0xef43c0891d1016 0x6445d807100ee)) (q (w 0x3ec39e4071802e 0x98c12d825710ba 0x284054813b092e 0x1e04038888d05f6) (w 0x6445d8017077a 0xa0417d88a880e3 0x42469a81de80ef 0x28b421082cb0336))) (q (q (w 0x111c053407982da 0xe9c1fb81df02e6 0x113c08980a681e7 0xe9c1de87d301e6) (w 0x29c24681de814f 0x1e404e80970e1a 0xef43e983a7192a 0x23bc03b816d0f7a)) (q (w 0x5c00c88bb00e2 0x237c1dc80570a82 0x1c62f085e88033 0x158427d854f0969) (w 0x7642c6837500ef 0x202c03b803680f3 0x61445e407783b2 0x76401c807100ee)))))))) (q (q (q (q (q (q (w 0x15c00c86410772 0x1c600b83bd0fa6 0x170408285b91539 0x38c146880a813b) (w 0x22e445e8153074e 0x5b43d483bd0fa6 0x3fc17d885c814f 0x3ce00b891501c6)) (q (w 0x7541d3809d01c5 0xdc27d856106f6 0x29c079844f1016 0x1f4c3d4807111de) (w 0xee42a083bd02da 0x5c02b80190c82 0x27645f85c880e3 0x189476486531741))) (q (q (w 0x29e12182bb09f6 0x158425a86bd0a9d 0x1ccc51587d3014e 0x2740a1819b0e6a) (w 0x17a404986871186 0x114441785e10ab2 0xe411a8757117a 0xbec727409d83b2)) (q (w 0x27447780e3014f 0x27605085411172 0x764815845913d5 0x29541d0843c81c7) (w 0xfac07b811b16fa 0x7642af85c9169a 0xa5483483208237 0x76407185e10126)))) (q (q (q (w 0x66c39a87770a12 0x76401c811b0286 0x32a01cc09d0142 0x1b842f0820706ee) (w 0x6aa059d02b0166 0x48421080b30262 0x1f4c0a181091a6a 0xef4054813b0842)) (q (w 0x28404e803911de 0xee400b8071111a 0x279a00cc0570032 0xe60ec902b08b2) (w 0x66484801911bd 0x13dc452852d023d 0x15741f58b5b0742 0x60c41e847100da))) (q (q (w 0x4ec12a814301ee 0x28b41af83c70152 0x223446f816d0f52 0x111c089406d8c82) (w 0x25c113870d015a 0x61c2818c950866 0xe9c0858ce30f66 0x22e445888970572)) (q (w 0x1ef451683bd0fa6 0x1b447784ef02da 0x5c02b80190c7a 0x34d40cd406d81ae) (w 0x5b451681870326 0x1c425f812c80e3 0x1f4c40580370326 0x28b40c383b5077a))))) (q (q (q (q (w 0x1b0c2a0891d02da 0x1b445288bb11be 0x229202bc01900ae 0x15c06b406d8032) (w 0x1c44293865680af 0x1ee439d407187ce 0x27d404ec5d3148a 0xf3c41740ad886a)) (q (w 0x18b446088b507da 0x28b4056852700e2 0x168a059c16d0f7a 0x174c59284cb098e) (w 0x35e07b87b909e6 0x1cec0d680c90995 0x1c426040c981ae 0x5b451680c909f6))) (q (q (w 0x2cc03888b081c7 0x5b451680e3015a 0x20bc1a387f680e3 0x1b341f687c1116a) (w 0x23bc08587b30e76 0x22940b68a2d00e2 0x1a744c040718036 0x274293885b0e36)) (q (w 0x7400d816d145a 0x1f644c0407180e2 0x42c0b68a2d0167 0x6c452807111de) (w 0x174c1d98afa80e3 0x3dc3dc862d1a5a 0x44e295898081c7 0x46e03880e381c6)))) (q (q (q (w 0x46c293862d0225 0x213459b81008227 0xb2c048882f01b6 0x13b445888c10216) (w 0x406038811311de 0x44e2e9820115f5 0x40600d81011149 0x50c6df85930335)) (q (w 0x7642a3855b0d46 0x1c40808645111a 0x46e0a189bc8203 0x44a08fc42d025e) (w 0x42c08f4113836a 0x1914446810111de 0x1c600d88a500e2 0x2b629280ad0191))) (q (q (w 0xfb43e08475105d 0x1ecc39d86cd035a 0x28b405688ef0216 0x2b6124807102da) (w 0x326292876f0191 0x324477810b0165 0x2b4038816d145a 0x38a056c01b114a)) (q (w 0x2ce05680710a4a 0x4bc6df853516d5 0x338c4c080c98a86 0x28b405988ef0216) (w 0x2294056807102da 0x362a038c01f0036 0x2b627984f70932 0x1c2042c5050109)))))) (q (q (q (q (q (w 0x6cc56140718c86 0x38e0d981768167 0x18b2056c9590159 0x36d206bc0d70a4e) (w 0x24da080cac315f6 0x246a08fc1131f8e 0x4052090c8fb00a6 0x19dc30480590436)) (q (w 0x4b60818107032a 0x25c0cd805b0245 0x256401280e480b7 0x142012c39f075e) (w 0x3043c440518ee6 0x2bbc4b3910910aa 0x2ca04bc42d0cb2 0x42c31688ef0a4e))) (q (q (w 0x37ac07a40b3803e 0x3a0423f83e107aa 0x149c03385d7164a 0x18b43dc88ef01b6) (w 0x30607b801f0216 0x22e445a86d71161 0x10b40a18d6c81cb 0x46c21640f589a2)) (q (w 0x9e4237411b8182 0x14f2091c0db023e 0x2cc46ab8b2701ea 0x1c7c6d784650166) (w 0x22940d685810802 0x3d6006801b003e 0x2bea059c0b31149 0x3e446ab857d04fe)))) (q (q (q (w 0xa404481b508d6 0x3d4006801f0596 0x191c446801b0166 0x7c08d88a48053) (w 0x48a059c0290036 0x24487481b513fe 0x10b416581431b96 0x1c40148649003e)) (q (w 0x13ec54f40918166 0x1aa45188113023e 0x229c44d886708ce 0x2cc04880c1112e) (w 0xef4403816d145a 0x1c4014801b003e 0x31b423680428123 0x6b42c08c7b1662))) (q (q (w 0x10e014801f0122 0x66a059c27b08dd 0x4bc6df862d1d3e 0x67c25d80b3111a) (w 0x28b404880e312d2 0x7c00d802902da 0xfb487440918086 0x5b4516842d1b96)) (q (w 0x225c233889a8167 0x2440da80b30f72 0x6c014816d145a 0x2302014c043003e) (w 0x25c45c88bd0f12 0x18b427d88ef0087 0x1c7c20c8daf08ca 0x7c00d88a5035a))))) (q (q (q (q (w 0x232048c0710052 0x2294046c62d0216 0x7c00d8f91085a 0x191c016409781d6) (w 0xa404b80b381d6 0x6d405940978122 0xa40488097003e 0x257427d80428123)) (q (w 0x373c23a87f711de 0x6c0d68029029e 0x23ba021c071003e 0x2294316810b00ce) (w 0x19e00f81ad0036 0x45c23b82090d99 0x244014804300ce 0x23ba021c16d145a))) (q (q (w 0x10b4316810b01de 0xa402180eb003e 0x271a033c01b114a 0xc0c74085a31446) (w 0xb404e85d7164a 0x10b4516862d011a 0x3ac048801f02da 0x229403380290086)) (q (w 0x1ee4216402d8036 0xb4033c8a5003e 0xa402180eb0036 0x1e7c166830e805b) (w 0xa245f083930b2a 0x36450c801b08f2 0x11dc1524043835a 0x10c31f871b0596)))) (q (q (q (w 0x6c4528a190c5a 0x10e0168029003e 0x10b4054808d1135 0x175c320863f111a) (w 0xb400f801b08f2 0x1c6014804301d6 0x427c023802309e1 0x27645018e31098e)) (q (w 0x18b44778a2d013a 0x3740b680f7011a 0x10c075801b085a 0x7c014802d0c7e) (w 0x8e00d88a500e2 0x10c075801b00cd 0x170a011c0230052 0x13f42278037074e))) (w 0x129421d40298a06 0x202c0998576805b 0x87 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,27202970889757340920266758),(6,14698537099),(7,139102583791803),(9,130870426222781319541612573),(10,8486511193478528688150),(11,16644571322),(12,8265069192110717460545),(13,1581239),(14,995415378846400626),(15,1835201),(16,9150666050926625734753),(17,1581242),(18,968390482010407065),(19,102816619053134),(20,7140235158587585493544171272331343),(21,12322934004626561294353),(22,986407080079597715),(23,131954280767535),(24,139104395567159),(25,842266599142613106),(26,16107823169),(27,1585329197751697487),(28,76473745605122327905419378),(31,8855364963430786883639),(32,792727004046802990),(33,76473745082646489094291535),(34,8855301948774091194415),(36,14362787866),(37,131956832059439),(38,1035928528602734689),(39,9335174018565024350322),(40,1950115267191627798),(41,968342645871697946),(43,67707446821770992873644097),(45,12323713132860325617675),(46,8302003195060381950066),(47,1139534413333717165),(48,6107086867),(49,16911966267),(50,4442157222667723448065891112534043),(52,1695927),(54,8265069192110716493878),(55,8302003213202793635954),(57,14362787854),(58,9298276019114752237646),(59,871575984278289154396748783695),(60,542282722356763579936349044758),(61,819702966440738830),(62,8154442781860782784658),(63,4612230989719581900815),(65,6107144206),(66,986354845357891606),(69,55497358135064917938633509464619204614),(70,123709621198871),(73,124258908258418),(74,9335174024612539990130),(76,74962256289203565623779375),(77,1841998087325868042),(79,309519468007526130705735311382),(81,36574175444400188806447131),(82,79724190720046),(83,9187442421294476771351),(84,5301985306),(85,62871559003791606865297543),(86,8523382168583398432918),(87,13024374211761324810254),(88,1080969473349394479),(90,1139534415481421978),(91,1139547609016713330),(92,968391028141899890),(93,50033081049117),(94,6287799533524680755291466756358183),(95,990912328974418034),(99,8338914727844826472562),(100,616562149722074447856598695951),(101,9335174018562809823346),(107,76170628652457736523931671),(109,123709756219537),(110,927841588460838938),(114,6937153602761000625204830342168598),(115,981901281160552563),(118,4464630036425815547983),(119,557138004562389284187188371511),(120,76473745082632744527650841),(121,39881505303181512959531628408001454159),(124,58492806847479776270408966350129717275),(128,9187491979033931481248),(134,569518312461471699435135221875),(135,7932924208295196278922),(136,986372988440338455),(138,65893541556454353273544768),(139,19193348118),(144,76170813119898467512885274),(146,15053047625036465766440),(147,864770300876488784),(148,4362567728),(149,69521277921717156292714518),(150,3800290518202279223319),(154,175929444278313),(155,127008090284239),(157,5301985302),(158,19193315342),(159,9298280541962410467443),(160,968389382498361479),(162,224852074258438),(165,16443449459),(166,1504313881341321286),(167,123709487816849),(172,7261870192064704909931283600498710),(174,707150362641645626),(180,827043685943567028159850840137),(182,428),(183,76473450434699150415782092),(184,61149356094497314178053301911675215926),(186,34155475209903144557821969),(188,120960977617035),(189,7140235210873996126758907025154075),(190,9335065914028267380889),(191,8389140539),(192,8375790184001348624498),(193,8486488680436583743642),(195,157235464822791),(196,623989487726358860651275321500),(197,1121520566727778418),(198,157236270325771),(199,4612122918723365904424),(203,136355549855849),(204,53332421500953),(205,19193348110),(206,104575662479396922064060431),(208,104584702257691367991533587),(220,9187491979584224264337),(222,222104838832168),(224,9298023790046486437952),(228,503638508511097501598698292581171825311783),(229,1548471),(230,864735114222420015),(233,31131758528153741401669642),(235,7932937721842857205875),(236,120410953375858),(239,123314676815753222789128268),(240,47833118367799),(241,911230258961503497657330180175),(242,102816485367922),(243,134155586650226),(244,1116961434782892092),(245,102816619511922),(248,1139543211574140983),(250,134155586912370),(252,6457139642003507781767),(253,139103322218524),(255,842271545871089778),(259,76473745587108477003858034),(262,827016490278177945588622549056),(263,86446682424454196249681999),(265,86445796998757453740326959),(267,21475369008),(268,58492969225599454308428529585995046991),(273,1842020077893992458),(275,56826829551951518652948248394123624463),(276,819754100241612915),(279,10552573551335520911386),(280,62871116281949231200190600),(282,8080619722335448588302),(283,981901281160478835),(284,9334921798841399623852),(287,4868347825001918953369756634906711),(290,8855504620655008465011),(302,206716307144792),(306,1842007985212497967),(314,1693419988130267224),(318,206716307144808),(322,118211795902578),(323,193520556802128),(325,47833118335023),(327,86447346507247450219020379),(328,120410819158130),(329,9335043393282626437235),(333,120410684416114),(334,1135043461982617789),(336,1103501767486627927),(340,1139534962821079154),(342,118211661160562),(344,8338910223695779127410),(345,21476409404),(346,102816350888050),(347,134704335839346),(350,21475369020),(352,626472621396740794924316057715),(357,180238),(360,7121285479051029528691),(364,2914833289116559654934),(371,8486322008206566809616),(374,8855419053355559485469),(376,86447494243346121168486487),(378,9298122869241979609168),(382,103367400792108542871593015),(389,126457662332999),(390,136352328237208),(397,6491118875392857350265696187170822),(399,9298280537014675341427),(401,6510313560),(407,508963386433069073),(417,9298276032315267891314),(418,3691397142),(421,842273746773524594),(424,1540278906820018198),(427,614087780320775510529334239254),(428,1135012671697158209),(431,118204010192913),(433,972895723186774042),(439,47832447205401),(440,10469515323),(441,1013430327178403985),(444,8389140509),(445,1139547609688113266),(446,9335169523761758765171),(449,1585333595798208599),(450,1139542662221308018),(451,175926223011888),(452,9187491979034468393074),(453,8043753311868605218931),(455,1139513521673158810),(456,1139534964968824946),(459,36271058496239748084465688),(468,4206321569051259297847),(469,869297544567668850),(470,8486466157489234174016),(474,4362559517),(478,413),(480,432),(483,532528),(491,990912328303599755),(494,1572924),(498,30239925420054),(499,420),(502,157235464552465),(505,8276050093369543095791263295307786),(508,1504246261309030414),(510,424),(513,3154296849),(518,118207567044679),(519,1139531665762771132),(522,124259646742642),(524,123708950945945),(526,435806883542358030672054009992),(528,53331616178190),(529,124259109585010),(530,986391134678147211),(531,34760196392142990039506970),(534,213014),(537,47834259308566),(539,1504317179809054734),(541,972895731106128019),(550,66499000716595771708375155),(558,175938773450938),(560,1892544),(562,1013428127551463581),(564,1499200),(568,132505379938449),(569,100616656707630),(574,981902930294153331),(579,75264487744117670493724786),(580,981890284365807643),(582,1585335794821357645),(583,76473745654661923538010226),(584,7969961829223347151000),(587,7083842490719061532686),(589,136901479989416),(593,9335169523761758806131),(595,792727002435403815),(597,569518312498392242719450267763),(598,131954281414703),(599,66196584758190690435940467),(601,123323420671523352381849625),(602,990912328638808198),(606,157244525314074),(614,4169319980767008710678),(617,5755947167478973161532),(618,968390482211733654),(619,11806997166751857778748),(622,896321884332351535),(623,30239925387278),(625,10552402387056521076758),(626,1017933926738862194),(627,1548353),(634,15054128499943426236495),(636,6510280784),(640,1121520564580032626),(643,986407075717202006),(648,100616522227758),(651,990912328974688403),(652,138546586230899),(654,6899902034917157068915),(657,9298280537015010918515),(661,8302003220351363178518),(663,9335174021314005098704),(664,9187496480434736513138),(665,136903761952921),(671,76473708774696118665044120),(674,86446498128184326163202070),(676,6936818041062712983666),(677,1139547610090455154),(678,134152365400178),(679,986407080079450226),(683,343),(684,1099002568590942322),(699,6510313552),(708,75264155662188648540119154),(715,9298194926832661831741),(717,9335169523759611019379),(719,9334894770645156020338),(724,76473708756653131980701811),(725,9334894775044343546003),(728,968374537145081902),(729,1139531114798792861),(730,1288077327485755417),(732,123624987840968476690931730),(735,986406527370879090),(740,986406526230118514),(742,981848498159411250),(756,1139547610090717298),(759,292764215704682518),(761,1139547609687883890),(762,75264635322574959376261330),(763,8338910223695174844530),(771,136904298438801),(772,463901001410535438),(777,53332421484570),(779,157233317101585),(781,563016481593196636),(783,8855486620552029077654),(789,4132561606655254822952),(790,10200997911),(793,981884784526180375),(810,4362461201),(813,1585320401255915597),(814,9335169526510470668403),(815,175930249584699),(818,9335169525958634209395),(821,9298276030114566692978),(826,1288149352678916110),(827,463901001343385614),(828,851280397144834163),(829,9335169526510873321587),(830,29058670640),(831,517964540790104090),(832,626465670036393533157133615219),(833,8486475169637500330190),(834,6936818044912748806259),(839,76473745587107379573063794),(843,1139547610493419634),(847,1103481976277581939),(851,463919145969901590),(852,157234122432526),(856,4464634540572782411798),(863,29319734988387194905903110),(867,563016481593065532),(868,842273745968218226),(869,6899902032168378056819),(871,9187464955233519591538),(872,63779392602162),(873,8080516178031825715357),(875,103367400792108542871592982),(876,1103501769634365555),(877,8120705072),(885,8080637785666051260531),(886,1139547609687761010),(887,1139547605325471858),(888,1441214007528095791),(889,9335174016363585175666),(891,9335174018562608398450),(892,532540),(893,7583834129),(896,13651153631026661179442),(898,9335174029561080512725),(900,34456636623030742931537938),(902,224851335921670),(904,3449143),(912,79724190687278),(914,76171477238713925323776114),(915,1017931725836279922),(916,25993897478173524536410118),(918,21476409392),(920,1837521980388663321),(923,986407080079573106),(924,238048629874705),(925,1288149352678916118),(928,1139516821147631770),(929,950359589014364275),(933,75264487699076176057335889),(935,118210990121095),(936,3186987),(941,33539064520729),(942,66528037314607),(943,9335065914029274144883),(944,3547439),(945,113809252556943),(946,3186995),(947,72846267147486191104483442),(949,9335174024612942643314),(950,8302030246898474532978),(952,594279228978066643760893263987),(953,3547447),(954,62126769537071),(959,136355885244595),(965,3547457),(966,105562780868657),(969,3318099),(971,224306009833544),(972,1441220604597854256),(974,175937968144431),(978,8080642291464701821042),(979,3481935),(980,3514703),(981,1693422187489157224),(984,819740904289173527),(985,157236001693722),(988,1013416029835419671),(990,3514711),(993,86446682568592477694132326),(996,3514715),(1000,68725987041368),(1002,9298276030114096889970),(1004,10552519508142810587158),(1005,68725987041360),(1010,3449191),(1013,96723363809152957745594416),(1018,139104597278781),(1023,3449203),(1024,15237983500606471004177),(1028,1135012671697158205),(1029,62128917250127),(1030,8302030246898272804978),(1035,8486466157482254483478),(1037,986403780940742794),(1038,1974350),(1040,846779546229653676),(1042,157235464757270),(1074,68723839295536),(1076,1121520016703488160),(1141,106114751733806),(1142,9335043406478376927403),(1152,986394433816969373),(1178,1360149213027319825),(1181,12987642854858214482017),(1184,104579684157854059401461838),(1185,12618608822165887901718),(1186,12618036865013211848759),(1198,117659959230487),(1203,1035947773545725979),(1205,7895909108658951888924),(1206,1693489815776788710),(1209,9334894775044209459368),(1213,41874576557865098696580131602163679366),(1216,1892398),(1218,123708548259985),(1219,3547423),(1221,11142297321521979711530),(1226,139104932823221),(1228,102816619585650),(1229,1139531115805499549),(1237,238050106335282),(1238,185710652966751841188820770839),(1239,118211527385238),(1249,563012082338488349),(1253,6936818045462168944774),(1255,1573053),(1256,1139513522008596634),(1258,3514721),(1268,1288079524898250777),(1272,972895730502393991),(1274,139103322218696),(1277,1139531116141191322),(1280,3481903),(1282,86445797025779051504599087),(1287,26297162157928486757777430),(1292,132506251927705),(1293,2547999),(1296,8855473062466562695215),(1298,139103053766856),(1299,9150593984536427307062),(1302,3514655),(1303,3800421137437027655694),(1304,927841588460568591),(1306,869297543829495962),(1307,1139542660073562291),(1308,1859791),(1312,139103321661585),(1313,842273747645841542),(1316,3416411),(1323,113648177709826071799431264),(1326,1139547611030061237),(1329,9335151511563413455051),(1330,396364600662237198),(1332,19194306586),(1333,5608458752491461664792),(1335,13208413754460270542886),(1342,1135030266030686301),(1345,121510397894811),(1347,8043708263226202521664),(1352,12550840474),(1354,116011027513491),(1355,842270998531358858),(1356,1859759),(1358,1837521980254511180),(1360,7583834159),(1362,68725986951197),(1364,972895731106144394),(1367,1139531116342493384),(1369,16106659887),(1370,990912328639144083),(1375,1080987069696835665),(1377,1013430327178813600),(1378,105563317305368),(1379,9297843626821280489496),(1385,16107700271),(1386,8486470663288824971398),(1390,75264118786712700137881800),(1391,842270998598590603),(1393,995413729243398294),(1394,3408064),(1395,114912791191690),(1396,100955858448327420332859409),(1397,138548934844507),(1398,123709622509772),(1400,968389382498336903),(1401,136904298930380),(1405,123709890977992),(1409,1139544862251253964),(1421,986401580642582675),(1423,132506252378321),(1429,136903762042904),(1430,869297544030929050),(1434,1017933926738837618),(1436,1695790),(1440,118211594494102),(1441,819734300642893839),(1446,120410617782426),(1447,157236001456153),(1451,1117005966950203407),(1452,869298094189404320),(1453,1504245711217672239),(1457,1855551774074085405),(1458,1121520016703504534),(1460,990912328639299788),(1462,175930249584669),(1463,563016480385097815),(1464,8855450584058294812829),(1475,396364600662482970),(1476,1585333595798102089),(1477,3506368),(1482,9298239982621621100591),(1483,2351296),(1485,8855473096552094556231),(1486,62870636635062723996123271),(1487,5756032738067560767504),(1490,75264635363109005894017224),(1491,1121520017039089872),(1492,1288079527045947421),(1493,130307229155533),(1494,1035927976699158551),(1498,1288079524361379857),(1500,8855365002463449587776),(1501,986403780672577675),(1502,170430141227058),(1506,869297544366366874),(1510,157235464585233),(1514,1842040971433844776),(1516,103371644007166285533864018),(1520,1085491220019650705),(1524,1013430325232271517),(1534,1139547610761625714),(1539,1288077326143430681),(1540,136902151143596),(1541,16711688364),(1544,1139544860908806301),(1554,9335174029560409325768),(1557,1558314196654506013),(1568,130305953980587),(1576,9334894772295564476554),(1577,1139516821147566234),(1585,170436315242518),(1588,118207768879242),(1640,1121530462131069129),(1649,157236001693710),(1658,1139516819335487633),(1686,1013428126947156118),(1691,175930249584693),(1692,1747432393037717551),(1693,222657211752454),(1696,1819489987075645487),(1697,102816485294234),(1703,981904030141407378),(1723,9298023808193931911324),(1738,1396179110363324454),(1743,13651396827605965365330),(1746,47832447205390),(1749,8486511180284925698087),(1759,113259361722383),(1767,123705595469969),(1770,175929444278319),(1771,927847080649941007),(1772,164378196393990),(1779,824256598612434990),(1786,995415378779332754),(1787,1139544858761191562),(1790,136901278662809),(1793,102815948431406),(1800,131957301805227),(1803,6715407572583371096198),(1806,1441220608355999797),(1823,1139544862250991788),(1830,123709286916241),(1831,963872585039691799),(1834,1139531114798727325),(1838,1139547610761617589),(1842,1085491220020134100),(1857,1117015867252736089),(1860,8597218685024632193230),(1870,8855364996965891448886),(1890,1974318),(1891,69521204589668203077222534),(1892,16711606444),(1911,1139540463198101692),(1916,842273747646120104),(1925,990912328102273181),(1944,8486430115490425069607),(1955,9664061455),(1956,9150620988537844391975),(1976,16711516313),(2004,1013430876934668495),(2010,123709823328401),(2014,1693419988130340967),(2023,1121520016233693344),(2024,1121520016233332893),(2027,950361788171845811),(2040,157242377297946),(2044,76169411027718040785748122),(2054,842267148361449518),(2055,13824811023),(2062,106114953125934),(2069,139104933027954),(2077,1121501870599700534),(2078,27505460707176517778759686),(2091,25390246441301327309316143),(2111,238050106335270),(2113,10469728283),(2116,119857237680263),(2130,131955220553809),(2172,869297544030847121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e2a58fd70bd1 0x19e56185350201 0x852038c1dd1119 0x8444464091847a) (w 0x276128888c812f 0x2232059c24f1119 0x9c444640c1849a 0x38e54c888c81b3)) (q (w 0x2232075c23d1529 0x8f462840f58a3a 0x44e70b888c8203 0x223208dc54d1119) (w 0x8f454b411f9396 0x43e087888c8247 0x16aa097c97b1119 0x8f44104131847a))) (q (q (w 0x54e11e8b1a8267 0x22320abcadf1119 0x1d7c4464161884a 0x5de2cf888c82d7) (w 0x135a0c2c23d0471 0x15244464191847a 0x67e0fc888c8327 0x920d2c1d71119)) (q (w 0x33c6ec40b98172 0x154008821d0416 0x262c6ca82db05be 0x722008c1d10c12) (w 0xa7c19e8d950676 0x98c37880111172 0x20c42298ae88023 0x174a02ac525029e)))) (q (q (q (w 0x42c04688ef003a 0x42c04685068357 0x324165408d81ee 0x20240c8408d811a) (w 0x6ac0d881a7150e 0x8c04687d90c5a 0xf044c383bd0f02 0x218c3ad82bc811b)) (q (w 0x2f2064c3bd0f02 0xf1c6ca833d0676 0xa7c1e087730df2 0x1e840b48796817b) (w 0x64601188ce82d3 0xb20d5c023002d 0x15c484402d8a5a 0x15e59c80230322))) (q (q (w 0x244a031c0630321 0x247449088df03c6 0xef43f887d31212 0x3ea20e4c6c3035b) (w 0x78447785250e0a 0x75602b8023002e 0x21dc3c68dcf0c59 0x237c1da83c7099a)) (q (w 0x76e1da81fa83af 0x15c45d819103aa 0x2472031c8bb00c6 0x22ec03188cf03ae) (w 0x247202bc02300ae 0x1dcc1de87810022 0xf9c02b88cf0ffe 0x1d7401183c10ec2))))) (q (q (q (q (w 0x8c02b88cf123a 0x8c22e40118d86 0x4600883bd0f02 0x17940c880bd1175) (w 0x15446240118022 0x28944fd8c2480af 0x2474131872c80c7 0x8c0178190817b)) (q (w 0xb2452e40118022 0x4416a854b008e 0x23145dc8042805f 0x4de29681368087) (w 0x7560d580e3005d 0x75e0d58a39005d 0x75c46880431195 0x2acc01180110356))) (q (q (w 0x22ec0bf892303aa 0xbc447740438322 0x174c3b685810cbe 0x14e420c81a71fa2) (w 0x4416a83b510ee 0x6ac0c880431176 0xf044c383bd0f02 0x5fc06441d783aa)) (q (w 0x6440ea81d70193 0x3c42a241d59176 0x14e447789f512ba 0x190c27d85250a6a) (w 0xb5401785e10ed6 0x2e2c51680430022 0xbe0d581d50046 0xed443b84190191)))) (q (q (q (w 0x8c01788cf011a 0x6ac0ea88bb0022 0x5bc5b440118086 0x2f82017c57f0cba) (w 0x3b1400840438b2a 0xcec120831a811b 0x365437c83c7039e 0x261c3b083bd0f02)) (q (w 0x23446783c10ee6 0x11a046c0231176 0x1784046854b058e 0x4431e81ab05aa) (w 0x64445d817f1246 0x11e5ea81248023 0x2192046c0111149 0x211a064c9230f1a))) (q (q (w 0xd40c840f18d52 0x353c6fa837a806b 0xd631f8034824b 0xd40118019119d) (w 0xd446f4019811a 0x14c40c085b082df 0xc7a0bfc1d915aa 0x12641e183d50a5e)) (q (w 0x14945b2861f09ee 0x231402a84e28303 0x1e9c01a8023115e 0x1561e0898707fa) (w 0x20f20e7c14f06e1 0x22ec0b781cf07da 0x3dc1e0898700aa 0x23417c81a50302)))))) (q (q (q (q (q (w 0x1560d58019006a 0x2e9c46781db1175 0x1274255831f07aa 0x2d9430f810d09ee) (w 0x69429282f90046 0x6401a81ab011a 0x3a2418f418180aa 0x1cec0a78b710ee2)) (q (w 0x69601a80190a4a 0x1a0c5d385950e75 0x4640d28705046e 0xf044c3818101ee) (w 0x6ac2928035011a 0xdca02ac0550032 0x301c353886b09f6 0x83406d884f01fe))) (q (q (w 0xd401188af118a 0x2d440482bc8233 0x50c113848302e6 0x393c21682cb0866) (w 0x5d41d3882f01b6 0x23bc01a80231162 0x5b43de83c10f16 0x181c1b841738a82)) (q (w 0x237c015883c82eb 0x4640b981750057 0x261c1fe87a711de 0x6ac01a80550782) (w 0x36c3e141738032 0x1bec41d41758c0e 0x8c0b988cd02ea 0x1541e089870032)))) (q (q (q (w 0x29c07241738356 0xd40b687bd11de 0x15847da884e814f 0x8c2448115169e) (w 0xcfc520884681cb 0x1cec07f86f91012 0x261c00c80230c0e 0x6407280ff8782)) (q (w 0x1541e0898711de 0xaa072c1730356 0xae1fe87a7006a 0x23bc04680a701ca) (w 0x29e0b981ab00aa 0x22e44b380ff045d 0x261c0b980a7119a 0x8c02a88ef0782))) (q (q (w 0x15648e81ab006a 0x38c0bf82e51669 0xd642bf8206814f 0x46404680230c0e) (w 0x261c1fe87a711de 0x23bc01580190782 0x2340d580e3014e 0xae489803500aa)) (q (w 0x5c05380f311dd 0x150401588a711c2 0x15401a80110046 0x121c00e81b8802f) (w 0x1e6440087808057 0x22ec46f883d04da 0x32c3a589230322 0xd4292801d0056))))) (q (q (q (q (w 0x5c02a801905de 0x5c07f408d811a 0x32e1c2868e814f 0x23bc0c880a71175) (w 0x22ea053c1ab011a 0x64406580a70192 0x178400b8023011a 0x247402a80190356)) (q (w 0x181c01184ad002f 0x21aa02ac1ab0032 0x8c4578dd70d52 0x1540228aa1006a) (w 0x5c011816d145a 0x7643418ba6802f 0x260400b40458a4a 0x5c5508190802f))) (q (q (w 0x2840784017923a 0x3b1400b40558b6a 0x44011806c811b 0x743b3406d806a) (w 0x8c036903a814f 0x524054406d8022 0x4444b889b10ce 0xbec00b8a19006a)) (q (w 0x460d5808d00da 0x1654036c6150a45 0xd45d38add101a 0x1b2064c525002e) (w 0x2c7c7328add0afe 0x149400b80350932 0x19d422280c880db 0x28b40b780a1039a)))) (q (q (q (w 0x13dc1d080231716 0x23401a852b01ee 0x3260d580190a4a 0x2d94064806d03b1) (w 0x2340d5852b01ee 0x2812036c019006a 0x29aa064c0350046 0x1542da84970c0e)) (q (w 0x5bc5c58a2d0142 0x2e2c51680c90426 0x640d580350046 0x4403688ef011a) (w 0xc54008c0170c7a 0x6634f8e3e802f 0x8e3618b390359 0x248449181970f55))) (q (q (w 0x4201ac3bd100e 0x8c01a40559202 0x3d43a1881a80db 0x2360088d43066e) (w 0x42064c2a70021 0x79400840cb8556 0x3c61ad801081cb 0x42079c3650021)) (q (w 0x59c00840ff83fe 0x4660b28010822b 0x420a4c1630021 0xca40084163865a) (w 0x57e0af801082cb 0x420adc15b0021 0xcd400841678662 0x5ce199801082df))))))) (q (q (q (q (q (q (w 0x420bac36b0021 0x5c105417f866e 0x64600b82a28303 0x420cbc9990021) (w 0x25c00841a59c06 0x6ae1b08010812f 0x420dcc35d0021 0xabc00841cf856a)) (q (w 0x75e193801083ab 0x420edc3690021 0xcac00841dd86ce 0x57600b815c83c3) (w 0x420f1cb2d0021 0x3ac00841e58696 0x7be55a801081d7 0x42019c0330021))) (q (q (w 0x140400841f39776 0x7e6168801083ef 0x4207ac0f50021 0x40400841fb98a6) (w 0x7f672e80108203 0x420ffce550021 0x3be400842019522 0x600b8000840b)) (q (w 0x42103d0f90021 0x47c00842098cd6 0x82e1eb8010823f 0x42106c53f0021) (w 0x48c00842119ff2 0x84e78580108247 0x4210ac6850021 0x4c4008421b8da6)))) (q (q (q (w 0x87651a80108263 0x4210fcbc50021 0x54c00841338266 0x55e0ab801082a7) (w 0x42110c2450021 0x9c00842258a2e 0x5860b08010804f 0x4a113c5b30021)) (q (w 0x1b240084013802e 0x8e636580108457 0x4202fc05f0021 0x1c9c008423b97d2) (w 0x90e6088010847b 0x42122c3ab0021 0xac400842498e82 0x3e0078010849b))) (q (q (w 0x420b5c16b0021 0x5dc008424f9a86 0x6160c2801082ef 0x42128d00d0021) (w 0x290c00841938326 0x5f60be801084a7 0x420f5c1eb0021 0xe3c00842599336)) (q (w 0x99e4b9801084bf 0x192008c9d10021 0x5c04f4065802e 0x4b600b812c813f) (w 0x6ea00bc0170e11 0x30401d841d0612 0x265414981c5044e 0x8940048721034a))))) (q (q (q (q (w 0xe8c0a6403b812e 0x2a9443b818f0426 0xd7c41e803b1246 0xdc22788ef0ac2) (w 0x237c48981350432 0x15044678909123a 0x1e9c1de87d30f02 0x1b40b687bd07fa)) (q (w 0x23b201dcb39003e 0x1b60ba82590b16 0x15cc081870d02d1 0x61c02d842d097e) (w 0x50c4058037089e 0x21dc59c808d11be 0x15044528909123a 0xf044c383bd0fa6))) (q (q (w 0xde0ff83fd0f4e 0x248c43b89c311bd 0x52401b8909026b 0xde443c414d811a) (w 0x5240a688d11252 0xec01b8b39011a 0x15644774037803e 0x295c43986870026)) (q (w 0x24a009c8a11196 0xee12880ff0536 0x24a43d9810b013d 0x261c45388d1122a) (w 0x58c3d2409f8782 0x2141ab414d966a 0x2294403810b0026 0x23bc2a083bd0782)))) (q (q (q (w 0x2d5c51788e48027 0x244403287b282d3 0x19648388cb11b6 0xc2c28280a3170d) (w 0x247448488df1242 0x534051c8ef114a 0x178401b80971672 0x152c0eb8e3e82eb)) (q (w 0xa446f4187a056 0x120c2198b9b1226 0x1ecc00a81431036 0xef43e985410216) (w 0xff43d383c1130e 0x1944504015914a 0xf044c3801f002a 0x61c04b814d11de))) (q (q (w 0x2ce40ba85e1034a 0x1c940044015806e 0x2392014c1d9018e 0x2422032c8dd1f7a) (w 0x1f4c403806500ee 0x156401c8687077a 0xe62f0891d018e 0xdec3798a8304bd)) (q (w 0x1ef42418bd909f6 0x4c0b681f70bd2 0x178401c88ef001e 0x540ff8b39006e) (w 0x28942078aae8027 0x17ca01ccb4109aa 0x129a032c1650aa6 0x10540bc40778112)))))) (q (q (q (q (q (w 0x15640ec80290d56 0x7746fe402989ca 0x2d34001811d0312 0x7640b787a50b92) (w 0x3f42278078823b 0x1b3c42d890911be 0x4740a1811501fe 0x2cd427280290316)) (q (w 0x178448e88a5018e 0x4c59c8015006e 0x338c03b82e080f3 0x1de3b989870216) (w 0x226c45689c310cd 0x15480e8077114e 0xe1c4674055852a 0x2292063c33904aa))) (q (q (w 0x154063817580ee 0x1560b7817f052a 0x261c08b830712b9 0xde443340c78782) (w 0x31c3d988ad1132 0x23bc02a81430292 0xf044c383bd0f02 0x241c1d488da80ab)) (q (w 0x23bc2a080551142 0x4c03c80a303ee 0xdc2f080151672 0x6b46cf89208027) (w 0x12bc40d85b10906 0x1ffc0108005012e 0x52409a401587ce 0x5648e81c9002a)))) (q (q (q (w 0x113c6f38e8309f1 0x540138197029a 0x25c48e85e10042 0x560098b391212) (w 0x5ba01bc1db04cd 0x1e600d8055939e 0x28e1e0898714d1 0x28c02082550e59)) (q (w 0x50c063c3bd0f02 0x6c010851100f2 0x5600980151212 0x8617c81a50935) (w 0xbd209ac013002a 0x379c01b819f157e 0x2476485110b62 0x5fc0b0811905f2))) (q (q (w 0x1a417c821b02ce 0xde0098015026a 0x8cc10b86e30381 0x15dc020856104aa) (w 0x14440cf8abf0146 0x50c08a816504a6 0x6c1de878100f2 0x81409a80690436)) (q (w 0x4c00a82f9006e 0x2482009cec51212 0x32c2d440158a32 0xa7408d403783ae) (w 0x1f6c456406983ae 0x23f2051ce9d113e 0x8c0518921007e 0x8e4848b390026))))) (q (q (q (q (w 0x261c22780f91015 0x1ea41de87d30782 0x237c48e803f82da 0x4443640a391fa) (w 0xd8c27985690e86 0x3dc428852d0602 0x461e08987022e 0x1c1427983c90955)) (q (w 0x202c2b184fb072e 0x1f243568011033a 0x3dc0cd84d902da 0x184c1e08987022e) (w 0x3f40cc889a8023 0x32c008891c8197 0x261c051811711fa 0x86447d40118782))) (q (q (w 0x229a051c8d911fe 0x237c0bd891505fa 0x23bc11f8ff10146 0x1f4c3d487bd0022) (w 0xf041de816d130e 0x202c43640119672 0x13c12184fb05da 0x49448e801d0dda)) (q (w 0x152c81585e9039e 0x8c59c85e10022 0x1c1407340118026 0x109c428404f89e6) (w 0x13ec452852d09f2 0x23bc47e80cb009e 0x50c08b8ff101ee 0x28e59c83c1130e)))) (q (q (q (w 0x594092801d0be5 0x28c2a585e90dde 0x4c59c85e10022 0x42943ed40118046) (w 0x2362011c92311fa 0x2ce401140a38256 0x3b1448480130022 0x1f4c0e4893a8023)) (q (w 0x4c762891d077a 0x13a011c9091672 0x97c27d842d01ee 0x714405803f034a) (w 0x247417c88fd11be 0x6842dc40cb85de 0x196c1d386d703be 0x23f446f88ef089e))) (q (q (w 0x1f4c1e089871226 0x5b43e487bd0f52 0x32e065891d077a 0x32c1de87d31275) (w 0x8c59c8013123a 0x88c0ef40138022 0x244c47786d70342 0x3b1400940cb831a)) (q (w 0x840f540139212 0x4600880230026 0x61a009c06d03fd 0x206a011cec5034a) (w 0x234036c251094a 0x2eac1be40e781ea 0xd207cc57f0d02 0x13ec07c811b9d8a)))))))) (q (q (q (q (q (q (q (w 0x120c25087bd17b2 0x3d4128881b02da 0x4459c80e711de 0x1572073cb39011a) (w 0x46c07cc57f0582 0x8e440d84af0932 0x3d459c80e7000a 0xa442ad40e78022)) (q (w 0x2d41a1411b8af6 0x496008811b03b2 0x2c0a01dc0970075 0x2d4105877f1d8a) (w 0x283c452412b8afe 0xc0c0e3895d0616 0x78c80e81c50082 0x93c09288ef1672))) (q (q (w 0xec0bf8483052a 0xd1209ac0e70bc2 0x229411d81a712ba 0xa540928135025e) (w 0x5fc01980090256 0x39c0c985e10076 0xc2c03d41358022 0x23bc24181350112)) (q (w 0x7d40738b39024a 0x5fc004812b053a 0x46c0c9803b0066 0x1ee07385e10022) (w 0x5b427d87bd17b1 0x15741ff84110b9e 0x4ae40d84830afe 0x4d62ae8ae70b9d)))) (q (q (q (w 0x22620a6c29d03cd 0x4f46718bad02e2 0x28b41de87f1013e 0x26ac3df409f82da) (w 0x27c5de8a3082e3 0x27e47783c10ee6 0x27c48c81691155 0x5c41a8409f91de)) (q (w 0xa5418588a50216 0x46c095806902e6 0x120c09288ef0022 0x2ce403d80031036) (w 0x298c2ae411b81ce 0x4ae2bf8ec50dba 0x224185850b14c9 0x1c4181804110b6))) (q (q (w 0x23bc0f1901d038a 0x2b12038c24f1242 0x1ef406d8bd90a16 0x3b14477816d013e) (w 0x1dfc19c812b00e2 0x24840bf816f052a 0xc40d84830236 0x39c59c812500f6)) (q (w 0x75c2d440718022 0x92419c82b280f7 0x27e1de878102e6 0x6941288ec5006e) (w 0x27c33c8018806f 0x69401b80051d8a 0x4f404186328033 0xd201bc16d145a))))) (q (q (q (q (w 0x8a200ccec50032 0xdc3d84035858e 0xde0b68a2d027a 0x364475824f0389) (w 0xc0c01b409f8226 0x78c127821d038a 0x8e201bc09f0112 0x6401bc037000a)) (q (w 0x6402a409f80e2 0x25b41064019813e 0x71418183bd100e 0xd1204fc1a5048a) (w 0x75c5ac88a50f72 0x91404f87d5052a 0x27e2f080190022 0x232444c8ba910d5))) (q (q (w 0xce411e88ef0df2 0x28b40c9825102ee 0x149c18640d982da 0x273c3718e111756) (w 0x2ef445240e7803a 0x39c47785f7052a 0x141e087731672 0x1c42f0809f01b2)) (q (w 0x1a206cc0190022 0x25c0c980ff0846 0x39e0eb814c80d3 0xfe446c894111cd) (w 0x174c1d08445034e 0x18b42938d2d0b9e 0x1f243d482cb01ee 0x180c093411382da)))) (q (q (q (w 0x11141a28195045e 0x149c7da85cf16ae 0xd1208dc16d145a 0x44089811b0c5a) (w 0x39c0b98295114a 0x24743928483050a 0x36459c8069003a 0x1c400c85e1013e)) (q (w 0x17dc14a8bbc813f 0x141e087730bc2 0x1a404f88a511de 0x1c406c85e10032) (w 0x7ec1ee40199d8a 0x35c1a240698672 0x5fc14a88a5013f 0xf0403b88ef07ba))) (q (q (w 0xa540b78339114a 0x40741ee407782fe 0xce4127801100ee 0x5bc038806902de) (w 0x36c41e40198032 0x10b45e6862d00d3 0x229446f816d145a 0x640a1801100e3)) (q (w 0x422476340779672 0x20f4293814f130a 0x3fc447788df179a 0x18b407b816d145a) (w 0x1dc0a1842d114a 0x6600c80111672 0x37421680db12b9 0x5340b3407791de)))))) (q (q (q (q (q (w 0x19e1c6806681b3 0x64073c1a51815 0x234033816e8227 0x19e00c80110226) (w 0x46e18281e30389 0xde0338113006d 0xdc12280e70235 0x18b451840378032)) (q (w 0x5b4516842d0336 0x10b4183862c80cf 0x6401b8143114a 0x152c03285e8806f) (w 0x2574292873680cb 0x14942a740e781ee 0x12401580668227 0x19e3a7806c8057))) (q (q (w 0x19c4778945041d 0x4d457d88a511be 0x1ef4516853901b6 0x3d440d848302da) (w 0x23ba033c011011a 0x49e27d852517b2 0x2ae03680c10155 0x3934055894311dd)) (q (w 0x4f41f68089107a 0x2bec51680670c5a 0x21c46f88a50af6 0x15f404681a50b02) (w 0x206c2418127026a 0x2ce407a816d0f7a 0x1c2033c0110032 0x440338b390286)))) (q (q (q (w 0x11f4255868280cf 0x3dc406181b680e3 0xe641ed8595010e 0x1c456e8ba710d2) (w 0x1c1404e80c10716 0x882046c16b0a4a 0xa8471f409d9756 0x23447784e702e6)) (q (w 0x19c01b8019119e 0x3d4008816b1672 0x4a412a8174811b 0xce45b288ef119e) (w 0x5bc14a80e101d2 0x64046823902fe 0x23601b83c10022 0x1a0c03884c91749))) (q (q (w 0xe2a038c52508fa 0x2e9c1cd852307b2 0x1c6292807115ba 0x23f446f86d71225) (w 0x5b43de88a50216 0x2ce4046807111de 0x23603380110032 0x8a40e281571551)) (q (w 0x1c1406f81fd046e 0x5ac292804f013a 0x19c00c80110092 0x122027c08d0286) (w 0x50c0278b3900e2 0x19c00c8011011a 0x194095404f9d8a 0x1242033c0e32056))))) (q (q (q (q (w 0x2cd43b68fcf0272 0x14941c481d90b92 0xadc6684071808a 0x4d4208816108fe) (w 0x2ce4762855b0aba 0x1ac0978192811b 0x157c40d8003012e 0x8441ef86c1056e)) (q (w 0x3934046858115f6 0x38c0c581f71672 0x21c5ce406b80ce 0x25c01d80c1038a) (w 0x8c2046c0e3034a 0x4bc1bf8d77007a 0xf6108808d02de 0xf4052872101fd))) (q (q (w 0x6947b8403d8422 0x206c2418a0e811b 0x4bc0208003038e 0x1060b78d77052a) (w 0x42c02080891b49 0x23414a88a50616 0x2bec108803d036e 0x173c2eb85810afa)) (q (w 0x19c0fb803700d6 0x2ce4071807111de 0xf60088019009e 0x2d342418557024d) (w 0x6459c803d15e6 0x393406e403d8022 0x10602285cf11de 0x24c07f811300ed)))) (q (q (q (w 0x62c0a180410aa6 0xf408a80e31672 0x1060088019009e 0x149429c80e7102d) (w 0xf40a1804109f6 0x64008804f1672 0xdec019807c807b 0x3b1401185e9070a)) (q (w 0x15a011c0e31672 0x5cc10883390df2 0xce0b687a9145a 0xca020ccd11749) (w 0x2e9c3418041056e 0x4a2019c01d123a 0x247421983ad0f1a 0x24c0b984830672))) (q (q (w 0x2ea443b860718c6 0x28b43b988a50146 0x1240b683c1032a 0xdc01988ef00e6) (w 0x38c0fb8b391d8a 0x64027803d0046 0x318c45240238022 0x1dcc09384830126)) (q (w 0x25740b683c10f7a 0xf0a019c5250a72 0x13dc4d781a72112 0x7407b85d3174e) (w 0x50c024802b085a 0x38c01e80330046 0x640278ec51672 0x2bac33f40198022))))))) (q (q (q (q (q (q (w 0xa5400a86d08047 0x3e440d85b10906 0x60c008809700da 0x6c02a8019024a) (w 0x379c29e40158032 0xe640eb803b0057 0xffc26286e30946 0x15fc2ae81351882)) (q (w 0x542f080190022 0x4d2019c0971036 0x248a01bcafb0a7a 0xe64226856103d2) (w 0x4a41368069006e 0x128400a891d0022 0x233c04b881b04a2 0x6400d811f0672))) (q (q (w 0x2ce42f0803b0066 0x142578208806f 0x6404b8033006e 0x15459c80150bc2) (w 0x65a002c0190036 0x5ca00ac0c900f6 0x6400d8015139e 0x53c41e4015834a)) (q (w 0x248c5b686fb10ee 0xf043c5891d0022 0x6400a801b119e 0x640e581728067) (w 0x6f469d84bc806f 0x248c37c834f06a6 0x6c467816d145a 0x7b400582f70032)))) (q (q (q (w 0x23f401b820504a6 0x69404b80150066 0x6403c80050032 0x560108018800b) (w 0x6400d800500aa 0x3b447740059d8a 0xac5d5402191fa 0x18e42d88399073a)) (q (w 0x6408c8eef04a2 0x140f08163034a 0x3dc216402b8022 0x7840d286648067) (w 0x2cc0874037800a 0x640158037049a 0x140b180970bc2 0x10b407b82e88057))) (q (q (w 0x50c08c82510a22 0xde00c800502c6 0xee43b835509a5 0x56c128851105d1) (w 0x10b407b89230076 0xdc47e8921119e 0x140b181430036 0xac104802b0032)) (q (w 0xae76285e10032 0xde06481650b51 0x1401b81cb02cd 0x4400c805f0056) (w 0xce01981e4806f 0xaa401984730389 0x1784008805f006e 0x4600c80050286))))) (q (q (q (q (w 0xac37c833902cd 0xce00c801b119e 0xde00d8511018d 0x43447e802311dd) (w 0xdc129811502be 0xac0a1842d01ee 0xcc59c800503aa 0x362011c0190022)) (q (w 0x4401181970846 0x3b1401585e10032 0x72c00c4011802a 0x31a00ac01102ce) (w 0x6c008801505c6 0x260400c80050286 0x13cc0a58df6800b 0x8a43a180e1000e))) (q (q (w 0x3e124800f0356 0x244a008c28f1205 0x5646f80a10cee 0xc0c00884d310c5) (w 0x340e288fd13d2 0x48c19c81b910ee 0x28b44528173043e 0x6bc173401982da)) (q (w 0x2440df830f05b6 0x2d6448e8007126a 0x6414a81d70452 0xff41f38a010e22) (w 0x80c002804b114a 0x420c1b14019801e 0x23bc5d4896a8047 0x29f419184fb0046)))) (q (q (q (w 0x6d40d781a91212 0x23f40b68a2d114a 0x2d3457188ee8047 0x1d0c0708bbd03de) (w 0x3409182950452 0x8c1038c088057 0x19dc51082468047 0x6401580231e8e)) (q (w 0x28040078203114a 0x141f3871107fa 0x1410188a5002a 0x3d241c18daa801f) (w 0x257406282e1036a 0x21c21c843f11de 0x2d342af856115c6 0x7a003c00703de))) (q (q (w 0xdbc5634015813e 0x4400a88ef0b9a 0x28b41418303000e 0x874388816d13aa) (w 0x38407581e3038a 0x5fc14a88a50472 0x141f3800f03f6 0x5626988fc800f)) (q (w 0x6648c832f1085 0x54363856103dd 0x247400380191246 0x8e419c80eb114a) (w 0x3c0fd821d042a 0x544914007800a 0xce40a983030022 0x78c10a8239038a)))))) (q (q (q (q (q (w 0x5b451681fb043a 0x46c0078005000e 0x8b42d44007801e 0x4b40cd400f8b36) (w 0x1c46740118596 0x80c4c58912800f 0x1413183fd1402 0x1c3ba833902de)) (q (w 0x1e48e88a5000a 0x460b68a2d0021 0x4600880a11039 0x9f412e83d1008d) (w 0x563c08807057a 0x244c008c0110009 0x612003c007114a 0x1a00cc1c3146e))) (q (q (w 0x1a2400a40078402 0x8e0ac8350802b 0xae48a8dd51199 0x3ba019c1af19e9) (w 0x35c00f403788ca 0x7c0d780368077 0x3f430b883d10b6 0x28b43d988ef085a)) (q (w 0x14003814302da 0x1c0a180a911be 0x18fc0154037800a 0x2a41de878111ba) (w 0xdc0088143000a 0x1401b8ad3000e 0x1e740024007914a 0xb7a008c3bd0f02)))) (q (q (q (w 0x1184003402b8482 0xa540a18248806f 0x214407e82dd022e 0x36fc4c387730066) (w 0x28401b86430782 0x13ca019c007000a 0x92400787431656 0x440d5801903f6)) (q (w 0x42c0cd88ef0286 0xb2c4c380f701fa 0xcc31e80050782 0x249a007c8a5000e) (w 0x2e54131825b002a 0x561c083bd078e 0xd40e281b902e5 0xc1401d815305fe))) (q (q (w 0x66c0a18ab3119e 0x5b45168ce311de 0x403c002800f0596 0x16c0004019800a) (w 0x1ea451689c3007e 0x36c421400182da 0x24d416b8701121e 0x2d3410184830496)) (q (w 0x1d840a980ad03f2 0x141f387ff0782 0xec07e885b01ee 0xb2c08381030002) (w 0x5b4516819b0286 0x5449188cf123a 0x28b467188ef0bca 0x403c46f800502da))))) (q (q (q (q (w 0x1400780070032 0x1c32180070c7a 0x1e32a882c8003 0x1e2c1e38e1d04c9) (w 0x4452400f8782 0x73407b840c8003 0x56227813b1016 0x12ca00cce1d2079)) (q (w 0x1cc4394403397aa 0xd606681550e1a 0x11a201bc4690001 0x247400280011542) (w 0xf60798a5c8077 0xc8a01fc63d0075 0x51435f83f30ade 0x23f40098877028e))) (q (q (w 0x244c21080fb006a 0x5b43d4890910b6 0x2a416a84d905f6 0x22a009c0a10276) (w 0x10841d381090196 0x28b448488ef1226 0x5b43e487bd0f52 0x284054813b019a)) (q (w 0x14000803f0026 0x17c764401391be 0x1be2009c0010026 0x5b44ea848d0066) (w 0x96c491890910b6 0x11a446f82fb078e 0x13dc22284dc8067 0x10609f852515ba)))) (q (q (q (w 0x181c045808310ed 0x23bc41e83a70212 0x2a4066816d0f52 0x10400280a10276) (w 0xf1c07b82611226 0x14234801b0276 0xfc009803311be 0x4e01d8001000a)) (q (w 0x1c02019c1810495 0xb2c03f80d501a6 0x1061f387ff085a 0x11606780d10da1) (w 0x11e346868b20ad 0xa5424186d1078e 0x2e2400181011036 0x5b44ea804d0842))) (q (q (w 0x242405481430142 0xd447e40499242 0xa5433e80470b9a 0x2e24001800b0202) (w 0x275416a804d0842 0xf04050813b02da 0x12448480a90286 0x10dc2e740039242)) (q (w 0x1a0437584c507d6 0x19ec01780b50afe 0x20ec02188748017 0xbe47d86550176) (w 0x1b644fa87f50579 0x2bb408684f313e2 0x19ec005802f0042 0x5b43d481310006))))))))) (q (q (q (q (q (q (w 0x3dc05083c10f16 0x248405481430276 0x446f8923000a 0xdc009803f0076) (w 0x12e4315861a8007 0x6443808493072a 0x350469c87930eca 0x387433e825704b6)) (q (w 0x1d44019400b8f16 0x19f412b8d3903a6 0x179c13a40218ec2 0x644380866f09b6) (w 0x1643b2800b0496 0x19f40108d3902aa 0x1d840b68a2d0336 0xf9c3ff83bd100e))) (q (q (w 0x1141e0878b1c3a 0x244c005c6890082 0x1fa010c0a11242 0x1d40058041008a) (w 0x1b0c01088dd11ca 0x4c01f80370006 0x192c00082d5000a 0x2acc01b40018076)) (q (w 0x600080050c7e 0x12001c10500c1 0x12005c91d1542 0xe9c01140138096) (w 0x1be45cf88448043 0x50c11540238caa 0x14412819b01ee 0x140508001004e)))) (q (q (q (w 0x4ea013c001004e 0x1445288df0c5a 0x5b45168026805f 0x3dc26a402f805e) (w 0x18bc14a82b7068a 0xe4437186e10266 0xce00080050062 0xd60008525014d)) (q (w 0xba019c3390065 0x1441e040378c86 0xbc31f80108077 0xfe0968052805f) (w 0x23bc020c28b0009 0x11605082348087 0xf0409d805111b9 0x840024047800a))) (q (q (w 0x110c04484de8043 0x12024c2950aa2 0x12e489803b8076 0x6c45280370c5a) (w 0x3c4099402f805e 0x1ce4416403781ca 0x2334085803a809b 0x55404d404f9132)) (q (w 0x1841658455153a 0x42c3ed87d1085a 0x232c46888d51192 0xfc01d40559132) (w 0x232446a804f11de 0x1444c88cb119a 0x74400b82da807f 0x3c4ea84f4802f))))) (q (q (q (q (w 0x22ac44d88ad1716 0x2dbc48d400f9142 0xec48c890711f6 0x286c01040578216) (w 0x1443f387bf104a 0x262010c0050216 0x14293801d0ece 0x10ea028c02f0002)) (q (w 0x166000802f055a 0x14cc18485870ded 0xbc000803d012a 0x42c480be80b7) (w 0xf7c024405f8292 0x14ec24740498d2e 0xbc0f885e90de6 0x12030c00103ee))) (q (q (w 0x76448e88df008a 0x1160178001026e 0x41fc1208aa10fd5 0xef41e082cb0f02) (w 0x1402288ef0216 0x11631e890900b6 0x10e022805f0085 0x14ec58183b10091)) (q (w 0x3403189fb01fe 0x4c000902b005e 0x152c2f480650222 0x1692009c5e10002) (w 0x3fc25a81f30826 0x1b3c0ec802d166a 0x116000818b005e 0x1e0448a85970de1)))) (q (q (q (w 0x23bc08583bd0076 0x4c00285e1008a 0x44402540138086 0x10c00080130292) (w 0x342df811c8027 0x2cd4022815d01fe 0x150401786cf005a 0x42f0818b03ee)) (q (w 0x244c01088de805b 0x18401688ef0c7e 0x233c02185e10026 0x42c1a24013914a) (w 0x17d405b88ef052a 0x18441cf8415098e 0x2ff420f85330d2e 0xc240e286ed03b6))) (q (q (w 0x4017803d2056 0x231405782868043 0x14b409b8bb91bae 0x23ba016c005005e) (w 0x23542b3802d00aa 0x4c00288cb1192 0x247400a88de805b 0x56002802f026e)) (q (w 0x5401ec28b11dd 0x840168909000a 0x14b46a740158c7a 0x152c2f486f3039e) (w 0x40fb802f0062 0xf1c4d68b5a8043 0x237c1fe87a70152 0x13dc1d089231a6e)))))) (q (q (q (q (q (w 0xbc296804701ee 0x18fc00283bd0f02 0x8401f85e10042 0x4c00a85e10022) (w 0x23bc145804e8023 0x229400280150022 0x4440b280388023 0x1416c801381ee)) (q (w 0x5614a800103b2 0x346348af10011 0x23340e88015118a 0x40ec802f000a) (w 0x5605084de8013 0x11c405f86d50cc5 0x36fc0a182550c02 0x137c1f285ef0d62))) (q (q (w 0x1400a8f3111ca 0xa542ac86870722 0x4c2f08001166a 0x459a839103b2) (w 0x2cd400480990bc2 0x17840008391047a 0x2623080050022 0x24006814101fd)) (q (w 0xbc00081d9166a 0x2462004c4610bc2 0x3608580850076 0x42c006803b120d) (w 0x44230800911de 0xa2c4674009914a 0xa447788a5000a 0x17840008009001b)))) (q (q (q (w 0xaf2004c01108c2 0x741de87810066 0x178400280990002 0x4c31f80bc8027) (w 0xf400283bd0f02 0x442308005119e 0xb2a009c8a50012 0x6448d40158056)) (q (w 0xef43c088fb0242 0x400b80048033 0x6448340178e22 0x540818107002e) (w 0x1b6c15e825704b6 0x233c02b88ef1242 0xf9c38883bd0f02 0x118400280090026))) (q (q (w 0x20405c40158022 0xb2c12a80f7018a 0x5440d1807f0cfa 0x2d8c3b1805310ce) (w 0x13ec513844500b2 0x19543e887db105a 0x22ac456889f001e 0xf0400a88991142)) (q (w 0x140048013077a 0x26008802f0002 0x24007cb97004d 0xbc0d3817c8013) (w 0x3ea434185ce8023 0xbc000852703b2 0x5608a80708027 0x2264418810b0805))))) (q (q (q (q (w 0x104026401791de 0xf0400288ef002e 0x4e2bf8012802f 0x20c44358bb51191) (w 0x6432a883c8033 0x4c0028b8b145a 0x11842f080170722 0x440178a410002)) (q (w 0xa2c45240118012 0x140d8805d11de 0x4e004802f0002 0x233c009863d0161) (w 0x4c4674017800a 0x9400a80fe8027 0xbc1c486cf166a 0x12a00ac0010316))) (q (q (w 0x5447780070216 0x1400b85e10012 0x2a003c8cf0026 0x10640114015806a) (w 0x2400a802f000a 0x1c46780130022 0xb9c83f4007802e 0x23bc039808f1686)) (q (w 0x5c00983c1000e 0x40064007800a 0x5c00385e10022 0x234450c886a801b) (w 0xe842418a6f1856 0x3dc2938d2d09e6 0x23240e8803b11de 0x233446a88d3009e)))) (q (q (q (w 0x4e01780051132 0x4c028863f0015 0x29241f387e5001a 0x4400b800715ca) (w 0xc03f400b8012 0x104455889f115a 0x4c00588ef00e6 0xf9c52487e5001a)) (q (w 0x1400b800715ca 0xe00780110012 0xc0c10380370389 0xc0d78001000a) (w 0x7c0014007805e 0x41fc32182e68013 0x1cc0478b431b7e 0x1bc00283c111de))) (w 0xbc00d81b3000e 0x80030012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h16 h31 h53 h55 h59 h61 h79 h92 h95 h117 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3840,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),(R (R Z1903 u97 97) u117 117),Z2647⟩,⟨⟨Z288,Z4017,Z288,Z288⟩,Z1224,Z2063,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,(R u92 Z1436 92),Z2227,Z3318⟩,⟨Z704,Z1606,Z2359,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R Z2697 u114 114)⟩,⟨⟨(R u15 Z320 15),Z4041,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1251,Z2097,Z3003⟩,⟨⟨(R Z561 u79 79),(R (R Z4160 u53 53) u117 117),(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1470 u31 31) u61 61),Z2253,Z3395⟩,⟨(R (R u15 Z750 15) u31 31),Z1746,Z2379,Z3670⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,Z1135,(R u119 Z2003 119),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R u18 Z1293 18),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z613,Z1504,Z2276,Z3489⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),(R Z2458 u16 16),Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3938,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1190,Z2039,Z2901⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),(R Z2193 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z653,Z1530,Z2329,Z3543⟩,⟨Z961,(R u98 Z1838 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3860,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1046 u17 17) u53 53),(R u34 Z1916 34),Z2664⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,Z1228,Z2070,Z2966⟩,⟨⟨(R u15 Z530 15),(R (R Z4136 u53 53) u117 117),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u92 Z1440 92),Z2231,Z3324⟩,⟨Z718,(R (R (R Z1631 u16 16) u28 28) u31 31),Z2364,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z1962,Z2768⟩,⟨⟨Z332,Z4047,Z332,Z332⟩,Z1265,Z2109,(R Z3016 u114 114)⟩,⟨⟨Z569,Z4164,Z569,Z569⟩,Z1479,Z2257,Z3424⟩,⟨Z817,(R Z1768 u33 33),(R u63 Z2388 63),Z3686⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3922,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2014,(R u119 (R Z2855 u117 117) 119)⟩,⟨⟨Z405,Z4069,Z405,Z405⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3197⟩,⟨(R u15 Z621 15),Z1509,(R Z2297 u61 61),Z3496⟩,⟨Z922,Z1799,Z2474,Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3945,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1199,Z2045,Z2922⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1393 u95 95) u123 123),Z2200,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z665 u79 79),Z1535,Z2333,Z3560⟩,⟨(R Z966 u81 81),Z1850,Z2604,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R u98 Z1932 98),Z2681⟩,⟨⟨(R u15 Z309 15),Z4031,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1232,Z2083,Z2978⟩,⟨⟨Z542,Z4140,Z542,Z542⟩,(R u92 Z1445 92),Z2239,Z3333⟩,⟨Z722,(R u92 Z1649 92),Z2369,Z3633⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,(R u82 Z1114 82),(R Z1982 u55 55),Z2794⟩,⟨⟨(R Z350 u79 79),Z4053,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1274,(R Z2115 u97 97),(R Z3092 u59 59)⟩,⟨Z592,(R (R Z1495 u95 95) u125 125),Z2262,Z3458⟩,⟨Z821,Z1779,(R u63 Z2396 63),Z3697⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3928,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u119 Z1171 119),Z2020,(R Z2881 u55 55)⟩,⟨⟨(R u1 Z421 1),Z4075,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R u82 Z1329 82) 92),(R u98 Z2158 98),(R Z3201 u61 61)⟩,⟨(R u15 Z631 15),Z1514,Z2307,Z3517⟩,⟨Z935,(R u34 Z1813 34),(R Z2483 u111 111),Z3756⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3951,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2053,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R u92 Z1425 92),(R Z2218 u111 111),(R u63 Z3268 63)⟩,⟨(R Z670 u79 79),Z1540,Z2343,Z3578⟩,⟨(R u18 Z973 18),(R (R Z1875 u33 33) u53 53),(R (R Z2620 u55 55) u59 59),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u98 Z1942 98),Z2692⟩,⟨⟨Z316,Z4035,Z316,Z316⟩,Z1239,Z2091,Z2994⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,Z1453,Z2243,Z3341⟩,⟨(R (R u15 Z746 15) u16 16),(R u98 Z1735 98),Z2375,Z3642⟩⟩,⟨⟨⟨Z172,Z3909,Z172,Z172⟩,(R u82 Z1121 82),(R u119 Z1987 119),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R Z377 u16 16),Z4059,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1283 u81 81),(R u34 Z2122 34),Z3111⟩,⟨(R u92 Z597 92),Z1500,Z2268,Z3464⟩,⟨(R Z825 u79 79),Z1789,(R u63 (R u15 Z2402 15) 63),Z3718⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3934,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1186,Z2027,(R u119 Z2889 119)⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1362 u28 28) u31 31),Z2170,Z3222⟩,⟨Z643,Z1525,(R Z2324 u111 111),Z3536⟩,⟨(R Z941 u17 17),(R u98 Z1828 98),(R Z2487 u128 128),Z3762⟩⟩,⟨⟨⟨Z276,Z3957,Z276,Z276⟩,Z1216,Z2057,Z2948⟩,⟨⟨(R u15 Z513 15),Z4124,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u92 Z1429 92),(R (R Z2222 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨(R Z695 u16 16),Z1546,Z2354,Z3593⟩,⟨(R u82 Z1008 82),Z1887,(R u119 Z2632 119),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1905,Z2652⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,Z1225,Z2064,(R Z2962 u123 123)⟩,⟨⟨(R u15 Z524 15),Z4131,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u92 Z1437 92),Z2228,Z3319⟩,⟨Z707,(R (R Z1628 u28 28) u31 31),Z2361,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u98 Z1950 98),(R Z2699 u114 114)⟩,⟨⟨Z323,Z4044,Z323,Z323⟩,(R Z1256 u17 17),Z2102,Z3004⟩,⟨⟨(R Z563 u79 79),(R (R Z4161 u53 53) u117 117),(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1471 u31 31) u61 61),Z2254,Z3399⟩,⟨Z814,Z1752,Z2380,Z3680⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,Z1141,(R Z2006 u111 111),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z402,Z4064,Z402,Z402⟩,(R u18 Z1296 18),(R u34 Z2134 34),Z3177⟩,⟨Z618,Z1506,Z2281,Z3491⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R Z2459 u16 16),Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3939,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1191,Z2041,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4111,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1369 92),(R Z2195 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z654,Z1532,Z2330,Z3546⟩,⟨Z963,(R u98 Z1839 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3774⟩⟩⟩,⟨⟨⟨⟨Z88,Z3861,Z88,Z88⟩,(R (R Z1048 u17 17) u53 53),(R u34 Z1917 34),Z2665⟩,⟨⟨(R u15 Z302 15),Z4025,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1229,Z2076,Z2968⟩,⟨⟨(R u15 Z531 15),Z4137,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u92 Z1441 92),Z2233,Z3325⟩,⟨Z719,(R u92 Z1643 92),Z2365,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),Z1965,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,Z1267,(R Z2111 u97 97),(R Z3017 u114 114)⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,Z1481,Z2258,Z3434⟩,⟨Z818,(R Z1769 u33 33),(R u63 Z2390 63),Z3688⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3923,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2016,Z2859⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,(R u82 Z1323 82),(R u98 Z2152 98),(R Z3198 u61 61)⟩,⟨(R u15 Z622 15),Z1510,(R Z2299 u61 61),Z3498⟩,⟨Z924,(R u34 Z1800 34),Z2476,Z3741⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3946,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1200,Z2046,Z2932⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,(R u92 Z1421 92),Z2205,(R u63 Z3265 63)⟩,⟨(R Z666 u79 79),Z1536,Z2339,Z3572⟩,⟨(R Z967 u81 81),Z1852,(R (R Z2615 u55 55) u59 59),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1071 u81 81) u117 117),(R u98 Z1936 98),Z2682⟩,⟨⟨Z310,Z4032,Z310,Z310⟩,Z1233,(R Z2086 u33 33),(R Z2990 u50 50)⟩,⟨⟨Z546,(R (R Z4153 u53 53) u117 117),Z546,Z546⟩,(R u92 Z1446 92),Z2240,Z3335⟩,⟨Z723,(R (R Z1656 u95 95) u128 128),Z2370,Z3635⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u82 Z1115 82),(R Z1983 u55 55),Z2795⟩,⟨⟨(R Z351 u79 79),Z4054,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1277,(R Z2116 u97 97),(R (R Z3093 u28 28) u59 59)⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),Z2265,Z3460⟩,⟨Z822,Z1780,(R u63 (R u15 Z2398 15) 63),Z3704⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3929,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),Z2021,(R Z2883 u55 55)⟩,⟨⟨(R u1 Z423 1),Z4077,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R u98 Z2160 98),(R Z3202 u61 61)⟩,⟨(R u15 Z632 15),Z1515,Z2309,Z3519⟩,⟨Z936,(R u34 Z1814 34),(R (R Z2484 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z244,Z3952,Z244,Z244⟩,Z1211,Z2054,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z509 u66 66),Z4121,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1426 92),(R (R Z2219 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨Z671,Z1541,Z2344,Z3579⟩,⟨(R u18 Z983 18),(R (R Z1877 u33 33) u53 53),(R u119 Z2621 119),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z2693⟩,⟨⟨(R u15 Z317 15),Z4038,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1242,Z2093,Z2995⟩,⟨⟨Z558,Z4157,Z558,Z558⟩,Z1455,Z2247,Z3351⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1736 98),Z2376,Z3644⟩⟩,⟨⟨⟨Z173,Z3912,Z173,Z173⟩,Z1126,(R u119 Z1990 119),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R Z378 u16 16),(R (R Z4060 u53 53) u117 117),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1285 u81 81),(R u34 Z2125 34),(R u92 Z3112 92)⟩,⟨(R u92 Z599 92),Z1501,Z2269,Z3465⟩,⟨(R Z826 u79 79),Z1790,Z2435,Z3719⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3935 u53 53) u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1187,Z2028,(R u119 Z2891 119)⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2174,Z3223⟩,⟨Z650,Z1527,(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨Z948,(R u98 Z1829 98),Z2488,Z3763⟩⟩,⟨⟨⟨Z281,Z3958,Z281,Z281⟩,Z1217,Z2058,Z2958⟩,⟨⟨(R u15 Z517 15),Z4127,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u92 Z1430 92),Z2223,(R u63 Z3273 63)⟩,⟨Z699,Z1547,Z2356,Z3596⟩,⟨(R u82 Z1009 82),Z1893,(R u119 Z2633 119),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u34 Z1906 34),Z2655⟩,⟨⟨(R Z296 u66 66),Z4022,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1226,Z2065,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u15 Z525 15),Z4132,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u92 Z1438 92),Z2229,Z3320⟩,⟨Z712,(R (R (R Z1629 u16 16) u28 28) u31 31),Z2362,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1095 18),Z1955,Z2753⟩,⟨⟨Z329,(R (R Z4045 u53 53) u117 117),Z329,Z329⟩,(R Z1260 u17 17),Z2103,(R Z3013 u114 114)⟩,⟨⟨(R Z564 u79 79),Z4162,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1473 u31 31) u61 61),Z2255,Z3412⟩,⟨Z815,Z1754,Z2381,Z3683⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3917,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2011,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z403,Z4067,Z403,Z403⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3194⟩,⟨(R u15 Z619 15),Z1507,Z2283,Z3493⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),(R Z2460 u16 16),Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3943,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1192,Z2042,Z2912⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1370 92),(R Z2196 u59 59),(R Z3229 u128 128)⟩,⟨Z663,Z1533,Z2331,Z3553⟩,⟨(R Z964 u81 81),(R u98 Z1840 98),Z2594,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1051,(R u34 Z1922 34),(R Z2670 u50 50)⟩,⟨⟨(R u15 Z305 15),(R (R Z4029 u53 53) u117 117),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1230,Z2077,Z2969⟩,⟨⟨Z536,Z4138,Z536,Z536⟩,(R u92 Z1443 92),Z2235,Z3327⟩,⟨Z720,(R u92 Z1644 92),Z2367,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z1971,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z336,Z4049,Z336,Z336⟩,Z1268,(R Z2112 u97 97),Z3071⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4167,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1490,Z2259,Z3437⟩,⟨Z819,(R Z1770 u33 33),(R u63 (R u15 Z2392 15) 63),Z3691⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,(R u119 Z1159 119),Z2017,Z2878⟩,⟨⟨(R u1 Z417 1),Z4073,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 (R u82 Z1325 82) 92),(R u98 Z2154 98),(R Z3199 u61 61)⟩,⟨Z628,Z1512,(R Z2300 u61 61),Z3500⟩,⟨Z926,(R u34 Z1801 34),Z2479,Z3745⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3949,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1202,Z2051,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z484 u2 2),Z4118,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u92 Z1423 92),Z2211,(R u63 Z3266 63)⟩,⟨(R Z667 u79 79),Z1538,Z2341,Z3574⟩,⟨Z970,Z1854,(R (R Z2616 u55 55) u59 59),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1072 u81 81) u117 117),(R u98 Z1937 98),Z2690⟩,⟨⟨(R u15 Z314 15),Z4033,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1235,(R Z2088 u33 33),(R Z2991 u50 50)⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,Z1447,Z2241,Z3337⟩,⟨(R u15 Z735 15),(R u34 Z1723 34),Z2371,Z3639⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R u82 Z1119 82),(R Z1984 u55 55),Z2799⟩,⟨⟨(R Z352 u79 79),Z4055,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1280,Z2117,(R (R Z3094 u28 28) u59 59)⟩,⟨(R u92 Z594 92),(R (R Z1497 u95 95) u125 125),Z2266,Z3462⟩,⟨Z823,Z1781,(R u63 Z2399 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3930,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,Z2025,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4078,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R u98 Z2161 98),Z3220⟩,⟨(R u15 Z633 15),Z1516,Z2320,Z3524⟩,⟨(R Z938 u17 17),(R u98 Z1826 98),(R (R Z2485 u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3955,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1213,Z2055,Z2946⟩,⟨⟨(R Z510 u66 66),Z4122,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u92 Z1427 92),(R Z2220 u123 123),(R u63 Z3270 63)⟩,⟨Z679,Z1542,Z2345,Z3589⟩,⟨(R u92 (R u82 Z998 82) 92),Z1880,Z2623,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1081 18),(R u98 Z1944 98),(R Z2695 u114 114)⟩,⟨⟨(R u15 Z318 15),Z4039,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1247,Z2094,Z2997⟩,⟨⟨(R Z559 u79 79),(R (R Z4158 u53 53) u117 117),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1464,Z2250,Z3375⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1739 98),Z2377,Z3651⟩⟩,⟨⟨⟨Z174,(R (R Z3913 u53 53) u117 117),Z174,Z174⟩,Z1129,(R u119 Z1996 119),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z396,Z4061,Z396,Z396⟩,(R Z1286 u81 81),(R u34 Z2126 34),(R u92 Z3113 92)⟩,⟨(R u92 Z610 92),Z1502,Z2273,Z3467⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,Z2446,Z3722⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3936,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1188,Z2031,(R u119 Z2895 119)⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2179,(R (R Z3224 u125 125) u128 128)⟩,⟨Z651,Z1528,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨Z949,(R u98 Z1836 98),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3764⟩⟩,⟨⟨⟨Z282,Z3959,Z282,Z282⟩,Z1222,Z2059,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u15 Z518 15),(R (R Z4128 u53 53) u117 117),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u92 Z1432 92),Z2224,(R u63 Z3274 63)⟩,⟨Z700,Z1551,Z2357,Z3602⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z1899 u97 97) u117 117),(R u119 Z2639 119),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R u34 Z1910 34),Z2656⟩,⟨⟨(R Z298 u66 66),Z4023,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2067,Z2965⟩,⟨⟨(R u15 Z529 15),Z4135,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u92 Z1439 92),Z2230,Z3321⟩,⟨Z713,(R (R Z1630 u16 16) u31 31),Z2363,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z1958,Z2767⟩,⟨⟨Z330,Z4046,Z330,Z330⟩,Z1262,Z2106,(R Z3015 u114 114)⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1478,Z2256,Z3422⟩,⟨Z816,Z1763,(R u63 Z2385 63),Z3684⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2013,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z404,Z4068,Z404,Z404⟩,(R u92 (R u82 Z1316 82) 92),(R u98 Z2148 98),Z3195⟩,⟨(R u15 Z620 15),Z1508,Z2285,Z3495⟩,⟨Z917,(R Z1798 u97 97),Z2472,Z3737⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3944,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1197,Z2044,Z2921⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1375 92),Z2198,(R u63 Z3235 63)⟩,⟨Z664,Z1534,Z2332,Z3559⟩,⟨(R Z965 u81 81),(R u98 Z1841 98),Z2598,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1057,(R u34 Z1924 34),Z2678⟩,⟨⟨(R u15 Z308 15),Z4030,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1231,Z2080,Z2977⟩,⟨⟨Z541,Z4139,Z541,Z541⟩,(R u92 Z1444 92),Z2236,Z3328⟩,⟨Z721,Z1646,Z2368,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),(R Z1979 u55 55),Z2793⟩,⟨⟨(R Z348 u79 79),Z4050,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1273,(R Z2114 u97 97),Z3085⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1494 u95 95),Z2261,Z3445⟩,⟨Z820,Z1777,(R u63 Z2394 63),Z3696⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3925,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u119 Z1168 119),Z2019,(R Z2880 u55 55)⟩,⟨⟨(R u1 Z420 1),(R (R Z4074 u53 53) u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 (R u82 Z1328 82) 92),(R u98 Z2157 98),(R Z3200 u61 61)⟩,⟨(R u15 Z630 15),Z1513,(R Z2302 u61 61),Z3505⟩,⟨Z934,(R u34 Z1810 34),(R (R Z2482 u111 111) u128 128),Z3749⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3950,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1205,Z2052,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z486,(R (R Z4119 u53 53) u117 117),Z486,Z486⟩,(R u92 Z1424 92),(R (R Z2217 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨(R Z668 u79 79),Z1539,Z2342,Z3575⟩,⟨(R u18 Z971 18),Z1867,(R (R Z2619 u55 55) u59 59),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1075 u81 81) u117 117),(R u98 Z1938 98),Z2691⟩,⟨⟨(R u15 Z315 15),Z4034,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1236,(R Z2089 u33 33),Z2992⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,Z1452,Z2242,Z3339⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2374,Z3641⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3908,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1120 82),Z1985,(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,(R Z1282 u81 81),(R u34 Z2119 34),(R (R Z3096 u28 28) u59 59)⟩,⟨Z595,(R (R Z1499 u95 95) u125 125),Z2267,Z3463⟩,⟨(R Z824 u79 79),Z1782,(R u63 (R u15 Z2401 15) 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3931,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1184,Z2026,(R u119 Z2888 119)⟩,⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1355,(R u98 Z2163 98),Z3221⟩,⟨(R u15 Z634 15),Z1519,(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨(R Z940 u17 17),(R u98 Z1827 98),(R (R Z2486 u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨Z275,(R (R Z3956 u53 53) u117 117),Z275,Z275⟩,Z1214,Z2056,Z2947⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,(R u92 Z1428 92),(R (R Z2221 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨(R Z694 u16 16),Z1545,Z2349,Z3591⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1882,(R u119 Z2626 119),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R Z2696 u114 114)⟩,⟨⟨Z319,Z4040,Z319,Z319⟩,Z1248,Z2096,Z2998⟩,⟨⟨(R Z560 u79 79),(R (R Z4159 u53 53) u117 117),(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1469 u31 31) u61 61),Z2252,Z3382⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2378,Z3661⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,Z1132,(R u119 Z2000 119),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1288,(R u34 Z2128 34),(R u92 Z3117 92)⟩,⟨(R u92 Z611 92),Z1503,Z2275,Z3488⟩,⟨(R u82 Z906 82),(R Z1793 u97 97),Z2456,Z3724⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3937,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1189,Z2034,Z2897⟩,⟨⟨(R u65 Z443 65),(R (R Z4109 u53 53) u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2191 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨Z652,Z1529,(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨Z960,(R u98 Z1837 98),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3765⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,Z1223,Z2060,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u15 Z519 15),Z4129,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u92 Z1433 92),Z2226,Z3317⟩,⟨Z701,Z1552,Z2358,Z3613⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z1901 u97 97) u117 117),(R Z2644 u123 123),Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
