import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570397 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953878499386) (lf 155655) (lf 155655)) (lf 15637749897) (lf 58829979607051) (lf 140753663525072)) (node (lf 11745222795) (lf 1466419) (lf 120410953375891) (lf 3187075)) (node (lf 88520954929289) (lf 35737953558569) (lf 136903762043033) (lf 3547567)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 128108608413863) (lf 3539313))) (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 5436448781) (lf 1099011914909499570)) (node (lf 1812127763) (lf 102816619585683) (lf 16443416787) (lf 3359007)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 122610379350171) (lf 3277139)) (node (lf 4362346525) (lf 106115490054304) (lf 132506789404873) (lf 3359103))) (node (node (node (lf 1812062219) (lf 1917034) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 183623811153990) (lf 13872528070710125199448)) (node (lf 7748434236364146507923) (lf 12685058227) (lf 122610110882003) (lf 3244331)) (node (lf 102814874558603) (lf 33539064487979) (lf 121510733455517) (lf 3375457)) (node (lf 30239724199943) (lf 6912794631) (lf 1630362445917274154) (lf 133051108442136))) (node (node (lf 10537246859) (lf 1360112928808026126) (lf 50033618231379) (lf 1153058409375531192)) (node (lf 5838921751) (lf 1396146674501828646) (lf 5973401685) (lf 3424567)) (node (lf 86322065875085) (lf 846779546229620890) (lf 63229100089443) (lf 3211625)) (node (lf 819750800968704134) (lf 14027399367) (lf 130307900154029) (lf 1425454)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 129206375243915) (lf 64329148555347)) (node (lf 10805698697) (lf 32439284424723) (lf 1089988771796639890) (lf 3285391)) (node (lf 119307280507017) (lf 66524279136281) (lf 977398781112287384) (lf 3260741)) (node (lf 1812127759) (lf 851282596235411612) (lf 1044962122311188646) (lf 3277173))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 129205167055019) (lf 15906480331) (lf 66528306159669)) (node (lf 5570256915) (lf 837769598330101906) (lf 14564368533) (lf 3490079)) (node (lf 1946378251) (lf 136901614280857) (lf 999920078253867210) (lf 3424599)) (node (lf 12953329821) (lf 140750441873568) (lf 136905372803273) (lf 3473791))) (node (node (node (lf 5033385995) (lf 2031736) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 1712209) (lf 141303956283609)) (node (lf 954862087250813074) (lf 12416622741) (lf 122610110881943) (lf 3457327)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 121510666272924) (lf 3490145)) (node (lf 10847144907794660253702) (lf 118210990497927) (lf 129758144512202) (lf 102265050841116))) (node (node (lf 112711552835723) (lf 11745443982) (lf 50033618214931) (lf 2105473)) (node (lf 100615582834823) (lf 101717107957927) (lf 5973401625) (lf 3359035)) (node (lf 121508719730843) (lf 35738222026797) (lf 133606435250403) (lf 3441003)) (node (lf 1035927981531652230) (lf 14564335817) (lf 131957301805228) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 131954281152576) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 128656552321162) (lf 1666395090623021106)) (node (lf 14027071625) (lf 11289920813158069854226) (lf 5973385299) (lf 3449251)) (node (lf 119309428007061) (lf 66524816023577) (lf 51133398278171) (lf 3162443)) (node (lf 157231907782670) (lf 35737953509409) (lf 66528037642343) (lf 3375481))) (node (node (node (lf 10268778631) (lf 128658296356966) (lf 10268778631) (lf 10268778631)) (lf 1053944579064430763) (lf 14027432077) (lf 136905641320629)) (node (lf 12013707411) (lf 3825639475) (lf 1761367) (lf 3227941)) (node (lf 3959644179) (lf 136901614182553) (lf 999919527894007962) (lf 3211609)) (node (lf 160532187676712) (lf 1745101) (lf 1117024664621465800) (lf 100065759117336))) (node (node (lf 13624254603) (lf 1062952877763674252) (lf 7583965257) (lf 136905641107641)) (node (lf 1677910023) (lf 16443154581) (lf 118211661586583) (lf 3211569)) (node (lf 981886983818403978) (lf 103916399648939) (lf 6241853521) (lf 3309923)) (node (lf 127005338443943) (lf 126457260597382) (lf 129207784521898) (lf 126454307012636))) (node (node (lf 112711552966797) (lf 62125695688749) (lf 12470512451469814947858) (lf 1056881)) (node (lf 118209782145159) (lf 101167352135846) (lf 8120901705) (lf 3277117)) (node (lf 121506572181645) (lf 11658617006051033448476) (lf 1892455) (lf 3244397)) (node (lf 3825606697) (lf 15638012041) (lf 13577380161132188991536) (lf 133053121708086)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 10994736881380184383498) (lf 6241755211) (lf 133605898215603)) (node (lf 114359947870348) (lf 133602945179827) (lf 7852466261) (lf 3383707)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 1558296054712647706) (lf 3457359)) (node (lf 270365) (lf 106115557171361) (lf 13282160193960348811304) (lf 3539321))) (node (node (node (lf 13490135177) (lf 1884262) (lf 13490135177) (lf 13490135177)) (lf 3288703019) (lf 8707854109071898132620) (lf 136355885252788)) (node (lf 14161207443) (lf 3825639445) (lf 1540279456911474758) (lf 3162407)) (node (lf 6107389979) (lf 9150418326558640242840) (lf 6241869853) (lf 3490139)) (node (lf 12081004712) (lf 6912811079) (lf 1925227) (lf 119856968712216))) (node (node (lf 11476885643) (lf 25841409253391) (lf 16174948557) (lf 1153058410180968664)) (node (lf 3691175955) (lf 31339772796951) (lf 972895731106496662) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 1585337443753328672) (lf 3457383)) (node (lf 100617059360903) (lf 7047028807) (lf 1639370194860736556) (lf 136349911810076))) (node (node (lf 122891) (lf 62126769446957) (lf 118211795902611) (lf 17249018049)) (node (lf 1253401) (lf 100617260679318) (lf 136903762043093) (lf 3440961)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 1612345848116068390) (lf 3375473)) (node (lf 11342766217) (lf 7181279307) (lf 141303419347153) (lf 117660227125306))))) (node (node (node (node (node (lf 141838208024582) (lf 133053390143546) (lf 141838208024582) (lf 141838208024582)) (lf 1044936279962468488) (lf 12175328519691929477130) (lf 140753663492304)) (node (lf 11745222791) (lf 32439284441139) (lf 133605092909203) (lf 3195139)) (node (lf 101715631349911) (lf 35737953558553) (lf 136903762026649) (lf 3178821)) (node (lf 2214813719) (lf 864795044787683500) (lf 127008828350631) (lf 3391859))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 7315628109) (lf 133605831098546)) (node (lf 3422740499) (lf 133603213631667) (lf 14295916693) (lf 3408159)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 122610245066955) (lf 3293523)) (node (lf 4362346521) (lf 140750441906360) (lf 132506789404841) (lf 3383707))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 183623811153934) (lf 13872528070710125199416)) (node (lf 86321931657363) (lf 12148170901) (lf 119311441748167) (lf 3309867)) (node (lf 120407060603019) (lf 33539064487963) (lf 121510733389981) (lf 3408225)) (node (lf 56628540203047) (lf 56630687883271) (lf 1630361895557480490) (lf 136349643374616))) (node (node (lf 11610988683) (lf 96218744414351) (lf 63227757764691) (lf 3129472)) (node (lf 84023517546404981246148614) (lf 1396146674501828630) (lf 66526426882133) (lf 3473719)) (node (lf 103914386186389) (lf 102816283967642) (lf 194620672491619) (lf 3342697)) (node (lf 1035927981531660455) (lf 14564270279) (lf 132507057627309) (lf 102266795671606)))) (node (node (node (node (lf 9799024774) (lf 119859653066816) (lf 9799024774) (lf 9799024774)) (lf 58827831877675) (lf 129207314768011) (lf 1666395641519816786)) (node (lf 14026924169) (lf 63225878470707) (lf 1089990970819895442) (lf 3293443)) (node (lf 119309428007063) (lf 35737953542169) (lf 1117012018828214424) (lf 3293509)) (node (lf 157232310468630) (lf 864795044384964764) (lf 127558852591782) (lf 3309941))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 13758980237) (lf 1675403390463148084)) (node (lf 5570453523) (lf 1089971177462849682) (lf 16443482325) (lf 3522847)) (node (lf 3959660571) (lf 106115288604825) (lf 999920078253867162) (lf 3473751)) (node (lf 12953329817) (lf 178126521466952) (lf 136905372803241) (lf 3506559))) (node (node (lf 9597722763) (lf 12684992653) (lf 663629) (lf 141303956283577)) (node (lf 954862087519248530) (lf 16443187381) (lf 119311441649815) (lf 3506479)) (node (lf 837755303000948874) (lf 1414163272303001626) (lf 121510263619740) (lf 3514795)) (node (lf 10847144912192706764806) (lf 127007083520135) (lf 129758144512170) (lf 105563585773596))) (node (node (lf 11611119757) (lf 11745411214) (lf 63227757748243) (lf 8658034801)) (node (lf 118207768879239) (lf 101717107957911) (lf 66526426882073) (lf 3391803)) (node (lf 103914654638221) (lf 35738222026781) (lf 15705358563) (lf 3457387)) (node (lf 1384489) (lf 15638077641) (lf 1974385) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 133053792796736) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 128657491845258) (lf 134706483716307)) (node (lf 87970460827784) (lf 11289920815357093109778) (lf 6241820755) (lf 3482023)) (node (lf 101715631349897) (lf 106115288719541) (lf 51133398212635) (lf 3293515)) (node (lf 1318945) (lf 11806492703664571351072) (lf 62129454243881) (lf 3424633))) (node (node (node (lf 11342520455) (lf 131956831289446) (lf 11342520455) (lf 11342520455)) (lf 1053937981860438154) (lf 15906611405) (lf 134706483601589)) (node (lf 14161191059) (lf 4094074931) (lf 48934106587207) (lf 3260709)) (node (lf 6107127827) (lf 7084382990303170461848) (lf 1810525) (lf 3359067)) (node (lf 1417385) (lf 14228750536) (lf 1080992019110232232) (lf 102264782405656))) (node (node (lf 10403045515) (lf 1433647) (lf 925777) (lf 141303956185305)) (node (lf 3691192343) (lf 9002857885867424759956) (lf 122609976533143) (lf 3244337)) (node (lf 981886983751221386) (lf 103916399648923) (lf 6241853473) (lf 3342691)) (node (lf 100616656707719) (lf 1646665) (lf 1941613) (lf 128653330300956))) (node (node (lf 918828892453707914) (lf 35737416622121) (lf 12470512453668838203410) (lf 8657969217)) (node (lf 819738705199775878) (lf 101167352135830) (lf 5973286937) (lf 3309885)) (node (lf 121508719730837) (lf 11658630518499183001628) (lf 57731273482279) (lf 3309933)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 136351656640566)))) (node (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 7315497035) (lf 134156727894226)) (node (lf 114359947870344) (lf 102816485367955) (lf 7852499029) (lf 3211543)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 1558296054712582170) (lf 3490127)) (node (lf 4362346521) (lf 141300197728441) (lf 13282196222757367775272) (lf 3187075))) (node (node (node (lf 13490266249) (lf 131957099724906) (lf 13490266249) (lf 13490266249)) (lf 4094009387) (lf 5436432399) (lf 2039929)) (node (lf 12013756563) (lf 7852204085) (lf 1540279456911474710) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 9150449853405433495704) (lf 6241820701) (lf 3244381)) (node (lf 1368103) (lf 56630687899719) (lf 59930564976683) (lf 126454038577176))) (node (node (lf 13624369291) (lf 1360113478899417126) (lf 16174948553) (lf 1153058410180968632)) (node (lf 5838659603) (lf 31339772698647) (lf 999917878962077846) (lf 3326259)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 1585337443753263136) (lf 3506535)) (node (lf 127005875364007) (lf 5973352521) (lf 1639371844329504812) (lf 1277980))) (node (node (lf 3154239495) (lf 62126769446953) (lf 133605361361107) (lf 17248952513)) (node (lf 84122774184073) (lf 1515577) (lf 119311441764505) (lf 3473729)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1612345298024710182) (lf 3457393)) (node (lf 15637749927) (lf 7181393995) (lf 1153054011597586640) (lf 119859250413626))))) (node (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 129207314784459) (lf 1153054011597586640)) (node (lf 95667109314694) (lf 63225610018867) (lf 133605361344659) (lf 3227907)) (node (lf 119307817394327) (lf 66524816023607) (lf 136903761928345) (lf 3195205)) (node (lf 2214813711) (lf 864795044787683484) (lf 127558852821190) (lf 3424627))) (node (node (node (lf 11208351879) (lf 1753174) (lf 11208351879) (lf 11208351879)) (lf 129204227498123) (lf 14027432139) (lf 2007157)) (node (lf 5570224147) (lf 133602945163411) (lf 14832836821) (lf 3440927)) (node (lf 1269787) (lf 106115288703129) (lf 122610245066907) (lf 3342675)) (node (lf 10805813401) (lf 1153027620096901280) (lf 136904835915977) (lf 3408255))) (node (node (node (lf 5033287691) (lf 1966192) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 183623811121166) (lf 13872528070710125068344)) (node (lf 99516339658901) (lf 16443154611) (lf 119311441748119) (lf 3359023)) (node (lf 120409073885339) (lf 33539064422427) (lf 121510666338508) (lf 3440993)) (node (lf 56628003266567) (lf 12027736550504451858438) (lf 130307900334251) (lf 1245208))) (node (node (lf 95118293049483) (lf 96218677297294) (lf 63228026200147) (lf 2105567)) (node (lf 100615582834835) (lf 1396146674501730326) (lf 5973401673) (lf 3506487)) (node (lf 121506572230805) (lf 1548349) (lf 194621209362531) (lf 3359083)) (node (lf 1035923583082487942) (lf 15638012103) (lf 131957302050988) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 128657491853515) (lf 1666395641519816754)) (node (lf 14027071631) (lf 63225610002451) (lf 1089990970954113170) (lf 3326211)) (node (lf 101715094446217) (lf 66524816023605) (lf 1794139) (lf 3342661)) (node (lf 157232310468622) (lf 1581121) (lf 127008761233574) (lf 3342709))) (node (node (node (lf 13356032135) (lf 136354072559706) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 14832771277) (lf 1675405039931916340)) (node (lf 10134659219) (lf 1089973376486105234) (lf 14832803989) (lf 3178789)) (node (lf 6107144219) (lf 136902151184553) (lf 999920078253801626) (lf 3490135)) (node (lf 105563922071704) (lf 1679561) (lf 132506789159081) (lf 3539327))) (node (node (lf 10403029131) (lf 15906349229) (lf 7583965261) (lf 136905641238745)) (node (lf 1237015) (lf 12685058197) (lf 122609976631495) (lf 3522863)) (node (lf 981870491076804746) (lf 1414163272302936090) (lf 14967070935) (lf 3539297)) (node (lf 100617059377319) (lf 127008023044231) (lf 129758144315562) (lf 117658213859356))) (node (node (lf 13758603405) (lf 96218677297294) (lf 63228026183699) (lf 1056889)) (node (lf 118209782161559) (lf 100617327796375) (lf 8120901717) (lf 3506491)) (node (lf 121508719763613) (lf 35738221977629) (lf 16242229475) (lf 3539307)) (node (lf 3288670247) (lf 14027399305) (lf 62129454063665) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 10994520702001000833034) (lf 1679437) (lf 134706483716275)) (node (lf 936836692953890952) (lf 102816619602099) (lf 7852433491) (lf 3514795)) (node (lf 119309428072601) (lf 101717107974297) (lf 50033349713947) (lf 3342667)) (node (lf 2214830105) (lf 11806492703664571285536) (lf 66527500755017) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 133056342933606) (lf 92919001325703) (lf 92919001325703)) (lf 1053944578930204810) (lf 14832738445) (lf 136905641074869)) (node (lf 10403111059) (lf 7852171315) (lf 48934106587159) (lf 3309861)) (node (lf 3959644171) (lf 9150449853405433594024) (lf 6241869909) (lf 3391835)) (node (lf 1482921) (lf 1630279) (lf 1117020816129196200) (lf 105563317338136))) (node (node (lf 11476787339) (lf 26941189349415) (lf 7583965261) (lf 141303956185273)) (node (lf 5838675991) (lf 1499191) (lf 999917878962176198) (lf 3162419)) (node (lf 1286173) (lf 103916399583387) (lf 5973352481) (lf 3408231)) (node (lf 127005875314855) (lf 5436416071) (lf 62129722712141) (lf 131951865233436))) (node (node (lf 1171471) (lf 62125695688745) (lf 120410953392339) (lf 1056833)) (node (lf 963853893275631750) (lf 828762948696850582) (lf 8120901657) (lf 3350935)) (node (lf 121508719730829) (lf 106115557187765) (lf 1612345848116297798) (lf 3342701)) (node (lf 7046897705) (lf 1663051) (lf 13577380161131920359472) (lf 1490998)))) (node (node (node (node (lf 10134560903) (lf 128657222615126) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 6241787981) (lf 134156727894194)) (node (lf 114359947853960) (lf 133603213615283) (lf 14564368595) (lf 3244315)) (node (lf 7969822190145161576596) (lf 136902151184567) (lf 1558295504352788506) (lf 3539279)) (node (lf 270361) (lf 141300197728417) (lf 13282196226605859799080) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 133056611369066) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 5436399631) (lf 66528306077785)) (node (lf 14161240211) (lf 7852236853) (lf 1540279456911376406) (lf 3309863)) (node (lf 102814874558611) (lf 9150449853405299277976) (lf 6241755165) (lf 3342685)) (node (lf 30239724216359) (lf 6912925767) (lf 1630362445917470794) (lf 128653061865496))) (node (node (lf 13624500363) (lf 1360113478899417102) (lf 131955422757064) (lf 1153058410180837560)) (node (lf 3691175943) (lf 30239992635415) (lf 999917328870719638) (lf 3359031)) (node (lf 103914654638235) (lf 103366643826842) (lf 1585337443484827680) (lf 3539303)) (node (lf 127005338427527) (lf 7047094345) (lf 132507057873101) (lf 102266258800686))) (node (node (lf 122887) (lf 11216124826914795126824) (lf 120410819158163) (lf 141303889133760)) (node (lf 101715094462613) (lf 35737953558581) (lf 136903762043081) (lf 3506497)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 128108608643271) (lf 3482023)) (node (lf 12416524425) (lf 6107521035) (lf 140753663525096) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 120410282221707) (lf 1990771)) (node (lf 10805698701) (lf 63225878454323) (lf 981902380739747986) (lf 3260675)) (node (lf 101715094462601) (lf 66524279136297) (lf 1117012018962530504) (lf 3227973)) (node (lf 2214780943) (lf 864795044787617948) (lf 127558852821158) (lf 3178869))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 14832738507) (lf 66528306159701)) (node (lf 3422773267) (lf 133603213598867) (lf 16443449557) (lf 3473695)) (node (lf 1946378259) (lf 136902151184565) (lf 122610245001371) (lf 3359063)) (node (lf 106113677893785) (lf 140750441906336) (lf 136904835915945) (lf 3441023))) (node (node (node (lf 2885902347) (lf 1982578) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 183623408467982) (lf 13872528070709319761976)) (node (lf 117108525703317) (lf 12685090997) (lf 122610110881991) (lf 3440943)) (node (lf 120409073868947) (lf 32439015923739) (lf 121510666338460) (lf 3473761)) (node (lf 56628540137479) (lf 127008023060679) (lf 129207851638955) (lf 100066027552796))) (node (node (lf 112710479093899) (lf 11745444006) (lf 63228026216531) (lf 2097374)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 8120901719) (lf 3522871)) (node (lf 103914386186381) (lf 35738222026805) (lf 194621209395299) (lf 3391851)) (node (lf 1035927981128999046) (lf 13490512009) (lf 130307833036972) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 128655746220096) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 119860459298954) (lf 1666395641519685682)) (node (lf 14027071629) (lf 11289668611578937106450) (lf 1744981) (lf 3350935)) (node (lf 119307280490633) (lf 66524816023593) (lf 51133398278219) (lf 3211591)) (node (lf 157232310435854) (lf 35738222010417) (lf 1908841) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 1785946) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837765199746654346) (lf 15906513101) (lf 136905641320661)) (node (lf 10403094675) (lf 1482805) (lf 16443416725) (lf 3195173)) (node (lf 50031738724379) (lf 136902151184537) (lf 990912328639266970) (lf 3539287)) (node (lf 434221) (lf 1745097) (lf 136904835670185) (lf 85772107743256))) (node (node (lf 11476770955) (lf 15906218125) (lf 663625) (lf 136905641238713)) (node (lf 1677910035) (lf 16443220149) (lf 122609976631447) (lf 3178801)) (node (lf 981886983818403986) (lf 1414162721943142426) (lf 14967062742) (lf 3162467)) (node (lf 96218610196615) (lf 117661167575174) (lf 1062978719843958954) (lf 119857237147676))) (node (node (lf 13758734477) (lf 35737416622125) (lf 12470404365078758055954) (lf 8658034753)) (node (lf 118209782145171) (lf 828762948696850582) (lf 5973385241) (lf 3522875)) (node (lf 103914386137229) (lf 35738221912093) (lf 16242262243) (lf 3178861)) (node (lf 3825541159) (lf 15638143177) (lf 13577380161132188991568) (lf 131953610063926)))) (node (node (node (node (lf 4764917767) (lf 1572928) (lf 4764917767) (lf 4764917767)) (lf 10994736874783114616842) (lf 5436448843) (lf 134706483585203)) (node (lf 114358739894408) (lf 100617462112403) (lf 6241853525) (lf 3547567)) (node (lf 119309428007049) (lf 136901614297269) (lf 1558296054712647754) (lf 3359055)) (node (lf 4362346525) (lf 11806492703664302850080) (lf 66527500754985) (lf 3506553))) (node (node (node (lf 11342651529) (lf 136354877866086) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 15906480269) (lf 134706416484532)) (node (lf 12013723795) (lf 4094107701) (lf 48934106488855) (lf 3326245)) (node (lf 6107127819) (lf 9150449853405433594008) (lf 6241869901) (lf 3473755)) (node (lf 1482925) (lf 5839069255) (lf 1117024664621220008) (lf 117657945423896))) (node (node (lf 13624270987) (lf 26941189316623) (lf 7583965257) (lf 136904835801273)) (node (lf 47832447000599) (lf 31339772796967) (lf 999917878962176150) (lf 3277107)) (node (lf 51131384569883) (lf 102816351084699) (lf 1585337443753328720) (lf 3424615)) (node (lf 127004935774343) (lf 5973286983) (lf 62129722712109) (lf 133051376877596))) (node (node (lf 3154239499) (lf 62126769446959) (lf 133605092925651) (lf 17249018097)) (node (lf 963870385950048390) (lf 101167352037526) (lf 103972048106303450790821912) (lf 3375425)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 1612345848116297766) (lf 3285391)) (node (lf 12416524455) (lf 6107537483) (lf 132507057856721) (lf 105565599039546)))) (node (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 7315529805) (lf 134156727763122)) (node (lf 1204243) (lf 133602810945683) (lf 14832804051) (lf 3391773)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 122610379350227) (lf 3162451)) (node (lf 532513) (lf 141300197695649) (lf 136905372803303) (lf 3416479))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 5033746447) (lf 66527500640313)) (node (lf 14161436819) (lf 12416622771) (lf 1540278906820018198) (lf 3162411)) (node (lf 120407060603027) (lf 1531963) (lf 12839352759550854397980) (lf 3318163)) (node (lf 56628540153895) (lf 5839052807) (lf 1630362445917470762) (lf 131951596797976))) (node (node (lf 7453250302387237781643) (lf 1360113478899384334) (lf 1728595) (lf 1121530463204868280)) (node (lf 5838659591) (lf 11437233557518980268054) (lf 1777753) (lf 3408183)) (node (lf 121506840682651) (lf 103366643761306) (lf 1859683) (lf 3178857)) (node (lf 127005875298439) (lf 7047159881) (lf 132507057873069) (lf 136351119769646))) (node (node (lf 385039) (lf 11216124835161333661736) (lf 133605361377491) (lf 3162371)) (node (lf 119307280507029) (lf 66524279136309) (lf 119311441666201) (lf 3522881)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 128108608643239) (lf 3506545)) (node (lf 15637881001) (lf 7181262859) (lf 132506990739664) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeca425c4530881 0x1e8c350484d87d2 0x1b1a428c6f7109f 0x13d43dd46c78f2a) (w 0x21563d186f690a7 0x215e42184f50f7d 0x20da37fc6970dfd 0x1a5437e485390a6)) (q (w 0xd7242cc6a9072e 0x1e543c9485b824a 0x161237cc6f910bb 0x13fc1d9485f8ad2) (w 0x218e3d186c490c3 0x1e4e3c987950e89 0x67c2ae48658aba 0x21a62c8864090cf))) (q (q (w 0x21ae41381390ff9 0x63c436c84f0e81 0x1a643d0866290df 0x21ce3d1879090e3) (w 0x1e8243ac7a30e81 0x198c3a088778f46 0x1ba243dc55d10f3 0x1a4c3ac46e98f46)) (q (w 0x1e4243ec57b0eb3 0x21fe331887790ee 0x1b72440c8550d89 0xbec179487390e6) (w 0x22160fd85b69107 0xeca443c4251099 0xa9417948898872 0x160c17c488b81ca)))) (q (q (q (w 0x1aaa446c2a50c46 0x1e3c3b8488f8d2e 0x22461d585d90e0e 0x96a449c22904d9) (w 0x8141af48958386 0x63412e8125112f 0x1a8634c86a10d8a 0x226607481d905ed)) (q (w 0xe5a44dc8630ef1 0x14e43ea489d84ee 0x1eac331489f9056 0x198c34b87ac9143) (w 0x1df435346ab8d56 0xdac3ea48a38d92 0x229e07282f2914b 0x632454c0eb09b5))) (q (q (w 0x83c12e48ab8272 0x18fe31f85f4915b 0x2a457c1dd0b15 0x1e6c36a48b1854e) (w 0xa460d882910d5a 0x16d236ac30505c1 0x18e2459c3e50b02 0xfa426d48b58596)) (q (w 0xf841e848b787c2 0x22ee02b85cc9173 0xd9442d48bd84d2 0x1bdc3538393031a) (w 0x1b1436486990d26 0x674069818e8d33 0x216e15f82a88d8b 0x161a45fc6e90ded))))) (q (q (q (q (w 0x140433048c183b6 0xe54428818e9187 0x205c1bc8806918b 0x232619281b8918f) (w 0x1d22465c31f0231 0x233e37e88cd8e96 0x1c6a468c77d0e31 0x234e365871b8e96)) (q (w 0x156a348c6910dc1 0x50c00548d590da 0x50400548d7827e 0x1e8c39948d9827a) (w 0x1baa46dc7410e67 0x237635186eb8f3e 0x237e46c88d70ff5 0x1adc1d5868f0e19))) (q (q (w 0x1e9e3d3866291c3 0x2182464c32b1191 0x76c133486189f6 0x239623f84d491c7) (w 0x97c473c6930d91 0x240a748e98df6 0x1e8c36e414f82a2 0x23ae34a86e482a3)) (q (w 0x1a94394c7950e51 0x1c9a477c4bd11db 0x1a4435247278f46 0x17d434b878091e3) (w 0x1aa447582e691e7 0x1b243be87a891d7 0x23de12f88f58cc6 0x9a247cc6970d99)))) (q (q (q (w 0xc1441148fb843a 0xbe247ec8090fce 0x139c3f948ff83b6 0x1c9c3a049018fce) (w 0x241634a86a89207 0x6e2483c5010cb9 0x1d242ad490983f6 0xddc46446958d2a)) (q (w 0xa4c34486d69217 0x1c0c1d546898d66 0x6c434786b6921b 0x1ade1bb83a28d1f) (w 0x197433086311211 0xd7402c835a9213 0x24464318740921f 0x135a489c8cf0729))) (q (q (w 0x8a413349158902 0x246611485cc922f 0x1b7a48dc0bb0015 0x15a42e5491d8dd6) (w 0x23a64748394923f 0x1d0438bc7a30e2d 0x156c491c4451243 0x249e3cf8734924b)) (q (w 0x2112494c5690c45 0x24b641c892b8b3e 0x206a497c8d10d4d 0x205240dc81f0b3e) (w 0x162a498c6750cda 0x1b82499c1d10b46 0x5cc06546c78d8e 0x63a166c2cd095a)))))) (q (q (q (q (q (w 0x1b2636486930d4e 0x162a49ac8ef031d 0x119c413493783b6 0xdac3ed4939906a) (w 0xe5442a87a09277 0x119c40948558cc6 0x16442bc493d9016 0x216642c818e927f)) (q (w 0x5e24a0c2c30195 0x1b2412f49438a86 0x251e45c8602928b 0x13ec4a4c47909ad) (w 0x25360fd86029297 0x18042fe83eb0b69 0x25460e6826a929f 0x254e3fe812b0fa1))) (q (q (w 0x1aa43d5c74b0f55 0x2556355818e8d53 0x255e338866d1085 0x25661ba829506b5) (w 0x3944adc2a105e5 0xfa41f7860292bb 0x2586349877a92bf 0x17324b1c5a107e5)) (q (w 0x17a24b2c245049a 0x1e8c3b24967885e 0xcec0da83368ecb 0x6cc0db8338866f) (w 0x17c644d85f08677 0x24a3c2c7950f09 0x179a3d1c04f00aa 0x180c2fe889b885e)))) (q (q (q (w 0x209a4b5c1ff12d3 0x1b7a4b6c7e90386 0xe224b7c7830f3e 0x1e443234971858e) (w 0xafc163835c92e7 0x25de10d826892eb 0x25e61c988bf0695 0x19fa363c6c704c1)) (q (w 0xc356897b8f36 0x824108897d8362 0x260627a864492ff 0x9824c1c79f0f05) (w 0x6ec2bd4985841e 0x1e0c3cf8754930f 0x1e0e25480ca8eab 0x262612e88810729))) (q (q (w 0x19fe340867f0005 0xa2c1a4891d05cd 0xb9443986468d03 0xc0c18287c290e7) (w 0x262e1c483a2923b 0x1f7e402820f0fbd 0x1bba44bc365112d 0xc244c046978d2e)) (q (w 0x16402d85d08ddf 0x15402b85d09303 0x1a4e34986fa931b 0x1dea4c7c20504d9) (w 0x17c412e46938d26 0x1dee0a3852a8be3 0x9a24c8c77d0ed5 0xa2c1a54993848a))))) (q (q (q (q (w 0x1d9e3cf8766932b 0xd224cbc5610b85 0x70c17049998d2e 0x1c0c3cd871e9337) (w 0x1c463cd87108e3f 0x26761f383e50405 0x20524cfc7270ef1 0x11fc29849a18612)) (q (w 0x1d5e3ca87569347 0x2696014802d09b9 0xbe24d3c4a50765 0x6cc19e49a98502) (w 0x26b624f83b29357 0x196433082cb0c6d 0x26c61408362935f 0x26ce4068561101d))) (q (q (w 0x16ca4dac2bf0665 0x26de32c865d03fe 0x1b324dcc9910b81 0x7dc0f246cd91e6) (w 0xbe44ddc2f311e7 0xea416383a6937b 0xc4bd8702937f 0xa244be47038756)) (q (w 0xb3c31c42838506 0x1941c081768513 0x270615182f892f7 0xd7a4e1c2a306c5) (w 0x23840d849c586ee 0xee01d83b291c3 0xf3a4e3c675102d 0x244c2ac49c987c6)))) (q (q (q (w 0x151c1d885489227 0x15263a5877e8a8f 0x22a23bfc47f09ad 0x12ac30d49cb90c2) (w 0x273e23d852b139b 0x274632c81ff0cb9 0x274e26e83e309ad 0x25a344c6890361)) (q (w 0x2a4eac42d086a 0x15624ebc0ef01e2 0x14aa4ecc18b10da 0x62a4edc531084e) (w 0xa8c31149dd81aa 0x27862c1856c93bf 0x1a8a4f1c29705e5 0x21dc32249e58f3e))) (q (q (w 0x21e42ac48778cc6 0x27a649387a493cf 0x1c0a4f5c6630a2e 0x162a4f6c3f707fa) (w 0x10424f7c3eb07c2 0x27c6295852900b6 0x27ce17188f1031d 0x17f24fac4330bcd)) (q (w 0xf9c01e49f78cf6 0x167c30149f98042 0x12f4481855c93f7 0x27f609c818a9207) (w 0x1cd24ffc1a70749 0x1184381473593ca 0x163c301446188d2 0x146a4f2c3110c8e))))))) (q (q (q (q (q (q (w 0x1cda500c3fb025a 0x170c28b876b0efa 0x8740dc476b87f6 0x7740e88a038016) (w 0x17f42f183b2940b 0xb3c1ad4a0792be 0x21b42ae4a09858a 0x62a506c18d1417)) (q (w 0x21943234a0f8256 0x23ba432c59109ea 0x23be4ee80d509d2 0x28461d98475081d) (w 0x27404c801b0079 0x146446d85589427 0x198c354818c942b 0x1d2250bc07f0d53))) (q (q (w 0xa8c30e45498a92 0x2866229855a8e93 0x186c31182c50c71 0x1b843ca87a69437) (w 0x11023cac2e30dc3 0x62a50ec55d1242 0x177c0dc4a1f8d56 0x288e19681b89443)) (q (w 0x17ba512ca0b0315 0x8b44e14a2788a6 0x7542d185869453 0x28b6227855c9457) (w 0x153a517c4f50ab1 0x14cc4f34a318a1a 0x198c3d5872c9467 0x28d61de87ab897a)))) (q (q (q (w 0x8ba3d2c7a50cc5 0xf4426c4a378492 0x74c18f82f69473 0x28f61bc89fe9477) (w 0x1eaa386c70d0755 0x21d436e4a3f81c2 0x199a36ec2e30ab2 0x19dc3334a418cf2)) (q (w 0x1e8443a85569487 0x1cb63a5872c8f43 0x22c243ac07d0321 0x241174a45845a) (w 0x1a5c3d64a478552 0x292e331834f1493 0xea2526c3d109a9 0x1c043734a4f8356))) (q (q (w 0x135401584d68dcf 0x29460d189e68e03 0xea2529c0e105c5 0x1b9c1734a5583fe) (w 0x163c26f866094af 0x29363808a4c94b3 0x296e016802b05ed 0x79252ec4530be5)) (q (w 0xbc41798a5f8052 0xbcc0da8a5e94c3 0x236c2ad4a5f85e2 0x17bc4cf84b894c7) (w 0x267e3388453077a 0x15d2532c0e10315 0xc641784a678b22 0x29ae05c82f294d3))))) (q (q (q (q (w 0x169c2c381f70cc1 0x29be0ea858694db 0xa6430e4a718b4e 0x1c1c1d54a738c62) (w 0x161c01683ce8e0f 0x16dc53bc58514eb 0x1614442858c94f3 0x167c33b8658910b)) (q (w 0x29f609c834e94f7 0x242253fc3b509b1 0x7ec2d94a818992 0x18c414c861e9507) (w 0x2a1e09c851a950b 0x14a2385c70b0755 0x9044484a89880a 0x2a2e22c86009123))) (q (q (w 0xeaa3d0c7a10cc5 0x13e4526471f8e3e 0x1ce63a58738951b 0x198a3a5c1490a61) (w 0x1ea43314a499492 0x1c6638c877d0f53 0x1df606a819d1205 0x172c2e4805d081d)) (q (w 0x2926524834a951f 0x1462548c3650745 0xd724f4c66313d2 0xef42204a9386f2) (w 0x212e1de884a952b 0x2a5e1a88245045d 0x135c54cc0b70015 0x2a760dd85769537)))) (q (q (q (w 0xe5a54fc3b50889 0xa41784aa18606 0x16c2074aa385e6 0x2a9e18e865c954b) (w 0x268a4a0c0b11281 0x12ac14449a38a9a 0x21a633588689553 0x252a433c67510cd)) (q (w 0x19b4377494b81ce 0x28ee0748a3a8ddf 0x2192489c6751225 0x1a2c00148658cda) (w 0x1a3634680028d17 0xa341c6830005 0x1a1c00146858d0a 0x1a1e35681b08007))) (q (q (w 0x6c2356c6af0361 0x1acc0d846af8d62 0x6c635a81b08d63 0xeaa359c7050755) (w 0x1eb433143ab8e12 0x1a7e3cf869e8cc7 0x1ae235ac79b0e9d 0x1e6c35f46b98f36)) (q (w 0x1a0e3ce86828d7f 0x1aca356c79d0d59 0x1e3c34246b38f3a 0x1abe3c786ae8d0b) (w 0xa382c78f0e0d 0x1ddc35840038eee 0xeae3bb83aa8d63 0x1c8a383c73f0e25)))))) (q (q (q (q (q (w 0x1cfc34547098e7e 0x1c2e39f870a8d17 0x1a3236dc6f50db5 0x7ec459468d8dea) (w 0x1c4e0ce88ee8deb 0x147425f8189088d 0x1ea4493872911a2 0x2a52391c7a50f4e)) (q (w 0xbac42d473f87f6 0x1dde00f81e48e9f 0x18023c7c36b0725 0x165c470479b8866) (w 0x164119479d8b2a 0x1c05c89bc8f3f 0xd7412282328f5b 0x2405e88b386c6))) (q (q (w 0x2aae43886f691df 0x191a36cc68b0db1 0x2732556c6a510ba 0x128431149cd893e) (w 0x24bc0c64aaf8c3a 0x1a32559c4471563 0x2ad60c780df01b6 0x1c0a55bc62f14f5)) (q (w 0xe9a55cc3bf076e 0x249c3d24abb8702 0x2afe05f8486957b 0xe5a560c6390c3d) (w 0x1a343924ac39556 0x2b1e1408882958b 0x27b2564c3cd09b9 0x2aac1c94acb88da)))) (q (q (q (w 0x2b3e2ef8600959b 0x1722568c0c702f5 0x9242f44ad38ba6 0x2a56bc5d115ab) (w 0xedc4f64ad9804a 0x1a343b149ed877e 0x1ab43b0859895b7 0x1a9442e89e48ec3)) (q (w 0x2b7e1bb83a695bb 0x135a570c59f14ed 0x177c2fe4ae388be 0xe5c34985f495cb) (w 0x1eb605f87ac8d27 0x1372573c3b509b9 0x1c3c1e24ae9804e 0x11c638f8470878b))) (q (q (w 0x1e82387c3fb13d5 0x1a3c3ba471f88a6 0x2bae0d1839293d7 0x122a576c4cd1109) (w 0x2bbe26d84d50172 0x2bc61e385a10b09 0xd72579c07d0d19 0xf1c2c24af5858a)) (q (w 0x2be62b48af095ef 0x17f257dc4590765 0x22a257ec60107d6 0x19ec30148a9879a) (w 0x9400f809495ff 0x2c0e2b48a1a9603 0x18aa582c5690b91 0x190632086470576))))) (q (q (q (q (w 0x162a583c0ed09b5 0x10642204b09878e 0x3c3464b0b883a 0x2c362228441008a) (w 0x1cee382873b0a7d 0x2c3e2ee84050b91 0xea2588c37f0371 0x2c5633d8b138352)) (q (w 0x111422080450805 0x2c662158094962f 0x2242564c0f11591 0x16442f785f50846) (w 0x2c6e1da84da9123 0x2c7621184190b79 0x268a58fc68f0ec5 0xf942c34b218286))) (q (q (w 0x22d452f4b238b1a 0x109c5474a5f8c72 0x136a592c569160a 0xb041554b27879a) (w 0x2cae1b1835f1653 0xd7a46ac8d50315 0x2cbe1168b2d8282 0x12e2598c3bd0971)) (q (w 0x2fc4774b3388be 0x172411185e891df 0x88c1af4b358ba2 0x16843014b3786ee) (w 0x2cee0668ae29673 0x14b259ec3f50a59 0x2405e8b3f8822 0xbc25a0c9f10912)))) (q (q (q (w 0x15041d94b438546 0x10cc56a4b458a86 0x85a56ac5c90ba2 0x24325a3c6af0d82) (w 0x2d2658b87118e22 0xe8a5a5c6951141 0x7825a6c31d0cf2 0x2d3e2c38585005a)) (q (w 0xbe417b82bf0559 0x27ee33b89fa96a3 0xbec5a9c4df0cb9 0xe5a5aac39313ce) (w 0x36c25f4b5785f6 0x16a41d94b5988d6 0x13f427c83b296b7 0x2bde2d28af696bb))) (q (q (w 0x2d7e2c283e314ed 0xeca5abc6ff16ad 0xea25b0c5050a06 0x12ac4d74b63865e) (w 0x2d962cf867714f6 0x2136252842d1099 0x19dc1d785a9135d 0x19e4197866096cf)) (q (w 0x2dae09f852a96d3 0xd6c1af80bb0555 0xebc1f589ae96db 0x1f43468714935f) (w 0x2d642228b1700f2 0x1afc10a4b17877a 0x1e143054b6f8d0e 0x163c2c24b718f4e)))))))) (q (q (q (q (q (q (q (w 0x2b4e1fa8ad296e7 0x13625bac2a105f1 0x197417b84a10b02 0x2dde19180ed0cc2) (w 0x13625bcc3170cb9 0xa541ae4b7b88be 0xb3c31b4b7d86f6 0x2e060928a1e96ff)) (q (w 0x169c5c1c3210cc1 0x2e1e01b8120970b 0x180a232c4651595 0x131c2c24acb8892) (w 0x2e2e22486009713 0x2d3a5bcc63116f1 0x12143114b8d94da 0x2ce61f48b38971f))) (q (q (w 0x14a25c8c0d30315 0xeca5c9c4330852 0xa8c1ae4b95885a 0x18c414e861e972f) (w 0x2e6e03580929733 0x2afe30d8abf0c39 0x14625cec2a314c1 0x17741d94b9f8312)) (q (w 0x2e8e31a865c9743 0x2e9613e86ad0da1 0x182c30882b50c59 0x19841918b8c856b) (w 0x6340948ab4971b 0x2ea6167835c974f 0x2d142964bab858a 0x1e4e3c98558975b)))) (q (q (q (w 0x2ebe13c827b0d1d 0x2ec62cb81bf0aed 0x15d25d9c0e1031d 0xc741d24bb5876a) (w 0x2ee621389a6976f 0x4e445087390a35 0x2ef644789fc9777 0x135a5dfc1491451)) (q (w 0x186a5e0c48301de 0x2f1623b8bc38c5e 0x2f1e24281470a61 0x2f261d683b10a0d) (w 0xaa25e5c3ef0a0d 0xa9c1b14bcd8582 0x2f4614f861e979f 0x2e324d6c4271359))) (q (q (w 0x1e2a5c6c6650b3e 0x15242ae4bd38e16 0xf742ba4bd58bde 0x2dae2428b6a87bb) (w 0x19825ebc49d0915 0x2f6e2d38bd98662 0x157432385ed072d 0x21c4466885d0dee)) (q (w 0x17d25eec8a10f4e 0x119c25d4bdf8a92 0x2f8e23384b897c3 0xb925f2c8b106b9) (w 0xa041784be781ae 0xa3c36d870c97d3 0x2fae06989f28db7 0x17ea5f6c6970699))))) (q (q (q (q (w 0x3ca2fdc3b30866 0xcb43304bef8052 0x2fce2558b7e97e3 0x196c5fac4a70c6d) (w 0x4be097851897ef 0x2a5fcc5691109 0x15aa5fdc0290172 0x2ff6114826b03ba)) (q (w 0x1fca5ffc22706bd 0x8a41b14c018622 0x2a7e54f84da9807 0x1fca602c5690ba1) (w 0x220412e4c0789ea 0x302627688e09103 0x302e09881350d19 0x303613782730d0d))) (q (q (w 0x303e09981370d15 0xe4a608c41f0bb5 0x6c2609c3670616 0xd8a60ac26f04e6) (w 0x186a60bc35f0582 0x9aa60cc4a7093a 0x8a41af4c1b8106 0x307e2b48c18983b)) (q (w 0x2782610c57f04d5 0x35449a4c238c0e 0x30960e88586926b 0x236e2ac88db0a2d) (w 0x103a613c29d06b5 0x1744614c5cb0852 0x30b649084429857 0xea25e9cbd30c81)))) (q (q (q (w 0xa9c1ae4c2f8656 0x30ce1bf83a49863 0x2c4261ac6751141 0x2bc0c04b118702) (w 0xfc45094c3782fa 0x79a61cc09d0402 0x15a456b4c3b83f6 0x18c430e4ad7960a)) (q (w 0x7441334c3d853a 0xddc1ba81b8987f 0xd7c05d835a9883 0x311619581b89887) (w 0x97a623c12d0319 0x1d5c2bb4c498376 0x1d563aa860a9897 0x136a626c8f91891))) (q (q (w 0x253a627c4d517f6 0x23e412e4c518366 0x1b36366825e98a7 0x31561d984a50a55) (w 0x136a62bc2c10715 0x127c5ca4c5997ae 0xaa25cac5310a5a 0x316e311861b058a)) (q (w 0x137426b83e307a1 0x188a62fc48118bb 0xb143114c6188fe 0x25f2631c47f0c36) (w 0xaa43114c658476 0x2caa633c47f18c6 0x276c62a4c69844e 0x31ae0ed82f698ab)))))) (q (q (q (q (q (w 0x782636c2490bf9 0x31be2c2858d03f6 0xd7c1b183750555 0x174451b85c898e3) (w 0x31ce1e383b2946f 0x6d40fb82ad05e5 0x26c263acb5103ca 0x183a4d8c2e7040a)) (q (w 0x23e412d4c779306 0x31e614582e084b7 0x136a550c2771541 0x158a63dc3ef07ca) (w 0x9342f44c7d8386 0x2c6e26f8b1a98ff 0x320601280270b19 0x137426b83c718a9))) (q (q (w 0x320e1e384da98ab 0x14b2642c02b0b19 0x321e3a58489093e 0x12225f4c1bb17d1) (w 0x2e430f4c89893e 0x11242c78afe9917 0x323e2e68828991b 0x26a25d0c95f1741)) (q (w 0x16040f249a98376 0x324e29186669923 0x32562e584290ba1 0x325e33384c1157d) (w 0x326660c861b080a 0x17c633982770be1 0x17c4404899f1019 0x1b2636482608be3)))) (q (q (q (w 0x1fbc41980e10386 0x1d40c985f1103e 0x10dc3f08097013a 0x199c2e484c10ba6) (w 0xecc2c784df08be 0x16cc100861b1832 0x114c2fa45f187de 0x326e1de8444933f)) (q (w 0x17c247ac8f504c1 0x8a41a883a31932 0x30641d98657040a 0xfbc2d981b50552) (w 0x17c630e861b017e 0x2f56338845317a9 0xe2a64cc07f12a9 0x110a64ec1790752))) (q (q (w 0x30b42ae4c9f88a6 0xeca616c67108a6 0x328660c83ef192a 0x3282651c0e10975) (w 0x1b404e45f18be2 0x178411185ce9943 0x101428483310372 0x2cd22e7c2bf075a)) (q (w 0x306423f85cf1926 0x2fc2f8865b10b6 0x1f122e7c61d0c36 0x173c64b45f1833a) (w 0x31ba2e7cc190c36 0x2cd611780051392 0x325e400812b0fa9 0x23b45324ca597aa))))) (q (q (q (q (w 0x32945ea881b1946 0x2f543f7481b8b1e 0x8408c81931036 0x2c0ee858d0056) (w 0xb0c0bf8b350456 0x14240dc82c1053a 0xeb42c786570b4e 0x2d7c2e984370bc2)) (q (w 0x147c5828ad70ba2 0x130455f85230a4a 0x2fc22f85710cce 0x306426f861d0c36) (w 0x1724217845c8a4b 0x186c2608abf0a46 0x216240dc3e91832 0x206c333485981a6))) (q (q (w 0xeca292c5250b9e 0x130455f8b0f12be 0x186c60c85251486 0x173e2ef85ca8a4b) (w 0x174440dcaa506bd 0xecc23d85cb049a 0xafc0dc8223192a 0x2fc32e885b13a2)) (q (w 0x2a9630d85250c3a 0x2afa59ac0e113e5 0x211255fc61b1926 0x11fc40d4bd58ce6) (w 0x93455283af157e 0x88c64a85d10b96 0x197415f81b910b6 0x186c05f852513a2)))) (q (q (q (w 0x14c04b45258c3a 0x2a9601180969037 0x289a55fcb350fdd 0x1d404b4a278ce2) (w 0x172c63f835e9927 0x26643314c7f992a 0x329634586c29333 0x14c56c4ca7842a)) (q (w 0xe9a56cc26904ce 0x6e41bb8ca98356 0x2b62655c32b064a 0x86c656c35f1886) (w 0x32c610d81b8995f 0x32ce30e8aaf1169 0xd723c9c7930c89 0xcd265ac363048a))) (q (q (w 0x32de0fb82bf05d2 0xf3a65cc0bf0a61 0x15a42c64cbb9646 0x20341de8808997b) (w 0x33062b48586997f 0x99a661c2c706b5 0x127c2434cc583ee 0x86c4c9835e998f)) (q (w 0x330e15f8cc29993 0x1eba665c5390fb5 0x1ee2666c7d909ea 0x16d2667c82d09ea) (w 0x14e43e44cd198f6 0x15963a9856499a7 0x110a66ac3fb0881 0x120c62e4cd787f6))))))) (q (q (q (q (q (q (w 0x14c44ed841099b3 0x33760ec82f899b7 0x20ba511c3271445 0x1e7441c4cdf9996) (w 0x15843f54ce18c52 0x26c218807299c7 0x15c4d144318126 0x339e1ba83a499cb)) (q (w 0x33a61fe83f708c1 0x9a2675c0370231 0x33be1138ced8102 0x30aa678c1f704d5) (w 0x33140dc4cf38452 0x33de1bb837519eb 0x33e633c832d0751 0x33ee61880bd0c3d))) (q (q (w 0x33f626b870101e5 0x33fe64081dd04d5 0x2a680c1cf1835 0x20c1324d038102) (w 0x1172683c1cf1a0b 0x17de21783eb0bee 0x3426011802904d5 0xbdc1788d0b9532)) (q (w 0x343e10f85ce9a1b 0x196c32e83ef1505 0xebc54186609a23 0x344e6888637094e) (w 0x345620581430a59 0x345e2e5805d0b91 0xb3c504805906b9 0x9241334d19858a)))) (q (q (q (w 0x9ac02a82349a37 0x7dc0d98cc51a3b 0x348630a856c9a3f 0x6ac691c0390235) (w 0x349e2cf85fc9a4b 0x34a6450871b0885 0xbda0a5c05b0295 0xfec28d4d2b8992)) (q (w 0x34be22d83b29a5b 0xf423aac7550ae9 0x34c62458aef000e 0x16fa699c3ef0b6d) (w 0xf8c42f4d35841e 0x169c2c34d3787de 0x31562a68c549a73 0x25a69dccb305e5))) (q (q (w 0x195417b4d3d8402 0x35060fc80969a7f 0x350e2ee85a10765 0xe161c281b7070d) (w 0x21221c3c31d0d6d 0x21f43d44d458cda 0xfac2db487d8ac2 0x352618e86609a8f)) (q (w 0x352e27384e90f85 0xea26a6c4f50f6d 0x2fc1564d4f8632 0x354e16286171aa3) (w 0x208e6a58d4d1045 0xbc26a6c3fb1081 0xfc404b4d55858a 0x356602a82669aaf))))) (q (q (q (q (w 0xbdc17880b70559 0xd407581209ab7 0x35666ac826a9abb 0x25a432d84a71741) (w 0x7ec1354ba18cc2 0x35862d589689abf 0x6e25c8c1951721 0x2a626b1c56b03a2)) (q (w 0x35961ae835f044e 0x359e299852b19bd 0xcbc1bc86790749 0x21fe43f88689ad3) (w 0xeca6b5c05100e5 0x31409146358c6a 0x1c3403b868c9adb 0x12a4062850a9adf))) (q (q (w 0x35ce229855c9ae3 0x35d65b083291ad9 0x3522472c54d11c9 0x69c6b44d498cf2) (w 0x35de33d8ade9ad3 0x2d8a6bcc67b0ccd 0x19ec1d14b638cf2 0x35f610f82689af7)) (q (w 0x286266ec0f119b9 0x19d45754d7f8ce2 0x1df6274877c9b03 0x21fa6b0c1b31ac1) (w 0x19c438f487f8cd6 0x2dde27c8b768e3f 0x2942670c62719c1 0x19bc56e4a518cea)))) (q (q (q (w 0x279633789e495bb 0x33ea553c679154d 0x246344cfb854e 0x2a863398aa098d3) (w 0x22426b0c6771ac1 0x6643ed48918cd6 0x2abc31c861c9b07 0x2ba60118ae89b0b)) (q (w 0x2d423eeca170fb9 0x195c2fe4d8783b2 0x3626299852a8caf 0x29d642f856914e9) (w 0x30ea6c5c5610aed 0x8d26c6c02d0b02 0x363e1338d590492 0x6e26c8c3130745))) (q (q (w 0x179a6c9c3190626 0xef42bc45e7875a 0x365e0dd826a9b2b 0x10942074d9980ea) (w 0xe8c16082f29b37 0xab400381e49b3b 0x36861de88389b3f 0x136a6d1c08d0c01)) (q (w 0x7344a74da587a2 0x8c17b4da783b6 0x179e2f385b49b53 0x280e14c82a51405) (w 0x16da6d5c05915b1 0x2a6d6c5871646 0x36c61528daf8106 0x36ce41c85911091)))))) (q (q (q (q (q (w 0x8ba6dac6190ad9 0x36de2e585c900ba 0x11822cdcb1f0b35 0x7640054b1f8776) (w 0x196c16282f29b73 0x172c64a85e89b77 0x32ee65d858c9b7b 0x170a6dfc3fb0a39)) (q (w 0x2343014dc187f6 0x371605a814c9b87 0x2a6e3c21f04cd 0xfc401e4dc99ab2) (w 0x373627c8aa69b97 0xe1a6e7c5391401 0x129c5bf43878cf6 0x16ac5a68d490cb6))) (q (q (w 0x374e05a835c9ba3 0x25643cfc79f06b9 0xbca6eac375036e 0xc640dc4dd781da) (w 0x376e1518cb29bb3 0x37766c281d50ad5 0x2a6efc54d0ccd 0xa540dc4de18292)) (q (w 0x379625086369bc7 0x1bc26f3c23b16dd 0xcb41d146f18d62 0xd7c02d814c9bd3) (w 0x32e41ae4deb9886 0x8a46564cb9828e 0x37be23f861a9bdb 0x1a326f8c47f0e01)))) (q (q (q (w 0x1a326f9c129024e 0x5142964df581a2 0x37e60d583a49bef 0x378a6fdc40b0e95) (w 0x37f61b1835f06fa 0xd661bd829506b1 0xd6a6ffc1a9074d 0xa41794e018546)) (q (w 0xbca701c2a31686 0x381601481d31bc6 0x269a6f4c6791bd1 0x269e26b84dd07c6) (w 0x1294703c3e30a15 0x162a704c4d709ba 0x38362b58e0b879a 0x36a2707c0e9023d))) (q (q (w 0xfa43304da9804a 0x2041364e1187d6 0xa8c14a86369c27 0xd8c02989928c6f) (w 0x385e0ec826c9c2b 0xd6a1acc14106b1 0x2d41794e159c2a 0x179c4b44e1986c6)) (q (w 0x386e1fa85308bcf 0xbc270ec0ef05e5 0x117c6c44e1f83b6 0xbdc0ea8de29b13) (w 0x75465d4e2185e6 0x38960a38ad89c47 0x196c713cbf50cc1 0x38ae19685a71c53))))) (q (q (q (q (w 0xc2427580d710e5 0x38b614582e290e7 0x6e267accc319e9 0x38c618b8e2f8642) (w 0x111a719cba90e91 0x268a71ac8a10e36 0x197271bc05900ba 0x23bc30f4e398666)) (q (w 0xc7c0e682f69c77 0x38fe14b82f09c7b 0x22ac720c12b0f9d 0x167c5a74e43831a) (w 0x391e2b088269c8b 0x3562720c1391c81 0x392e0058e4983ce 0x1ede07080d30f6d))) (q (q (w 0x21ea726c66d1695 0x4b43e44e4f8cda 0x1ec406a87e69ca3 0x34c3dd4e538f6e) (w 0x335c3f64e558386 0x2446488825c99af 0x110a72bc1c318f1 0x198a469c25d11a6)) (q (w 0x269c295425b84b6 0x39662a6847f13b6 0x35fc72dc07f10dd 0x397e03f84469cbb) (w 0x3841724e61877a 0x399617d83a09cc7 0xd8a733c12b1721 0x52411685d11b6a)))) (q (q (q (w 0x277a6dac6650e96 0x2f1c24283630b8e 0x1d225e3c665028e 0x3802734cddb0c96) (w 0x129c45a4e6b8446 0x39be13b83949cdb 0xbca575c30315d5 0x322a738c2a51916)) (q (w 0x10dc2f44c8b9532 0x7bc15d81b09ce7 0x39de18e82f09ceb 0x2a693c6771a4d) (w 0x39ee0738e7981d6 0x39f633c85a717e1 0x15124a2c07f1289 0x39fe0bd817700da))) (q (q (w 0x2b0a740c0090551 0xba41334e83860a 0xa8c30f4e8586b6 0x3a2605b84d69d0f) (w 0x346a4d5c1b71355 0xc446c04e8b83b6 0x3a361268cac9b03 0x356413580831161)) (q (w 0x3a4610285c09d1f 0x1742749c2a7171d 0x13c45164e958816 0x77c07482f6945b) (w 0x3a663038d5a9d2f 0xd72612c5a31849 0x3a7609e8e9b8536 0x36b274fc0150391))))))))) (q (q (q (q (q (q (q (q (w 0x1a3a750c5871abe 0x1c2a751c30705fe 0x89c70a4ea589da 0x3a9e09e800a9c2b) (w 0xd72754c06102ed 0x28246c24eab827a 0x3abe242877a9d5b 0x2634758c22b04d1)) (q (w 0x163464083ce9d67 0x35646864eb59646 0x3ade04088fa9a1b 0x16fa75cc3650741) (w 0x2b4c64f4ebb9322 0x102c6da4ad3944e 0x3af603f818c9b6b 0x36a475fc1d904d5))) (q (q (w 0x3b0e1ce8cac9d83 0x196a762c1350cfd 0x74469c4ec78b3e 0x3b2609587cc9a73) (w 0x2b325f6cbed0cc5 0x10142e64ecb833e 0x137c55b4ecd8bba 0x3b4601c83b29d9f)) (q (w 0x3b4e52482d9143d 0x3b5603a820504d1 0x311276bc3810371 0xe9c1d48c458702) (w 0x3b6e03a826a9db3 0x27fe1bf832513fd 0x347461f4ed99db2 0x213c3a08d7e9a3b)))) (q (q (q (w 0x3b7e0dd82649dbb 0x3b8631883270cb9 0x35ea771c0dd0cfd 0x2802772c2c1057e) (w 0x9461d4ee78e6a 0x3ba6427818c9877 0x18b2775c075131d 0xcc40dc462d892a)) (q (w 0x3bbe06e818e9ddb 0x4c409a867f00f6 0x30d47698c0d120a 0x3b4e0cf8ecb10aa) (w 0x3b4e76982fd1d95 0x2d5633186ff16a9 0x15dc2bd83d90b39 0x257c21983b29de3))) (q (q (w 0x6241734ef38c02 0xe8277bc2611deb 0x4c47624ef98352 0x3b8a77dc6871d8b) (w 0xc9c1d24ee381b2 0x266610789989dfb 0x18b6306862d0c21 0x1a3c35a878d0ac6)) (q (w 0x18a43064eff8d0e 0x3c063a881b10ac6 0x1a2a781c1ab0135 0xaa2782c07b00ee) (w 0x6ac1d04f07817e 0x3bce2528ef29e13 0x3b2a785c8a304b9 0x15a465d4f0d8cea))))) (q (q (q (q (w 0x3c461fd8a869e1f 0x13de359873109ed 0x180430185e316b5 0x1cc622c8d2e8d67) (w 0x312417b4b5b8d66 0x231437b80cd10c6 0x31261078348918b 0x342a697c06b0131)) (q (w 0x76c63582f11ab2 0x34441628d129a17 0x3c562b086109e27 0x3c5e6ac823504cd) (w 0x29ba78cc0e50015 0x6ec2bc4a6f83fe 0x191c24c862a9e37 0x27ac2ed462b8c86))) (q (q (w 0x3c7620d85da93d7 0x170a568cad10765 0x158478fc7a50ece 0x3c8e3b18ef09e43) (w 0x3c9616082c705e1 0x356a793c07f1155 0x3141c14f29839a 0x2e865d085fc9e57)) (q (w 0x205c3fa83050725 0x3cbe18287c69e5b 0xb9a149c6d90525 0xdf40dc46d98dc2) (w 0x25a2798c37b0dc3 0x225c12e4f338436 0x21bc2ae4897872a 0x2cb61138b2c9e6b)))) (q (q (q (w 0x29942ac81570725 0x54448288cd0dee 0x9141c54f378dca 0x211279cc35d06c6) (w 0x163c2f68f3b8c06 0x217437b8647072e 0x2894352884f0892 0x10f42ae45ed8316)) (q (w 0x1c9c4668bb3097a 0x3cb437b86fd109e 0x17b4092835d06ca 0x38479b82e30502) (w 0x139c3fa87db060a 0x238279ec9c70cca 0x3cf442444218842 0x3cfe0d281931e7b))) (q (q (w 0x4ee342869d0275 0x2a342cf3f102d 0x22644ae869d99de 0x33410286c89e7f) (w 0xbc417983630376 0x934124835e9e83 0x3d164e389e69e87 0xedc516844f1245)) (q (w 0x1c343558ba69e8f 0x14ec29e807f1e8e 0x3cfc3f089c71e8a 0x3af279fc7db09ce) (w 0x3d262ac874d111e 0x69479fcf3f1091 0x1a163428f4b8326 0xa047a6c9751e71)))))) (q (q (q (q (q (w 0x3cdc2f682e3024a 0x139c17d866501c2 0x180279bc7db102e 0x112422988451e86) (w 0x271c33288790aba 0x3d464bb87e09e9f 0x7cc03a81b11e0a 0xe5c0c6864706da)) (q (w 0x1bfc447885d0726 0x1d1611b874d0e8a 0x1e42c78aad0319 0x1c34422868d0c06) (w 0x14f4224844f08a6 0x1d142ac855d0a76 0x4942f680df01b6 0xc7c18a81b91e9e))) (q (q (w 0x205c3ed8f370fea 0xbec4e3866509ce 0x69434285ed9092 0x9ac3f047458326) (w 0x1d40dd8257155b 0xa4e05382929e6f 0x35827a7c5ab0c05 0x314c3314f538452)) (q (w 0x1c9c599852e98a7 0x157450e874107ea 0xdc63788370943b 0x27a2378c04f02fd) (w 0x18bc4a04f5588ce 0x3d5e332865d023e 0x17327acc5691929 0x33450f45e18bc2)))) (q (q (q (w 0x3d760708a1e9eb7 0x10827afc5ab1741 0x56c11b82b903e2 0xe2c0ac83950726) (w 0x9dc422415986ca 0xae65ad87e102b7 0xd941c5839515b2 0x1fd2210c66506b6)) (q (w 0x271c0c981251eba 0x3d8617e86869ebb 0x1d3452bcf3714ad 0x197426f85591226) (w 0x244e3328281058a 0x1d403f8cc90fc1 0x1e403e813a9ec7 0xd741678b549ecb))) (q (q (w 0x186429249139226 0xc044be4b558c2e 0x1e54094812700fa 0xdb41b78a1f12aa) (w 0x3841b2835d0502 0x3da61268d269ecf 0x198c4aa8a5710a9 0x255252bcf390502)) (q (w 0x3847b38a571226 0x1f6c4e386650326 0x295e0ab8a1e9227 0x1c341db84e5147d) (w 0x4a4093807d0d1a 0x14f40708a1f12aa 0x271c0c989130a76 0x3d8c59a41278fb6))))) (q (q (q (q (w 0xcc479c81b90502 0x64c09382fb0652 0x13942278902824f 0x49c3fa4913876e) (w 0x1d140d28f5d024f 0x3d7614a838a966b 0x12bc00580311c1d 0x2574332865d0c6e)) (q (w 0x41432e4e0f8646 0x3ce41ae82f3059e 0x378a7b3c3230cca 0x20ba7b5ccc91c7a) (w 0xa8c42381251eaa 0x137c7a487e09edb 0x5240058e0f1132 0x494191895d1eda))) (q (q (w 0x3a402c800a9e93 0x3db64ae82f306b6 0x196c0ef8b5b1505 0x14142818bf505ee) (w 0x383c0748a3b0372 0x3d2466f81490016 0x257433282a3052a 0x13940ac4f498646)) (q (w 0x337c2ad8559091e 0x1a7c37b87410842 0x1a8c4278a090292 0xd540c5865d0016) (w 0x3db4066810501d2 0x19944e3819305e6 0x4943ed832312ba 0x5664e381931e92)))) (q (q (q (w 0x2e9c2d58f631bc5 0x138438688450cc2 0x113c225845309be 0x22845a589e7120a) (w 0x1f82210c7db0cca 0x33403a807f1ed6 0x55e0ab8a57031a 0x226428182b91bc5)) (q (w 0x19940058e0f1476 0x287215cc32312ba 0x1c341db84e5089e 0x33bc3f0807f156a) (w 0x55c42a82b9007e 0x14ec29e88a1120a 0x271c0c9842119be 0x5647b387db0646))) (q (q (w 0x55e3a281a5166a 0x1f820acc2230bc1 0x55c40b42b99932 0x123e68c81b882af) (w 0x1ada34fc0751765 0x7ec17b47458cca 0x295e25b8444943b 0x228443d89550e36)) (q (w 0x276609689d8966b 0x55a68cc6651ebd 0x169c2c541578356 0x139c18286dc9c1f) (w 0x205c3fa884901c2 0x148409388168dbb 0x49e0ab81a50a8e 0x55c29981930dba))))))) (q (q (q (q (q (q (w 0xd7236ec281138e 0x205a7a4c16d02be 0x3d240c981271e7a 0x3d32093c1570dba) (w 0x1b767a485470a42 0x108279ec4ab0c6d 0x14844e385330326 0x6942a381270646)) (q (w 0x17b4342842182ae 0x108621081a50326 0x151c2908f671e95 0x55c2108f490dba) (w 0x1422093c1ab024e 0x197432d84a507de 0x19947088d5682af 0x247460087b08843))) (q (q (w 0x24744d087b48a43 0x1b7603f818e8d0b 0x9dc42a491d81aa 0x3006249873a9343) (w 0x355e01b8331023d 0x12d639c84b50a31 0x2f827a5c9d10371 0x9dc3f748ed91da)) (q (w 0x23de0e188f69e9b 0x105c03b8ee31219 0x146428d8c470922 0x279c49383db111e) (w 0x287c3d28b4b0cc6 0x35ba7afc12d0a72 0x11b4248841700f6 0x223c28c851b188e)))) (q (q (q (w 0x198c4f3892707b6 0x4b429c87a51696 0x38c341869a9adf 0x20f46b787d281c7) (w 0xc7c18a81b88d37 0x228425a8a1e9ecf 0x3d9c17944b593ce 0x276629c89d89ecf)) (q (w 0x287c39685110975 0x21f2288c8a113ce 0xd6a7b5c1c3077a 0x16ac2fe479f8f3e) (w 0x16b43014f6d8cca 0x2b2e2c78aca9edf 0x112c29d8ba70e19 0x198c43d89e7111e))) (q (q (w 0x297613b8a5c974f 0x23342fa8a590ab9 0xe5437d86fd12c2 0xe5252cc27708a6) (w 0x1fc7a048c5918a 0xe45ad85b29e83 0x310c1558f570c5e 0x6940d981b706b6)) (q (w 0xf427abc6650cba 0x23bc04284d90842 0x164123814d000e 0x230c28081a51eae) (w 0xfec5594f578cca 0x2ace415883b00fe 0x2acc6bf8549144d 0x136412883b50ba6))))) (q (q (q (q (w 0xaac0a6861700c6 0x6dc0c9835b1886 0x140432e81a5024a 0x152633288c30b1e) (w 0x1c5c7b8c07f0889 0x114c6bf8f738e82 0x13641da8ab39566 0x152402c814d11de)) (q (w 0x4940c98f570b3e 0x19944618501034a 0x2bc06545498fc2 0x3d5e1d78039023e) (w 0x2be05784af0195 0x13642c686130add 0x18042d98ab3076a 0x47c018809103c2))) (q (q (w 0x64c2a4824d1eae 0x230c09281b30fc2 0x1994280865d015e 0x35fa2a4c1b7034a) (w 0x16ca559c45317be 0x18bc6378b5b0842 0x6cc0db82ab0c2a 0x23525efc6650cba)) (q (w 0x18c02980970892 0x3340738101029a 0x69409281930a92 0xaac30a85d08203) (w 0x15261ad8c431bd6 0x18042d9857d09b1 0x19947ab811f0122 0x39c0d281b3036e)))) (q (q (q (w 0x16c2e5814d017a 0x88c2a48965049a 0x4040db81a5015e 0x337c28088c30cba) (w 0x6944e386650a9e 0x4062a68824815f 0x2aca057c127015e 0x3d5e422854984ee)) (q (w 0x311a7bac4af1281 0x1fc3e588111dba 0x2f7a7abcf571016 0x47c07580e709a6) (w 0x1804048808f011a 0x163c3f081931eae 0x140432e8f751186 0x153c66f81a50cca))) (q (q (w 0x207a048c1a5138e 0x2425efc27716b6 0x69479c8f430202 0x2460db8127015e) (w 0x2be04b80530299 0x1804124824f1886 0x156c1b28449108a 0x1bdc3a08393113a)) (q (w 0x3dde0928ee90cca 0x202c3e58f5f0fc9 0x3dde03f8f771ebf 0x22742ad8b8b1089) (w 0x3de633286f70e82 0x3dee3ea812d1055 0x233e6bf88cf1139 0x2fc005822100bd)))))) (q (q (q (q (q (w 0xfd41da84d9005e 0x23c0468443088a 0x349c30081e30892 0x3df67a181b30cca) (w 0x233c7be8f7b0319 0x3d8c7bc884f0e2e 0x15347bb8f391e86 0x6dc0c987e1104a)) (q (w 0x3df46bf88109ec7 0x1a9c42788d10e82 0x202c03f87cb188e 0x337c7bb8f391ec6) (w 0x1f840c988250a9a 0x44c0d281b7138e 0x24417d81150206 0xdec57a4091824e))) (q (q (w 0x39c05e8a388227 0x6e257ac14d000e 0x167c2478af51756 0x163c7ab85ab0b52) (w 0x140433288c30cba 0x2bd61948eec891f 0x271c2a78cdf091e 0x64c04881a50202)) (q (w 0x3052048c7e1024e 0x112c604448f8e16 0x1564137827306da 0xe5c7968a2d0ab6) (w 0x311c42786f70e82 0x20bc3fa87db060a 0x337c7af807f1092 0x6944e388250a9a)))) (q (q (q (w 0x1f8409381930122 0xdb635086f68123 0xe5a350cee7188d 0x14ec386436d86da) (w 0x16ec647453b8a7a 0x35fc1fa85130ba6 0x23340c68c9f14ba 0x814427871712c2)) (q (w 0x262437b86fb0dfa 0x14f603f8277072a 0x20922ddc3051d95 0x122c26c4127824e) (w 0xc40f28b770b02 0xbdc0fd8f75023e 0x3b446182a30cba 0x49c2a68dd70a02))) (q (q (w 0x1994191895d034a 0x313417b46fb8122 0x2dde186848e94bb 0x1a6410281bb04c1) (w 0x2eae1518e011382 0xa8c5d582fb1bad 0x1aac6234bab81da 0x1bdc0928ee89813)) (q (w 0xbec18a83931e72 0xa8c5d58dd706ca 0x1f6c6b788469757 0x24c403f8bab105e) (w 0x253417b4bab8a9a 0x3d9a4a6c665063e 0x64c5d54c4d9bc6 0x24409386fb0fc2))))) (q (q (q (q (w 0x2b3c4084c8f834a 0x156c6bf880f0892 0x249c3a08f671402 0x204c351884f0546) (w 0x202c6b78c470a72 0x69464787cb00fe 0x24c4093854d01da 0x199404887e10df6)) (q (w 0x4e425a40918326 0x12d609c8a1e824f 0x297237dc0e11931 0x29764aa8663019a) (w 0x2ad45d384e10e19 0x4a4227844b120a 0x1fc3ee8b351142 0x24440347dd8fc2))) (q (q (w 0x63409587da8123 0x1fc4508905156b 0x1f840c981a5174f 0x7546ad40918122) (w 0x3344378558991f 0x3b9e4828c3490df 0x634776cec51819 0x37c447830d1e5b)) (q (w 0x3d5e64c86631d96 0x3b9c0c6834518a5 0x3d7e42a807f18a7 0xbda048c9c70121) (w 0x97c1cb81bb05f6 0x15641fb8ea49ec7 0x1c2a1fbca2d150e 0x28b41fb85370a6a)))) (q (q (q (w 0xbec1408dd687ef 0x3d8a752c3930696 0x1a9c42788e70dee 0x3d9e2cf86609ec7) (w 0x3dde40c80e10fd1 0x23160cf86751189 0x5dc32e843516c1 0xdec332811302f6)) (q (w 0x24a089c0c50652 0x30c4110800b0062 0x3de61be806b06be 0x249c7bec4170a35) (w 0x3dfe29b87a51696 0xd7a7c0cc0f0319 0x378c5304f838442 0x3e1e035817c9f0b))) (q (q (w 0x3e2600280070299 0x20827c5c0370125 0x208640c87cd1ade 0x25027c6c89d1089) (w 0x2a8c09081190952 0x2727c7c03101d2 0x6e27c8c87b0892 0xc451d8da91736)) (q (w 0x91c0bb4f9396fa 0x3e0a7cac37d06be 0x384404e4f8386fa 0x1ac0be8b451f2f) (w 0x51401881b906fa 0x30c0054f998cca 0x3e640dc8f951f06 0x16ac4194f99828a)))))))) (q (q (q (q (q (q (q (w 0x6ec0e182030b4e 0x3e6c4d882609f37 0x239c37b889704ee 0x1a94353884f0d22) (w 0x67c33a80e11766 0x44c7cc80370fea 0x1f84412814500fe 0x9dc5ad8abe8227)) (q (w 0xd741b680c70502 0x19d4332837d1f2a 0x26c603f81b9033e 0x3e541b680c717bd) (w 0xcc44d881b906fa 0x199408982fb12ea 0x1f8403f819f0cea 0x27bc04e4113828a))) (q (q (w 0xecc01880250ad6 0x150c4588f791436 0x30c15582230a3e 0xd741af817d018e) (w 0xdf40358f951f06 0x137c437451f828a 0x21be0628d6d0232 0xc428380f70239)) (q (w 0x14cc2a0886f0072 0x3141ae817b0536 0x1bea437c14506f6 0x1f843fa819f0cea) (w 0x31c4af85068df7 0x207c06681190242 0xdb4140827713e6 0x67c33a866506ba)))) (q (q (q (w 0x27ce1b28eca9363 0x23f40dc80371362 0x21bc28f86fb0fce 0x1f8403f819f0cea) (w 0x153c0488113028a 0x11645a28ad08a3f 0x9dc40f860308b6 0x67c33a866506da)) (q (w 0x1bec0ff89f3028a 0x147c17d8975066a 0x1fc33a80910226 0x44e2a781450fc2) (w 0x2a28fc07f1189 0x2df40dc8f931f06 0x112459a47e792ba 0x2bf45a2817c90df))) (q (q (w 0x6e4422806b1e86 0x19d4332836d04ee 0xbec5be807f033e 0x1b843f081450fce) (w 0x2a1b6c14516fa 0x3272462c35f0f46 0x116c5a283b3018e 0x2114030809d08b2)) (q (w 0xd9428f82770016 0xc7c51d895d118a 0x19941b681b3006e 0x44c0a28b7d0fc2) (w 0x2092089c54f0122 0xb140dc436d8df6 0x494773818c8a3f 0xdc3d146fb833e))))) (q (q (q (q (w 0x1802462c2210372 0x19d4332884510de 0xe2c52c824d033e 0x2c462835f06ca) (w 0xa544ae86750cca 0x1fc7c786fb1e82 0x1f84048819f0646 0x1bea437c36d0226)) (q (w 0x3cfa37dc7e100fe 0x44c1b6886f033e 0x44c437819f0bda 0xdb626f81208227) (w 0x54a089c1131049 0x9422f6c005000e 0x18d432e486f86ca 0x19946ba8b610072))) (q (q (w 0x231609c87e28c6b 0x48404a802301ed 0xecc2d4866091fb 0x19824d8c66516c2) (w 0x2ecc7a649f38b56 0x19d437f888f072a 0xdb44334abf833e 0x27404984490046)) (q (w 0x15c4444ad18062 0x2df604e80990072 0x137c02f808b0241 0x384422e8867084a) (w 0x3dc0058b7d0892 0x31c55f874d15a2 0x5e41b2824d048a 0x22e035866502fa)))) (q (q (q (w 0x2d8401c8e1111f9 0x23f63328543168a 0x5e404580c716b5 0x1ac2a7866511fa) (w 0x2d1421086608117 0x2144a1817916c2 0x22c00380090186 0x22e035854f0cca)) (q (w 0x111443384b7031d 0x11244278717119a 0xe4c04e86f70dfa 0x5f40bc8365021a) (w 0xbec035819f0cea 0x1bf65ad88448843 0x10842998541119e 0x19d4332808b05f6))) (q (q (w 0x1f842a7807f033e 0x5f479581788117 0x23f62d781b88843 0x19840bd80c70766) (w 0x1b431a8b610706 0x15224a1c6650842 0x26c433088450b1e 0x14cc2a1854116c2)) (q (w 0x67c33a86651286 0x24437d808b15ea 0x44c412854f0fc2 0x152605d88a68117) (w 0xecc06384ab02f5 0xe0c330865d11fa 0x1994191863516c2 0x150406381788c6b)))))) (q (q (q (q (q (w 0x229e06281188df7 0x3a451d80310372 0xc46d4809291fb 0x1ac0a1813f0016) (w 0xecc01c8f969287 0x26c603586650646 0x5f41b28a590df9 0x250c37d89b10a86)) (q (w 0x1994191819f0cea 0x108237ec06b0fc2 0x235c31a806d0a86 0x153c19186fd11fa) (w 0x22e08980910116 0x19d43f08ba7100d 0x22e089808b033e 0x10860cf86751931))) (q (q (w 0x314a31ac7df107d 0x1f8237ec19f0cea 0x1f7e0cf86751ebe 0x21dc225849b0e75) (w 0x3d1c2738b3513ce 0x67c33a836b071e 0x3d5a46bc07f0a1a 0x235c03f819f0cea)) (q (w 0x153c40388490fbe 0x1f8408988250116 0x63409288968117 0x198c48286ff11f2) (w 0x44e0cf8675186a 0x20ba3efc7e100fe 0x235e04588978a9a 0x23f6332892d0c05)))) (q (q (q (w 0x250e5a585130885 0x38a47ec8fd1089 0x98400a88fd0386 0x12c407c835f040a) (w 0x1b843ed48fd824a 0x197409082cf0402 0xd9476582fb1186 0x4cc4a1844911fa)) (q (w 0x3340c68c47026e 0x2554482871b11f2 0x19d43328c350cc6 0x9dc03f8501033e) (w 0x22c3ef88d70fc2 0x24147c046e18122 0x67c2108c3501ba 0x1b86370884891fb))) (q (q (w 0x25343008f431bc5 0x250c092844906ba 0x30d4482871b031a 0x26c60cf86750cca) (w 0x2e1a3f3c94d0fcd 0xaf41b8494d863e 0x1d7a52cc6750c86 0x70c52c85991dc6)) (q (w 0x4dc1af820504c2 0x311c0c68a2d024a 0x241446688f90f22 0x108461a866310e2) (w 0x1fc19f819f0cea 0x2b2c321442186ca 0x9cc1c7842094b3 0x235c3ef827704de))))) (q (q (q (q (w 0x250a210c6e10fc2 0x1c6c3c8818d14b2 0x199461a88710d56 0x1fd23efc19f0cea) (w 0x19d42dd44218842 0x1b8421087f50b77 0x1fc4d8815a8843 0xd942a6882f0226)) (q (w 0x44e3f0807f01da 0x3b45d587e71089 0x6344a181250892 0x3b2c482871b05f6) (w 0x14f403f863b186a 0x44c0cf86750a9a 0x1b8404887e10842 0x3cb2089c8d70116))) (q (q (w 0x326437e890501ba 0x1fc0cf8675186a 0x1fec3f0842186ce 0x19d43f08ed30a9a) (w 0x15343f4854d0ff6 0x7c64884d88a7b 0xbdc0908d5303f6 0xc8c4618dd70cba)) (q (w 0x20b4280853d01da 0x201a29ec54d0cca 0x67c61a89051e4e 0x24404581130a7a) (w 0x3b8c60640918fc2 0x6343f1813705fa 0x215476589051e4e 0x67c33a8c351932)))) (q (q (q (w 0xa646eb453d80fe 0x31408e46e1862a 0xc142108eca8dfb 0x153433a87fb0fd2) (w 0x200415e87de8843 0x3a0c47e8277182a 0x67c33a87e3060a 0x3b9c79347df80fe)) (q (w 0x14f4210819f0fbe 0x2972210c7e10842 0x19d403f866316ae 0x19d41fb8c148a7b) (w 0x213c3a086a3124e 0x3c9c7b1819f1e4e 0x19d4403836700fe 0x108444b80ed033e))) (q (q (w 0x1f8404581130122 0x1bac37b8ea487ef 0x4e479386a3109e 0x1f8444b83f7100e) (w 0x244210819f0cea 0x287a045c08b0226 0x1ec7828c0f01b6 0x243c551800a8123)) (q (w 0xfde3328ace8227 0x2682210c6c705cd 0x2fa413046c78ce6 0x15a471147df8692) (w 0x235e31b865c8fcf 0x292247ec1f70b0d 0x2d7c5c649438516 0x26c621a80949343))))))) (q (q (q (q (q (q (w 0x119628d84650a31 0x27ce332833113e5 0x296619486310cb9 0x297633285dd1515) (w 0x191a545c1c31b29 0xa741ae4abf89ce 0x2b3e021868a9597 0x1f62568c37b0371)) (q (w 0x83c6e04b359e5e 0x1dc63b885da96af 0x2df6272844f10f5 0x25a23bbc1f90eed) (w 0x5e25c3c5fd049a 0x8ba5d3c3830496 0x9146db4bab8f46 0x2fc42d4bdf8b96))) (q (q (w 0x18725f4c61b0c3a 0x241a629c61b1e0e 0x167c4d04c918cca 0x327612685ca9343) (w 0x2dce1da8b73144d 0x83c6b6c07f04c1 0x22c40b4d758386 0xd6c14082e68117)) (q (w 0x26842808b8c9b2b 0x167656d859c9343 0x714231c4630e05 0x12e41ff83f9089e) (w 0x398464d8b5910fa 0x1ea446883bd09ce 0x1c3256dc7a70e52 0x61c0c4868d1efe)))) (q (q (q (w 0x12f25c6c07700f6 0x190258fc4bb163e 0x14d43c5870d0b2a 0x36c4f380910d1a) (w 0x1ec03b8b1f030e 0x1ca4438879109ce 0x6147be40918f4e 0x24429b89e70aae)) (q (w 0x21c43d28741124e 0x6643e5409189ce 0x19061078a7c8b2b 0x14723c5c4df16f5) (w 0x2a53ec1370802 0xa2c3204b1f854a 0x20d46ba883c96f7 0x362a3f8c8030fe2))) (q (q (w 0x1a5c320483d8386 0x38403f84209aeb 0x1fb472b88308843 0x25fc2e14e238ffe) (w 0x201400b859707f6 0xb942bb828d050a 0x70c43e82e118f2 0x1d9c3d387570d22)) (q (w 0x1f8a2cbc5610f4a 0x1d9c2b0859716ae 0x2dec3f545978f4a 0x1fc471185970ffa) (w 0x1e9437587a70d22 0x4022cbc66311f2 0xb943fd8b5781c2 0x209272bc1c318f2))))) (q (q (q (q (w 0x1fcc03f854d15b6 0x209256dce570fd2 0x2d5c7164e5781c2 0x2b6c3fe87eb104e) (w 0x23e42cb87f11c46 0x165e3d386630d22 0xa2c2a68e5705cd 0x184256dc7ff1052)) (q (w 0xa2c52585c30a2a 0x1d9c3d38785041e 0x14562b088070f4a 0xa2c1308ef51495) (w 0x23e43d38691041e 0x3dac0804b578cc6 0x210428a8b570ff6 0x20e43f887f50386))) (q (q (w 0x1a6a28ac66311f2 0x32623f8c7d30332 0x153440e80e10332 0x1fc63e987f11052) (w 0x2dfc0db82c50f3d 0x2da432d850317ea 0x199451e4b578cca 0x1fc63f887ec947b)) (q (w 0x1e944938dcf0fb5 0x20925faca3d16ff 0x2fd4711cf6b112e 0x145451e87f10fea) (w 0x211c41c87e10116 0xde40d383a68a2b 0x2dfc71147f18cca 0xcbc2cb88410fe2)))) (q (q (q (w 0x22c3f0851505f6 0x6e228ac8390fea 0x1454423459786ee 0x170c6ba876c8a2b) (w 0xa2c107856107f6 0x20923f8c7f5100e 0x1fc4417854d0842 0x70c403820f0516)) (q (w 0x360c5d944218fea 0x20bc2a6882500fe 0x1d6c44787391b9e 0x1f6c2c785770eba) (w 0x15842108d6916ae 0x20e442388410386 0x14546a2832f0fea 0x37e2210c7e10116))) (q (q (w 0x1994145899906ca 0x15343ee88248a2b 0x1f763e487fb0332 0x6643f8c12b0319) (w 0x201c5bd87e0947b 0x21043fa87a50dd6 0x841b684bc96af 0x64c17d83b50056)) (q (w 0x3264716858d1976 0x209456d80e10376 0x1ffc3f688290a9a 0xdb63d387290d22) (w 0x15341d381a70f9d 0x38b409580e1104a 0xd2452582fb06ca 0x1994107828b0a2a)))))) (q (q (q (q (q (w 0x1bac3d386910fc2 0xdb404588070f4a 0x1f842b7842116ae 0x11142248f028a2b) (w 0x32ec75a83b50042 0x153413081bb0b1a 0x1f8c3f4820f00fe 0x23e4468836d0a2a)) (q (w 0x1f8404586630f52 0xdb65ab84210ade 0xea228ac665074d 0x22c28a86651216) (w 0xdb404581ab1217 0x2684422436d908e 0x10842b786711a8a 0x1fc51e436d86da))) (q (q (w 0x390a210c7ff0fa6 0x1fec3e7807f0332 0x373c64f87d49343 0x1e9449383fb00fe) (w 0x136251ec7a911a2 0x2d5e0738adb8906 0x36b25bdc665185d 0x130408e4b7f83c2)) (q (w 0x19941d44bf5899e 0x190c4244d758116 0x18946fcc8710f22 0x216a711c2fb17d2) (w 0x395e30f84d901ce 0x395c730c45f0e1d 0x155c4d0842109be 0x37e43a0888f0c4a)))) (q (q (q (w 0x337c17d88710cc6 0x2afc42445578a9e 0x153441288710f22 0x163c711857d0aae) (w 0x253c30085fd0892 0x6e41d38381049a 0x35d417d832b064a 0x1f84045866516c6)) (q (w 0x311c4d0436d86da 0x22c0d5836c8aaf 0x2afe0d58b6286db 0xdb6045836d1a8a) (w 0x21126bacb630115 0x199476c4df98ce2 0x393a72bc08b1c47 0x2fb464b84531b06))) (q (q (w 0x212427387dd041e 0x1f84331888f0842 0x153c28688251bf2 0x395c33283a706ca) (w 0x1f761b68d750116 0x223c2108a3d1341 0x1f742a68e230cc6 0xdb46fc87e10116)) (q (w 0x1f76455880686db 0x242c04581ab06d9 0x293a1b6c08b0356 0x28f618d890b8cca) (w 0x1f7a1b6c08b06da 0x239c35186eb041e 0x1f7e3328a910d4e 0x283a548c90b0115))))) (q (q (q (q (w 0x155c3e44d758332 0xe9c1928c448aaf 0x1fc6944c458cca 0xfdc4b2844907ea) (w 0x19941d38c4512e2 0xcbc6a287e10356 0x3116045836d1522 0x24c212803908b9)) (q (w 0xebc5604d298132 0x103c22e856d0a46 0x2746a384250b16 0x9400d80270552) (w 0x34a402b8085000e 0x934125896517be 0x19940d583a70372 0x3114192832b06da))) (q (q (w 0xdb60458a91065e 0x22c62086651951 0x6ac5bd436d86da 0xdb6045836d0a47) (w 0x2a461798aa31e31 0x22e0458a3d06d9 0x2a1b6cec90ff1 0x243c0a64b7b8816)) (q (w 0x6743da4c4586ba 0x2e245364ca9833e 0x3542884b898cca 0x19946ff451189d2) (w 0x6740cc87ae9a53 0x24742298a0a9c47 0x114c0958a0c9417 0x1ebc3df87b300fe)))) (q (q (q (w 0x395e1b68ebc941b 0x20ca752c6650745 0x4e44024eb5877a 0x13d44024ec9905a) (w 0x30141248b049d97 0x1f1427a88489da7 0x155e03f85569db3 0x1434773ccdf13cd)) (q (w 0x3b2e76587b29deb 0x3c0e129808b1db1 0x3bd618e8d291dea 0x333a783c91d0f89) (w 0x395a78cc8230a9a 0x337a4d0c9a10a9a 0x223c4d041018202 0x395e08085590e9a))) (q (q (w 0x3c1e129808b1e0d 0x3cb672b8f2b8d56 0x22c77a8f191a52 0xe9a77ac31d04a6) (w 0x199477a8f2f8326 0xa642b48a609deb 0x282c4224f3f94e6 0x35fc4224a0b941a)) (q (w 0x199477a83a2941b 0x3d0618c83a29deb 0x3d1e3e284e91049 0x34a4795cf2b0201) (w 0x94c0458f190ab2 0x332a7a6cea5063a 0x2ba7abc5591a52 0x93c7c48c431b96)))))))))) (q (q (q (q (q (q (w 0x18040dc8f430492 0x156c42b844915fe 0x3d5c6948ccb1afe 0x22c3328f4d0a1a) (w 0xc741898ef504a6 0x19947a088791d4a 0x1042057c6651e5e 0x2d42f4852f1b6e)) (q (w 0x55c1d8849d0012 0x1324284854f01ea 0x196c2bf8ec70b4a 0xbcc5308aa3154e) (w 0x6dc16082cf1e4a 0x2e2c5054c438cca 0x22c3328e570aba 0x15347a34a0b84a6))) (q (q (w 0x282c41782530116 0x1ebc09587b29417 0x223c4d08ebd123a 0x94c0458a0b0e9a) (w 0x2686057824d0702 0x156c22486011419 0x1082505cccb0cca 0x146c10783f512ca)) (q (w 0x1ccc2ab8139069a 0x1d343a0888f0d2e 0x26842868ccb1416 0x310c0dc8381049a) (w 0x2bc1b282530116 0x22c78c8f2c8843 0x3c0c2ac455784a6 0x155e43c85571996)))) (q (q (q (w 0x155a4d0c0af06fe 0x26842abc1b90702 0x2bc62080af0842 0xc742cb85568843) (w 0x108605784210626 0x22c2108b111c45 0x3d3a210c0af04a6 0x6a467c45578cca)) (q (w 0x196c2648a1c8b2f 0x268618c8665154e 0xc64505c6651625 0x155c4224b138842) (w 0x2e2e2ae84530892 0x2e2a080cf070201 0x15347a3842110f2 0x3c4a5c5c2530116))) (q (q (w 0xbdc1798e210546 0x34644158e5d019a 0xc643328b8b19be 0x6cc0da8b130712) (w 0x21025c5c0af0842 0x1a8c49387db1b9e 0xd4c6908c7f0dba 0xbdc17880cd06a2)) (q (w 0x39f46a4855703f6 0x15642ad84df0892 0x6cc0da83890632 0x26845898ccb015e) (w 0x10845c5850d0a9e 0x1f6c03f8c46815f 0x2bc3a6888f0aaf 0x1562057cb131716))))) (q (q (q (q (w 0x143478c8b131e56 0x2686129808b015e 0x4040578f1913cd 0x2c4c4d0874d111e) (w 0x406129808b0a1a 0x26863a08ed90ab1 0x155c4174b8b909e 0x40466f8b8b0aaf)) (q (w 0x94c04580af1626 0x156c2298856815f 0x2c4e43c81018ab2 0xc640578a0b1c45) (w 0x205c129808b0842 0x63439a8d2c815f 0x5f425680c88843 0x6a455d4c4382ee))) (q (q (w 0x2ede33c8bb69997 0x6a472bc67b074d 0x262e2cb898a9deb 0x270224dc49b17a5) (w 0x186456a4bd38046 0x3172781c52d0a62 0x3c1e17b84dd005a 0x199a792cc191435)) (q (w 0x35e2795c38d015e 0x21ea796c38d015e 0xe041d14f4188a6 0x3d5e3ee882e9e9b) (w 0x3be27afcb110741 0x160c26e4f638702 0x3de622988449ed7 0x27404989671175)))) (q (q (q (w 0x4e441748bb80c2 0x35d46664f7d900e 0x10b42a24ccd9d96 0x210462488069aeb) (w 0x6d46ee8a689f03 0x3776029809294d3 0x15721b6c36d143d 0x36cc3234f8f9ef2)) (q (w 0x21027c9c7a710ba 0x21127cbc807041e 0x33464c4f999f26 0x21e643c8f8e9f3b) (w 0x6d46474f8f833a 0xc741c38f84991f 0x3e7e33d86b69f0b 0x3cd603f84531e69))) (q (q (w 0x15626eac2951ba9 0x3cb47c74e5b9cb6 0x19ec18c8dd09f1f 0x3be61bc8ef89ba3) (w 0x2902796cf2d10f1 0x3b647d0c38d015e 0x174207ccf8f01f2 0x21c44b94f8f845a)) (q (w 0x135c70384dc92e7 0x3e8e2c889729c0f 0x5ea669ccd30ff5 0x168c4b44fa58352) (w 0x3ea633d8fa78366 0x1e4422a84570935 0x21c472789e710fe 0x37447c244558b22)))))) (q (q (w 0x21fe07c87c48937 0x272601584cb1391 0x3e160dc837f1c45 0x3cb47d5c1930751) (w 0x3eb60d38f5e9e5b 0x6e41d686e114f1 0x3c2253cc5690bd2 0x2c68b8a79049a)) (q (w 0x3a5c445867b0ad2 0xa647ce82f294f3 0x23346b94d178372 0x83c095834d0dda) (w 0x201c42088450fb6 0x345c7b183a106ca 0x3e8433d8a790356 0x53ccf2d10fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(29,116561924137097),(69,14966702233),(72,316949224269422262507725512719),(87,1004403330808021039),(113,25993897478173524536410118),(124,869295341986766873),(128,106394622792095409355063328),(137,6936818046012461826194),(147,4722780864068981317664),(151,12765561280206010277917),(157,27202970889757340920266758),(165,914332989407846546),(167,119859250954395),(168,3383607),(171,77380440032884794013974680),(172,1058458625931436205),(173,131945757810735),(216,222104838832168),(301,576487143736950822),(321,17833685210871661313736710),(324,136355885252797),(328,34456378341592113233592338),(329,34456525915544701768908806),(346,112443752355270242096283730),(348,95666101813270),(358,121508719665298),(411,1116998273120780440),(413,1116994424628682904),(428,6899906541816393212043),(438,64684394240809997185581078),(440,2250764014361208225820),(450,105565801365660),(451,9187564022332975931565),(469,220457719136328),(482,14462706768234112671750),(494,13208332681419164295238),(507,1085496717779533997),(528,3948017612969488891918),(536,6346400623067902591112),(554,38690090853206458142228512),(560,27506272503542194532073478),(561,284752506234715910802440798214),(562,104576326562183575138156550),(568,34457559077345613054541842),(583,25390246441301327309316143),(589,616567288468572639522555617454),(602,576510784042172438),(635,36271058496239748084465688),(648,576510785921220633),(650,122608500048032),(655,134702188298408),(656,1116992773347090489),(657,122608499892377),(658,77380440032896890051510454),(669,224306613780509),(670,824194469158314016),(675,14832844956),(676,828762947153240211),(683,1288149350664757280),(690,224308023312483),(714,105563585773601),(715,136902151053469),(717,36271648864101102147436584),(718,297139463225581012236298698758),(733,66524816048183),(743,1085496717980573866),(752,1058458625931321514),(755,633900262407328933055170969768),(758,119859250946183),(760,1245217),(763,15906709713),(765,77380144830936418998681800),(789,931043344366741608341088698420),(790,112443752355270242096021554),(794,9150639005139001606187),(795,1103498469489172659),(799,911162559004888571988586995760),(800,11585037213481465954351),(811,9445854494553496297657),(817,3539072),(831,213856219643910),(832,34758831188952051322503190),(833,216055242899462),(834,1116998270905163831),(835,213308745809960),(836,34456525915544702910005266),(837,222652312666118),(838,224851335921670),(839,224853617901608),(840,3449143),(841,316946806048744554688024018976),(842,1932114615060791328),(843,3547451),(844,750248187656624817233576853518),(845,599233706930532178887803527200),(846,102816082444422),(847,1288108114348269600),(848,3948017612969488916494),(852,70370891874318),(853,2351232),(854,216057524879400),(855,218256548134952),(856,220455571390504),(857,9445854494551885611181),(858,3187043),(859,1153027620029792429),(860,3186983),(863,3186987),(866,157233853964302),(867,508942496047685664),(868,1734183115005916004366),(870,316946806048744545341571121166),(874,11437526296992653131814),(876,576490992228941846),(877,207996898847108949220239237138),(878,157233317150742),(880,1094492919233421465),(883,3547447),(884,3383611),(885,3416379),(887,1693419988129865753),(888,66497856824778177679360139),(890,136355079839911),(892,3088705),(893,66196547657538609962229900),(894,65288783476248604570755222),(895,3547457),(896,999917878962176135),(897,3099395317538511470598),(898,218258695880776),(899,3318091),(900,3318099),(901,222656742391880),(902,224306009833544),(903,576519582350270546),(904,181974812164168),(905,47833453641753),(907,3383631),(908,2744448),(909,3514703),(911,7584055384),(913,4722776358269995270214),(915,3383639),(916,3449175),(918,3514711),(920,16174973137),(921,3383643),(922,2842911),(924,3514715),(925,3431499767861029175324),(927,12322906983029065572432),(930,1004408832326566061),(932,1099011914909311159),(933,8191340772507713495179),(935,837771247530205330),(938,35063091988392191936053318),(939,3449191),(940,3481959),(944,33853797224871843798024232),(946,3383659),(947,3416427),(949,3948044635120968810538),(952,1783487032405360684),(955,126455515504777),(957,8191345281055680061587),(958,576508586428514329),(959,8966117539351138853014),(961,977380085656101010),(962,3449203),(965,968382781602865235),(967,96718788228419618752167965),(969,38690090862202111517982752),(970,576491542320398358),(973,1153054010590757069),(974,36573880323514957748928556),(975,8633923006042299809964),(976,70374918914128),(977,94018982731912),(978,3408000),(979,3440768),(980,3473536),(981,576509136654090262),(982,1035943925054292115),(987,117657945169943),(1006,1288131754116513806),(1007,5821603735843010713718008563752974),(1011,73450914551752539801723014),(1016,1288061931168702478),(1037,936833944040595592),(1040,599228873367202145805271425056),(1041,136353804386393),(1054,108203104088588605979025455),(1061,1504264404861640778),(1062,14832836817),(1063,3383583),(1064,2629919),(1065,1117019161626460249),(1066,576496490458251296),(1067,1117024659184681049),(1068,316932297167909148723666690062),(1069,837771247731761298),(1070,3449209),(1071,1094503917638443206),(1072,119311441690777),(1073,3383599),(1074,36574175471417936736157721),(1075,193519952724033),(1076,13872496542763753201752),(1077,1035947773545725979),(1078,2892063),(1079,1062944631224893501),(1080,3383424),(1081,38690090808156164995727385),(1082,157231907782663),(1083,576527280542253112),(1084,131949985988640),(1085,70374650413088),(1086,4722884455657577693222),(1087,869295343598043183),(1088,1445681871819456526),(1089,100617260548153),(1090,9150666051479267770566),(1091,119311240405195),(1092,71334740879533037279838348),(1093,1094475876802961555),(1094,73450766883216111613165715),(1095,3547423),(1096,7464226349789387355817909219360840),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,14967038042),(1100,828762948495417479),(1101,130307833077932),(1102,96718788444595699400957984),(1103,1080983767806247005),(1104,3506304),(1105,2482463),(1106,8855139778499468304443),(1107,55617266144289887205113992),(1108,8523395679932774555783),(1109,1288079525166710798),(1110,11142315338119512449038),(1111,1044962120431952007),(1112,1094477525801844870),(1113,8633918497494601515146),(1114,136355885252793),(1115,999917328803635350),(1116,126457864577158),(1117,594282249595330552679799808136),(1118,1062978716421144715),(1119,2629947),(1120,1044962122311065775),(1121,9445854489604284416153),(1122,837769592356388891),(1123,103914385440826),(1124,106115288629401),(1125,55314591967526261657600136),(1126,3514721),(1127,38689795606195695553732640),(1128,3481935),(1129,2951812344557387202574),(1130,4722780858017976107030),(1131,633900563716334017194692632755),(1132,102814874558598),(1133,38689020838453646253965344),(1134,2580767),(1135,707150362641645626),(1136,3099395317540793450536),(1137,127005875364010),(1138,1094495120471548102),(1139,3481903),(1140,316932297315451575566598406158),(1141,1292563332980850710),(1142,10588949062300115591190),(1143,1053958323832209555),(1144,2547999),(1145,1035929630799093894),(1146,576486593645559822),(1147,4722830383871055749134),(1148,3547439),(1149,96218878427275),(1150,1044962122311082153),(1151,1040432131183337622),(1152,1117010367546597430),(1153,38688873246482259215908886),(1154,3514655),(1155,9445854496201354182809),(1156,77380440028378443594170535),(1157,122608500015257),(1158,213310893555784),(1159,103366643826827),(1160,1589797059895312398),(1161,576508585958440982),(1162,8191340775807120490643),(1163,129205167055014),(1164,1062978718233223343),(1165,98416693690502),(1166,1288077325338148889),(1167,1094504467595583658),(1168,2892111),(1169,194069171585038),(1170,4722780858020526293006),(1171,3416411),(1172,1094503917571162290),(1173,136904835915888),(1174,136904834941030),(1175,2744607),(1176,16644571265),(1177,1085494517078286505),(1178,3247018808625516978190),(1179,1044962120432017583),(1180,8929260079443331440723),(1181,85766269542459),(1182,8929206021953145167936),(1183,13208413754460270542886),(1184,116560246309013),(1185,4722884429816101527578),(1186,216198623187435542),(1187,9445818460808272208006),(1188,8191327264458348347539),(1189,999917329071677587),(1190,7969817691493806317718),(1191,9445849990953869033640),(1192,100617059377294),(1193,1035930179346415643),(1194,70370891841550),(1195,16644964481),(1196,869297544702107818),(1197,842274297670189203),(1198,842274297670213779),(1199,140753663369417),(1200,3481969),(1201,72846304000435343800713352),(1202,129206173802669),(1203,131957301846188),(1204,1153054011463368876),(1205,9445818461904763715753),(1206,8486484158686758821927),(1207,3039543),(1208,851282596570955932),(1209,576527279736946744),(1210,102816753819802),(1211,102816082665614),(1212,316932297315501120111107112986),(1213,58337054090517623562469515),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,129207784136843),(1217,3416435),(1218,11142315338119445266446),(1219,1612380482732572742),(1220,316932297315451575566866841614),(1221,633900562867666694564205658281),(1222,129207784038539),(1223,96218408665131),(1224,3481963),(1225,103915594293390),(1226,11585073225236054728730),(1227,13355960682153647882282),(1228,4722848401019082522671),(1229,11437445227251558137903),(1230,905332938857848998),(1231,1657395039200673840),(1232,15201234093015732813856),(1233,1094495120404332698),(1234,999917328870465671),(1235,8191349782456284315798),(1236,100615380688935),(1237,1116998273120706712),(1238,121510196502728),(1239,9445854495101909868745),(1240,8154397742012795306120),(1241,8634112159971199967296),(1242,7084382990303103352984),(1243,77380440032895240448442568),(1244,1914089222441615402),(1245,69519986937908557633470598),(1246,8486326530506415587462),(1247,140750441848992),(1248,1094477526070509718),(1249,1094477526070542490),(1250,869297544030929050),(1251,1572993),(1252,14564253847),(1253,8191322754810400415879),(1254,133605831188693),(1255,8966135555399117086874),(1256,1153058410180837545),(1257,999917328870744214),(1258,121509793349768),(1259,118209782145162),(1260,4722776358816395272214),(1261,999919527894032538),(1262,1288077324331466777),(1263,1094498968359362743),(1264,133056142303399),(1265,828762948898046099),(1266,931008289687328761768179146777),(1267,70374918914080),(1268,576511335945879578),(1269,4132561606655254822952),(1270,3357699280767241740306),(1271,127007620407462),(1272,8634076146574324023500),(1273,9187564038827596390553),(1274,130307833176236),(1275,132506990739649),(1276,109412682498185),(1277,136905372786896),(1278,1288079525166710806),(1279,1153027619626918041),(1280,1558304301117038621),(1281,73448995856160252103032966),(1282,8523206506205483950226),(1283,9445818460807399899309),(1284,134702725243050),(1285,122608500015261),(1286,193530153369632),(1287,1288061931168702486),(1288,7933050323380293140618),(1289,7674746346958362968204),(1290,38689020838453646253621274),(1291,70371898556442),(1292,1585337445162647584),(1293,1117026313418997970),(1294,1049439880529387670),(1295,70370891874326),(1296,1085497818096238760),(1297,136902151184556),(1298,4722762843619466625046),(1299,202317723697256),(1300,8966176068551893532811),(1301,1085494518957400233),(1302,1585337445699362848),(1303,12987084355170455519257),(1304,14967029851),(1305,121504625524768),(1306,576517383058546710),(1307,8670987639222433071242),(1308,69521204589670402100478086),(1309,100616656593031),(1310,122608500007065),(1311,576509136654090295),(1312,16711925953),(1313,16712081630),(1314,8966176068551625236614),(1315,56221766037669437796352171),(1316,576493741612089370),(1317,576493191252230170),(1318,8486502191785355919560),(1319,140750441873561),(1320,50583440990233),(1321,1396163716999209010),(1322,1153049610664878240),(1323,12322825909438941159438),(1324,9445854495651665453209),(1325,109413756493959),(1326,132506923557069),(1327,74962440756647601322213550),(1328,8486331036855090659496),(1329,1562819445616410656),(1330,1288077325875019802),(1331,13208413754460270772294),(1332,74962366987675259633025193),(1333,950360688727310483),(1334,9445854489055267061929),(1335,1040455771153162409),(1336,1121523315976364201),(1337,1121529913046130869),(1338,8966176093294126874824),(1339,1044962122311319752),(1340,330792846020496098748956736415658049658912),(1341,1121530463808970968),(1342,1558304301049856011),(1343,972895731106103367),(1344,5192913426124863505728079415009431),(1345,1080992019110232231),(1346,1121529911972389045),(1347,1558296054712582203),(1348,8670969634721743126733),(1349,13208337187767973240879),(1350,75264118773201901591347400),(1351,1062978719844090060),(1352,828762948696744074),(1353,869297544366366874),(1354,1504258906229702730),(1355,851278747542053002),(1356,98416425255046),(1357,67103352950441142341681286),(1358,1612380482799722594),(1359,100953497265085990207881230),(1360,96718234826095207838384153),(1361,101167352135815),(1362,936831745017315463),(1363,1121530462130938039),(1364,136355885326525),(1365,2629760),(1366,11141234734),(1367,133605831123122),(1368,184170345349134),(1369,4722875446808317132832),(1370,1288115259294613518),(1371,9187573055923462799573),(1372,3210111812980367835146),(1373,1153027619090071709),(1374,2842752),(1375,16711688345),(1376,9150679551831715512498),(1377,576496490189815840),(1378,186368428949510),(1379,100615380738099),(1380,8523395679382683443335),(1381,1094478076094881946),(1382,576496490458316832),(1383,1823981489793130502),(1384,851283145454321821),(1385,111233498888057286883606542),(1386,1080993118353596618),(1387,8966198612941531087050),(1388,96218677207186),(1389,8966090515553142882451),(1390,710654962694531072836135034905),(1391,1153027620029702304),(1392,9187564043226314358984),(1393,999917878961684563),(1394,1153054011530477741),(1395,999917328870326343),(1396,999917328870269063),(1397,11806492703664571342873),(1398,614090803558139192280023195848),(1399,73148203422957272563351750),(1400,1085494518957662409),(1401,224851335962634),(1402,136901614207129),(1403,1121523315976626377),(1404,8966203116541158547657),(1405,132505379938504),(1406,140753663525065),(1407,132506722107585),(1408,936840542452547719),(1409,9150679564477508780242),(1410,1094504467595583690),(1411,8191327264457341984921),(1412,1044962121573015718),(1413,183624683593798),(1414,15090940898555117887506),(1415,1085496717980950733),(1416,106115557032093),(1417,9150666008041980919840),(1418,132504104665245),(1419,6937411063155642406598053234081868),(1420,7674768884197953224840),(1421,999917324843294791),(1422,1630361895557636173),(1423,1094475326778589318),(1424,8966104026352293486731),(1425,127008761258150),(1426,8966180598543021744346),(1427,8523395679932774531207),(1428,1089975025887764626),(1429,8929066404872709161106),(1430,846779546028187787),(1431,1058449279075721355),(1432,1540287703315832914),(1433,1540347076943732806),(1434,9150404801458388541468),(1435,1058452027854921882),(1436,1153054011261919433),(1437,999917878961135639),(1438,999920078253408331),(1439,70730351792736861997449354),(1440,599233709365916789913845137612),(1441,1094477526137757862),(1442,121510733349021),(1443,32038452888361113923944458),(1444,826975986097646090927729082438),(1445,70374918848544),(1446,136902151209143),(1447,8560329705972183711912),(1448,8929061901822569136274),(1449,1153058410180575321),(1450,77380440028388890766655667),(1451,8966090515553142907027),(1452,1540294300318351379),(1453,1153058409979478189),(1454,136903762043084),(1455,1044962122311344342),(1456,136903761952921),(1457,136902150979737),(1458,9187568552323835470040),(1459,1121529364297220297),(1460,1121523865061171353),(1461,8966117539901095518355),(1462,8929070911221921120426),(1463,17531343052985563827470346),(1464,576524531696156754),(1465,13577844094016550699079),(1466,842273746773524627),(1467,299606879753503327853232922671),(1468,9445854495651665469621),(1469,1058466322579603590),(1470,70374583246880),(1471,614090803558139169737283010694),(1472,85220741349398),(1473,9445854489604351516841),(1474,9445854489054595702953),(1475,1153054011463368893),(1476,75264192600716641060970665),(1477,10589548074588344909856),(1478,316940156218830872584342618127),(1479,1094498968963268755),(1480,1288059731944095769),(1481,1067475172176052429),(1482,8191340771957957787802),(1483,1094478076094898330),(1484,1121529911972421813),(1485,779210707002572936),(1486,73450729886136926427529384),(1487,12765561280206009982991),(1488,9445854494553227591852),(1489,9445854480808057176245),(1490,4132304886632685076520),(1491,4462605538907061055616509398958228),(1492,1103484725191131290),(1493,6862972516324592582792),(1494,8191340768109532520602),(1495,1842034374364004401),(1496,13208413748962376736809),(1497,1288077325875019790),(1498,1612398074985767010),(1499,1121502422705299616),(1500,121510599155912),(1501,576511335945814075),(1502,1950108670390173718),(1503,8966176086144348250251),(1504,8966117537701804040339),(1505,1121529913046376658),(1506,1121529913046393045),(1507,636374631107183155799016226963),(1508,136354006221005),(1509,1117020815256895700),(1510,851282596369686674),(1511,1094477525197996179),(1512,1099011913835520147),(1513,8965959893569615552647),(1514,16107184193),(1515,1089990971155439762),(1516,9445854489604351402137),(1517,9445854489054595588249),(1518,38690090848689112069111840),(1519,8707921672960839467182),(1520,12618090910408166268950),(1521,12618090910408166268998),(1522,8965964399367460831366),(1523,11437373169657520111641),(1524,9003105606937009922230),(1525,2066283061724913541134),(1526,576493741612023834),(1527,819746951604134034),(1528,9445854489604351598761),(1529,134706416558269),(1530,67405547493827958780666004),(1531,77380440023883642274513076),(1532,74962367014719950362837190),(1533,116009685147786),(1534,8375664078813198925959),(1535,846779546028163211),(1536,3431499767311273361436),(1537,1058448728716075162),(1538,1094503917571096746),(1539,1116992769119141913),(1540,576510782230208526),(1541,224854087524358),(1542,1747432393037717551),(1543,222657211752454),(1544,1639371844329545772),(1545,96718788228419618550841369),(1546,1819489987075645487),(1547,102816485294234),(1548,133605831155925),(1549,11745411207),(1550,1058449279075868826),(1551,1094503917571219669),(1552,1049465722005479566),(1553,124807925784691),(1554,1085494518957334697),(1555,1094478076094881962),(1556,8670987648019666911370),(1557,1058470171877130378),(1558,508955141370806286),(1559,1153027618821636249),(1560,1094478076094660755),(1561,9445602261634590703773),(1562,3506241),(1563,8117414157133615882380),(1564,1049453073125277836),(1565,1049465169229701263),(1566,1121529913046163637),(1567,127005338452137),(1568,106115557187752),(1569,465519862336850895076083253388),(1570,8043627195683594010770),(1571,1288079523354746894),(1572,11585037196439035723823),(1573,1896072624640639014),(1574,6899906536868456636566),(1575,8191327264457341853834),(1576,9445849990953869033645),(1577,9003105606937009897652),(1578,8523382168583801094294),(1579,864795044317855900),(1580,599230082440861471039386992786),(1581,8966135548799832473746),(1582,8486502191235264069766),(1583,69521425968616430548181126),(1584,1094498968963571890),(1585,1094498968963571893),(1586,18438037404183536125165574),(1587,73450582456316567458594962),(1588,8929066404873044705419),(1589,1040432681274695830),(1590,1153054011328667819),(1591,8523413684433464967302),(1592,73147133372170714242826386),(1593,1040449725651321031),(1594,599232499111764944048062873734),(1595,1878064824006098994),(1596,11437499272096421175334),(1597,1049460773398061206),(1598,13060772240176380764199),(1599,8855495625550381531290),(1600,127008760782983),(1601,8523395679932774949014),(1602,1040455769877831815),(1603,4908892835657731691631724427624587),(1604,1089992620221554834),(1605,9003105565702706249862),(1606,132504104018001),(1607,8929264565456276480169),(1608,9187577549626411516057),(1609,114358605643791),(1610,129207784546474),(1611,1080966175620202523),(1612,70371898556438),(1613,1504258906229702670),(1614,1058470169930997930),(1615,183626025746446),(1616,936861433173614728),(1617,1540279456911474743),(1618,164378196393990),(1619,17531121683048928624328710),(1620,12886147105),(1621,1153027620029800601),(1622,103366643802282),(1623,103366643802285),(1624,842272098110234792),(1625,1117026313418776754),(1626,102816283992218),(1627,1116998273120755879),(1628,8191340768108727459987),(1629,1040455773099180166),(1630,1094503917571063974),(1631,1035945574924869696),(1632,1094503917638443174),(1633,102816753819818),(1634,101716571013289),(1635,995415378779332754),(1636,842269349196808334),(1637,140750441783453),(1638,86447346525261848728248342),(1639,1117012564556595289),(1640,74961998034795331998515350),(1641,981886983817895994),(1642,1504261105521393734),(1643,100953939833753197487767566),(1644,73450730043779953600913542),(1645,8634076146023963771018),(1646,968374537145409671),(1647,14631010397),(1648,69517699266891400625094700),(1649,8486321992267675230262),(1650,8966104026349072146571),(1651,9445602263284059644064),(1652,3357699280217485934598),(1653,6789163015433339715732),(1654,11745443979),(1655,12550791307),(1656,101716571005070),(1657,8670987648018593210506),(1658,842274846889312426),(1659,7121294495598213718186),(1660,136902151053472),(1661,1099011912359174291),(1662,67103352950441142543122578),(1663,127008761045127),(1664,11745435783),(1665,96217066496134),(1666,96218677297287),(1667,96218677321863),(1668,11745288327),(1669,127005942538415),(1670,101167352111270),(1671,1085496717980590253),(1672,77380440032895240448180391),(1673,633900564675690833456655663271),(1674,8670969634721742692491),(1676,9187564038825448931497),(1677,130303873360038),(1678,70730683680983610035609766),(1679,1053944579802652841),(1680,134705611301043),(1681,7969898751338826875028),(1682,7969898769480768733332),(1683,136905372827879),(1684,122608500048029),(1685,8228225256203448934566),(1686,1558304301117038618),(1687,936843840987570318),(1688,4908912643605202259445476209877192),(1689,1117024664621359272),(1690,13355929156955920621615),(1691,1094503917571219657),(1692,1121523315976298665),(1693,9150679559526484951190),(1694,1049453073729175692),(1695,9482747978299311702166),(1696,936841642433953932),(1697,8892398125847945208020),(1698,2031745),(1699,1117024664621293736),(1700,1121523865061171383),(1701,136349643120727),(1702,15704219723),(1703,1153027619761234080),(1704,1089987120784113843),(1705,134704335896755),(1706,1103483076057931942),(1707,9187451419145870164116),(1708,11745411211),(1709,8929061902373466046630),(1710,65289927187896921448718471),(1711,128104850071694),(1712,136905372811433),(1713,8634098642579275219111),(1714,6936818041062713122950),(1715,999914576467411037),(1716,1121502422637977753),(1717,918845935957803149),(1718,166029410254886),(1719,4722884446857726263325),(1720,9150562451642387767445),(1721,1585337445162614816),(1722,121510666338513),(1723,1085473625619144864),(1724,16175055041),(1725,132504104698040),(1726,129204361732238),(1727,193521630543904),(1728,1441218405574606873),(1729,1277985),(1730,1117026313418735794),(1731,73146875099735434166681735),(1732,999919524135018579),(1733,13208386729564038815782),(1734,128106460790951),(1735,1067481767030939814),(1736,1153027620096893109),(1737,106115288719532),(1738,93698687838172068329078806),(1739,11745214503),(1740,11744370703),(1741,119860794843274),(1742,9445602261634725093526),(1743,599232499111751435999570624679),(1744,15435751495),(1745,1153054011597004943),(1746,69521425955105635021537414),(1747,77380403125894091969519783),(1748,101167351849095),(1749,96217670500491),(1750,9150666051479267508390),(1751,96217066496138),(1752,8965941876972686794890),(1753,136354877808745),(1754,9482684926257677164683),(1755,8707921672960638042284),(1756,824254950284607626),(1757,77380439978821255440015510),(1758,1080993118353195178),(1759,1558304301049856026),(1760,1630361895557619754),(1761,1153054011328569487),(1762,981870491076845706),(1763,129204361732262),(1764,96218408697990),(1765,1049431082355728518),(1766,9187577545228230860983),(1767,190222692999197),(1768,9187568552321285021865),(1769,846779546229465235),(1770,8633945524040772264110),(1771,968375087236792473),(1772,869296445190471852),(1773,9150679559526753444023),(1774,720661161926811784),(1775,17181663447),(1776,986391133134405766),(1777,842273747646120104),(1778,134706416476340),(1779,18438258805648117498970122),(1780,136902151209129),(1781,8043694750228364476572),(1782,129205234262191),(1783,1099011914909573335),(1784,8966117539351138852999),(1785,224852074258438),(1786,1841985993033531402),(1787,8191345281055143190685),(1788,1966209),(1789,8670969634171383144587),(1790,6899906535768945041562),(1791,140750441906333),(1792,1094478076094898346),(1793,1094477526137757831),(1794,6899911046515666509959),(1795,74961592138866218084008086),(1796,74961592165889465115672726),(1797,1044962121572728967),(1798,8634121186418619629703),(1799,1121523314097201318),(1800,1153058407831904440),(1801,96218677297291),(1802,842270998598623371),(1803,824254950485901447),(1804,6899911046516069187731),(1805,999919527893614667),(1806,968375087236792467),(1807,1040432681274720431),(1808,8523238036351483216022),(1809,10470228001),(1810,986391134476779675),(1811,77380440037399939721396404),(1812,9445854495102983405748),(1813,77380440023883090908053673),(1814,11437499272096421175318),(1815,1121498024323219628),(1816,136901614297260),(1817,73450582312183786861117594),(1818,70373710807054),(1819,1094495120404078731),(1820,5192913426426836602630814370693272),(1821,73753441168057331587858579),(1822,824254950418882710),(1823,828762948898177171),(1824,119857236893723),(1825,10552519480646496944142),(1826,75264524642109965081100456),(1827,8486484121854260568154),(1828,8486322025257118032006),(1829,8486322025257118089350),(1830,66526628151328),(1831,66526359715872),(1832,837755298705260571),(1833,117659959230487),(1834,8486186851289478258711),(1835,132504104698016),(1836,1094495120403939478),(1837,4722780862417029300246),(1838,508957338582122518),(1839,183623408468015),(1840,950329897300754523),(1841,1396163716999208998),(1842,106115489857593),(1843,1288061932712206361),(1844,9482720952853525373111),(1845,8966176069101918019757),(1846,136355885293753),(1847,96718788444595699669393440),(1848,1099011912090706067),(1849,131957301543053),(1850,1819518574713471015),(1851,1121502422369714342),(1852,968358042658816138),(1853,118207768879242),(1854,1121523315305357481),(1855,65894279435249244284600468),(1856,837769598330101899),(1857,4722911454162376327200),(1858,6936818046562217615530),(1859,1099011913835569335),(1860,8191327264458147258515),(1861,1067480117562171565),(1862,1067455927769473194),(1863,1094477525802148006),(1864,1630397080600928330),(1865,1094498968963342483),(1866,1058470171944239243),(1867,1040432681274515591),(1868,6863017558368784269427),(1869,846779546430816403),(1870,846779546430840979),(1871,10847144907794660253719),(1872,74962256293718159898493070),(1873,1842038771873669164),(1874,122608500048056),(1875,842259452384067718),(1876,6936696433977169445003),(1877,846779546229514387),(1878,74962440815202093327859882),(1879,8966117539901095764115),(1880,129204361478283),(1881,129207784300683),(1882,1080990361923018823),(1883,11745468555),(1884,106115221422141),(1885,1914089222441812010),(1886,157233317150746),(1887,100617059156103),(1888,101167352111239),(1889,9482495751430874677409),(1890,213858971246598),(1891,9445854496203099398328),(1892,1117012566838542363),(1893,1116994972370542650),(1894,1085496717511073962),(1895,9187573055923462774873),(1896,116561924006025),(1897,1094503917571096749),(1898,11744403471),(1899,869298644012302493),(1900,16644243545),(1901,11745411087),(1902,157787502641184),(1903,96218677100583),(1904,9445854495651665551541),(1905,213858702778378),(1906,132504104640691),(1907,981870489264390176),(1908,227051298832398),(1909,96218407854095),(1910,19647221518752543628550150),(1911,1288059732145324039),(1912,891425031574052344718489354278),(1913,1153054010590830800),(1914,132504104698013),(1915,767614100285683728870908674075),(1916,106115422945437),(1917,2176950012070290743302),(1918,9445854468161995710624),(1919,7504788693721075031186426613301288),(1920,8195009592078595304595239553302568),(1921,601711403312841325522302951578),(1922,222654258888719),(1923,69521425950599285541626006),(1925,1292559484488859662),(1926,4362567736),(1927,8966176092743229816966),(1928,1558304301117038651),(1929,633900564675690833456655655079),(1930,13651108587333000773682),(1931,1053944579131539622),(1932,1117015313335664729),(1933,1612380482799722566),(1934,1639371844329496620),(1935,576519582752784426),(1936,4722884455657577725994),(1937,1010267275345448851108805279782),(1938,1117026313419038930),(1939,1288079525166833696),(1940,73146875104243433854066857),(1941,1153027619760898095),(1943,140750441906209),(1944,103916399558813),(1945,77380144839949663889383595),(1946,4722875438009204080662),(1947,3288653839),(1948,7084391996402779259034),(1949,140753059315824),(1950,1103503417291497651),(1951,616567590478459443214514765992),(1952,70376328200224),(1953,130304678666394),(1954,105559291002912),(1955,14362542169),(1956,995398333932773533),(1957,9445854496201421258924),(1958,1153027619828375709),(1959,1153058409979445417),(1960,102815948193838),(1961,9187564019033635643561),(1962,4722884447410435317786),(1963,1288149352677900302),(1964,1094503917571121322),(1965,83021718093850),(1966,58035413053035810242527388),(1967,869295894427861149),(1968,14314966166514163875880),(1969,106115221528733),(1970,3320675157441081655311),(1971,9445854494553160745144),(1972,1121528813870096557),(1973,69823841904471627846181014),(1974,1121528814205919401),(1975,1153054009718284457),(1976,183623811121199),(1977,194069171585071),(1978,134702188167317),(1979,981902378725490711),(1980,1966161),(1981,1080983767806246939),(1982,14631256091),(1983,576510785250131994),(1984,11585609222861011435567),(1985,842268248611438731),(1986,7121294487350735470625),(1987,8117414164280642871450),(1988,119857237680263),(1989,761196308224655500),(1990,96722920582822204751077408),(1991,1058470170803527819),(1992,5903588682310269730848),(1993,74961886894908195566452792),(1994,6899861494274374975636),(1995,128655343083563),(1996,74962256289160680576843832),(1997,616549756387433697881293709351),(1998,83021718216736),(1999,1085473625619234989),(2000,1121502422369304623),(2001,4722911480553876947000),(2002,8117436690524915581076),(2003,1153054011463360681),(2004,1085496168560468137),(2005,140750441873441),(2006,869295894427836569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570397,get4 s2570397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc53c8fad1b05 0x69c0308f9094f3 0x3c261c483a09a2f 0x6d401b8d170356) (w 0x1a5c7c04d178366 0xe841b282810cc6 0x1f9c68b81931e5b 0x75417b82f101da)) (q (w 0x222c74b800b14f2 0x4b43fd47e790fe 0x293c3e24a798f92 0x27fc0dc4d1781f2) (w 0x3e0633c88489d2f 0x1f124f1c0e513c5 0x1f9c64780f91f5a 0x3e4633d88788fcf))) (q (q (w 0x1f9e3f38d831a2e 0x250268bc59f1a91 0x375c26b811d0946 0x139c4244d4981da) (w 0x3ec66a48faf904a 0x6e27d9cabf0f89 0x139c4128fb58dc2 0x3eba7dbcf631092)) (q (w 0x137c7db894d01da 0x139c4124fb78356 0x6ac7db8fb09f73 0x137c1c680af10fe) (w 0xe827dbcfa10fce 0x323c7af4fbb86fe 0x1f140d58fb10356 0x1f9c26f8fa11f6e)))) (q (q (q (w 0x1f9e07c838d015e 0x31d27afc1a716c5 0x135c17b802d017e 0x31d60768dd709b6) (w 0x7927d8c0ed1e0d 0x136c17b8fb7805a 0x2124273882501da 0xa640dc4fbd89be)) (q (w 0x1e8c45d4fbf94c2 0x3efc51d80370016 0x35e47b181ab1116 0x22ee129838d015e) (w 0x22ec6bc8d8310f1 0x21fc1c680af0fce 0x6d40d98f089f83 0x20942738fc09e13))) (q (q (w 0x9342e586191f62 0x3efc42483a1048a 0x94c45d8f0914c2 0x3e843f3838d015e) (w 0x356a45dc87f0356 0x5da6cfca611b3e 0x36f4117804f00b2 0x36f27d0c37f018a)) (q (w 0x3e846cf80371756 0x15b40d58b151ec6 0x2eae03f825c962b 0x29846cf82c10741) (w 0x6ac45d8b151e12 0x22ee3f3825310fe 0x29a258ac2531f7d 0x293c33c8b151e5a))))) (q (q (q (q (w 0x22ec3f381a71ec6 0x3ef422a4a6990fe 0x181c1c680af108a 0x19e4424883904a6) (w 0x6ac7848a4f0cf6 0x2c563f38a6910fe 0x6643e989990f91 0xa041d08365162a)) (q (w 0x29a40d58f0914c2 0x21fc45d87e704a6 0x139c63a88249177 0x3eec6cf4a6989be) (w 0x211a58ac1a704a6 0x164443485770c12 0x21c43c887a70eae 0x33441284bb108a))) (q (q (w 0x228439682f31bae 0x30c08c46098cf6 0x20e430482ad05da 0x7e41d4884914d2) (w 0x2c540da8d5b0376 0x2bc12981a71ebe 0x22ec43f87e7071a 0x1d047de8d728c13)) (q (w 0x395c4228d8310e2 0x29846cf82c1176e 0x22ec30481ab1e12 0xe34057825310fe) (w 0x19ec52746098fce 0x182418d87c48fcf 0x27f43e740f981f2 0x3e047954609941e)))) (q (q (q (w 0x8840a089c48f9f 0x22ee0d383a090d3 0x2c5618d8a6986f2 0xe825dbc22d0015) (w 0x35244124c7586ee 0x29a443c84df09ce 0x3cac33d831b0356 0xe3405780f910fe)) (q (w 0x2c543ed47cf8f9e 0x3e443f87cf0332 0x1ebc27487cc81f3 0x2641f6803c8f9b) (w 0x19ec55d43ed8126 0x21fe1008dca8f9f 0x37c258ac24f1ce5 0xdec74e4d498a9a))) (q (q (w 0x37c633b8ec69b97 0x34a2739c1411f05 0x169c5c44d298702 0x36ee18b8dba9713) (w 0x38aa6e9c0b71ba5 0xa547194e2b836a 0x2276339889c9c67 0x322a5e3c2a7178d)) (q (w 0xa9c71d4c8b800e 0x3a760d98d189c77 0x392a467c675119d 0x15a430d4e4b8366) (w 0x38ae33c8e2a9d8f 0x26ba516c66d1459 0x19c455949af87d2 0x19be3378e829567)))))) (q (q (q (q (q (w 0x2762359c6770d65 0x19dc5d049d98332 0x35be0cc8d6e9743 0x2cfa741c057190d) (w 0x336c244849f0762 0x2ba40138c58967f 0x3c2612481b898b3 0x35461798d511e0d)) (q (w 0xd7a783c0d5141d 0x36f2795c379028a 0xa840054f2d849a 0x3e0e65781b89f03) (w 0x1fe27d0c1db1b59 0x3c1c40347f989ce 0x241441287db0f8a 0x368443e4f079142))) (q (q (w 0x253a7d8c8411072 0x368438945e78bce 0x1f6c3e288070256 0x3ec44124713904a) (w 0xe046ec4fb1908e 0x3eee4df83a70752 0x3ef66a789bf0371 0x3d5a7dfc31b0751)) (q (w 0x342c3f04fc1920a 0x2a7654e82f09f87 0x6e27e2c0f90fc1 0x15844204fc7839a) (w 0x2fc57385789f93 0x356c15681bb05da 0x1e9c3ab8a9d0582 0x210441c8db30ac2)))) (q (q (q (w 0x3e4a54ec847108a 0x3ca2573c8451db2 0x2aec0dc4d5b836a 0x3e4e23f85289e53) (w 0x2b8a7e5c12b0695 0xc4c6194ae389be 0x2ad655a88069867 0x72a4b8c24d12e1)) (q (w 0x1ab414886bb0002 0x98411f82b303da 0x83c4568641069a 0x1a8c35386eb11ce) (w 0xc646ad40018272 0xd9410283488523 0x210c273881e9ab7 0x1fe63fc8804903f))) (q (q (w 0xed430889a90af5 0x26a626b84db08be 0x603f80011e4d 0x2a7e6c2a11c39) (w 0x89c0054fcf816a 0xe7c7608ec31fa3 0x3d405a8d649d87 0x3b0c150895d05e6)) (q (w 0x35961ce839f1d82 0xe8468681cd1881 0x35963338fc51aca 0xc641cd8cb11d09) (w 0x199c6b28ec38626 0x3b0434e4d659f8a 0x3b0c7e28d651f9a 0x26a26b2cfc50cce))))) (q (q (q (q (w 0x137c43c4ec38ac2 0x1d5c2bc83b509b6 0x34340dd82ed0f4e 0x20e442285911e0e) (w 0x19ec0d481ab1092 0x199c1d081931f8a 0x33346b948799aca 0x228464b8905119a)) (q (w 0x3340d481ab143e 0x359433d887905e6 0x21e61d081930cce 0x3872783c1cd1ab1) (w 0x2b646724fd3854a 0x3e42672ce3704d2 0x3ac27c8c82509ce 0x3e443334eb18102))) (q (q (w 0xb046a84f919092 0x3ac400580ef1c3a 0x199c33d8a9c9fab 0x3e447608fd51aca) (w 0x2a766b28fc510f2 0x9a40278fb507d9 0x3f4c0058eb70102 0x3e4468681cd153a)) (q (w 0x199c43c8ec1073a 0x39045f64a9d9f8a 0x2647d68b950f92 0x16402e804f0072) (w 0x3e1413482050f46 0xe741b28eb70102 0x278c0dc439d8332 0xe043ed4eb79f0a)))) (q (q (q (w 0x6641ce800b1d6e 0xa4454e88791d82 0xa463338fc51aca 0x222c1678ed71c45) (w 0xe74005488b9ce2 0xa4468681cd1116 0x199c43c8ec11aca 0x3f12148ca9d1f8a)) (q (w 0x2b9a148c2911a16 0xa4418d82fb0cf6 0x114c432439d8cce 0x187c2538e0690cb) (w 0x120c5e082a501de 0x222e077891490f3 0x326a1cec39d1091 0x359c3c9491588a6))) (q (q (w 0x322c0bb86251c46 0x208c05c80b5015a 0xbec152887905f2 0x35641cd831b073e) (w 0x364c10f856f048e 0xe747d081db04ce 0x19ec14883191f8a 0x9ac6ac8daf0cce)) (q (w 0x21247e2839d03b6 0x25c03081ac8523 0x7e40f2439b8136 0x26c0b58096873b) (w 0x15ac7198d8482d7 0x21e61518a29073f 0x26ee15189bb1381 0x28a615080ef1379))))))) (q (q (q (q (q (q (w 0x3944ae88f316e9 0x2a760768ec291e7 0xa446b2c67d0ccd 0x39c60cf88169c0f) (w 0x3ade17c80bf16a1 0x228438d845319a9 0x66446c87ca9d87 0x1ee46b787c09daf)) (q (w 0x35bc41a4f858f5e 0xd726b7c7d1104e 0x69408c4f919f02 0xe7404b4fd58186) (w 0x139c26b8824873b 0x3b46664fd789be 0x27f46674ccd819a 0x333e06680ed1d96))) (q (q (w 0x5da7ecc22b1d29 0xa841b14fdb834a 0x67c2ca4fdd8452 0x3f7e0cf880c8b2b) (w 0x3f864078dbf1015 0x1c3276bc19f1dad 0x3c06d868d16fa 0x25cc1b4879c96fb)) (q (w 0x1bdc1888d811826 0xe404a4fe390e2 0x3c5674fe5834a 0xb0c0bf4acf8362) (w 0x2e3e1528b8e9fcf 0x1ce44f38ae30a31 0x44419e4ae39142 0xbe406081cd0592)))) (q (q (q (w 0xa942418fd31782 0x3345714fe981de 0x3345634ae3943e 0x2b1e50f8f0d1492) (w 0x3692310ce6d0c41 0x369624583af093a 0xd8c1af85cf1eb9 0x3ee44f34e6d845a)) (q (w 0xeec3814f5d99be 0x2f845f180df01b6 0x211c41c88250777 0xfc4f385350a6e) (w 0x21e47dc88a10e5a 0x2a743eb4feb905e 0x137c27a812d1f0a 0x1e1466f89e715c6))) (q (q (w 0x1e9c6b7869b0eae 0x2a743e9469b8fc2 0x4b43d787d10fae 0x279c57184df09ea) (w 0x1e9c3ab878519be 0x381c148856d1cda 0x8243b847d79fd6 0x28b42de85c30e0a)) (q (w 0x23342f5856107f6 0x20e43d287671142 0x14d429b8841108e 0x26a23b8c7e113ce) (w 0x1e143ab85611f3a 0x26a642084df0f4e 0x128c1be849f02fd 0x135c4a68de30916))))) (q (q (q (q (w 0x18407681a5137a 0x1f0600487c115c7 0x1f044d48ae310a5 0x1f843b884df09ea) (w 0x1f5c7f580091c0e 0xdc3e2477199de 0x1bdc40b8d81012e 0x144597836510e2)) (q (w 0x173c0dc85f90ba2 0x199c3eb83590b96 0x1dc42b6898d045a 0x20bc43c82911c0e) (w 0x17e6514800a86b3 0x18441ea86290db5 0x119c25c809f16e2 0x211c41c800b0ac2))) (q (q (w 0x14d429b8841104a 0x228439689e71c9e 0xb547dc87a70f0a 0x2ddc1c946db867e) (w 0x12e41b283d510aa 0x20944238f9108ce 0x279c72785350a6e 0x21c437b88a10e5a)) (q (w 0x17e43f088171f72 0x2a3b8c29106b2 0x1dc436d87c19fba 0x8fc1c946db86b2) (w 0x14dc4238ce1072e 0x279c4b988770dee 0x214e40b87d790e2 0x2034409887d101d)))) (q (q (q (w 0xe4c1b28f909027 0x136c1da88131556 0x2dd40dd885309be 0x2c7e682fb01de) (w 0xa443b887c10db6 0x8a41cf46db86b2 0x1f121cfc2a306c6 0x2c41288f30a22)) (q (w 0xd6436d839f0bf2 0x36845f14359905e 0x144c5f6439f908e 0x34d42e189eb0486) (w 0x20e4186830f0ac2 0x211c4298841102e 0x1e943b388071f2e 0xae2121c9e70a6e))) (q (q (w 0xf5423042b9819a 0x20d425e84bb0786 0x139c1cf43c397c2 0x31721cfc8a10e5a) (w 0x2415c84619b4a 0x144666784608573 0x200c36dcb7d1155 0x228439689050776)) (q (w 0xfc4f385370a6a 0xeec36d87fc8777 0x1cb429a85370786 0x22844f38e4f120a) (w 0xeee41284e7007e 0x118406684b5100d 0xeee1ac83bb0012 0x181c048c0911ead)))))) (q (q (q (q (q (w 0x1f8441288a1120a 0x190442043c39072 0x3b44de828108c3 0x14d440b8fe30f8a) (w 0x1a5c4f388070a6e 0xa441ac87e10cc6 0x198c34b84608db7 0x333c4de8281100e)) (q (w 0x228448283bb0786 0x20e23b8c3590fc2 0xeec1e187710db6 0x28c5c643c386b2) (w 0x24142308f57096a 0x118633186971142 0x3f8c04c81a50f89 0x337c224808100c2))) (q (q (w 0x279c72785350a6e 0x18aa36dc839102e 0x1e243ce868f061e 0xeac386836906ce) (w 0x4e442e8f7f158e 0x13c441c88170f4e 0xa4440386db09da 0xeec1ac83c30c0e)) (q (w 0x22844828f268757 0xd6440387e10777 0xeae1d58eb10787 0x2f02048c0911071) (w 0x3f4c15287ad0c42 0xe7c412462b8016 0xbec4f18d508db7 0x205c7f187d70f8a)))) (q (q (q (w 0x279c29a85371072 0xd640778291100e 0x1dc636d83ab0016 0x1ffc0dc85df0bfd) (w 0x3b2c45c887d062a 0x1eb61da87fd1006 0x8fc1a18f7f0f39 0xa1c40b83970726)) (q (w 0x13b42bc863d0c1e 0x1e143ab88710dee 0xed414888390f4e 0xbec07784df09b6) (w 0x73437a87ad108e 0x2fc75b8e1d0376 0x137c7eb84db08be 0x1b6c00580ef0ee2))) (q (q (w 0x381c1e183ab06b2 0x1d469781b88db7 0x3d5c18a831f034a 0x3f8c3e280e505e6) (w 0x14d429b8cdf0892 0x21ec41c8817120a 0x2c15288a113ce 0xeac36d88070522)) (q (w 0x3fa4005435986b2 0x209427383588deb 0xeac1e186db0dea 0x73413343598522) (w 0xf0e2ef8c508757 0x321a1acc359105d 0x3e4236dc05d0012 0x1f042fc46f597fe))))) (q (q (q (q (w 0x368425c47719b6a 0x117c450872d104a 0x1e764f385330a56 0x1b6c1af47ad86b2) (w 0x3c5442046db9f22 0xd8c1408839108e 0x14ac296845f00ba 0x279c3d385330f0a)) (q (w 0x1f5e3d683590bf2 0x89c401c05704d1 0x14ac29684810016 0xd643eb89e70a66) (w 0x1dc433347d78f5a 0x1dc61ac87ad0fae 0x211c4208a9d1db1 0x1e147dc87ad9072))) (q (q (w 0x1dc426f87a70eae 0x17e46da8dde8faf 0xd643b887d71f72 0x1f041148e948ee3) (w 0xd642b687d70ee2 0x3e5c79088408ee3 0x14b41fa8839108e 0x1dc43f089e70a66)) (q (w 0x12045bd47d786b2 0x1e74519852b0a5a 0x1f5e1ac87d70f3b 0x2dc426d863d1769) (w 0x21043e2856101da 0x14c422f8839108e 0x18f63d3875709be 0x211c7cb89971081)))) (q (q (q (w 0x1d9c31e83f51072 0x139c41284f50f4a 0x222c5bd85308c7b 0x204e26f84e7104a) (w 0x2d2c2248fe50f89 0x13c299854b0766 0x28dc2e8852d131a 0x2c2058b0f09ea)) (q (w 0x222c31e881308ea 0x1f5c26f84e7104a 0xd643b887e10ada 0xc3c4f5463d9c0e) (w 0x18a41a0820b0726 0x2dc430885c30b7a 0x14ac296845f07ea 0x1e143b38533083a))) (q (q (w 0x279c43d85610dee 0x210443887a70f4a 0x17ac41c8847100e 0x20d60d2811c8faf) (w 0x1e7640b879d0fad 0x1e723ebc0bf14d5 0xa4470383590ee2 0x1d5c3c287ac8ee3)) (q (w 0x222c0058fd90f4e 0x1dc426f84e7104a 0x18f61ac856d0c7a 0xf8e1f183e7023d) (w 0x20923b8c8790015 0x1cb425c879d9b42 0x11fc41284e71142 0xd6431e852b08be)))))))) (q (q (q (q (q (q (q (w 0x12145548e868f5b 0x1dc6151877106ba 0x33342b585411435 0x209423f84d71026) (w 0x228426f84e7120a 0xd6431e877113ce 0xfca1acc7ad0a66 0x135a31ec5ad0076)) (q (w 0x137c27388211eb6 0x50466f87e113ce 0x4f47734771824a 0x23647ae47ad8016) (w 0x20ba409c3590bf2 0x5043b8848d0d36 0x12361ac88130012 0x139c7eb8ccf1049))) (q (q (w 0x90e121882e8d37 0x1a6c41280bd0a21 0x2284482824309ce 0x17ac148848d0fc2) (w 0x33b2121c3591c0e 0x90c1ac848d80b2 0x14466d5800a8487 0xbec17781bb1f61)) (q (w 0x2c05a80bb10a6 0x1a6e1ac82910486 0x214c34d82fb1c39 0xa4400580bb105e) (w 0x3f5a34dc24306b2 0x1a6c0058fcf017a 0x3782121c3590486 0x3e5c5f6469b828e)))) (q (q (q (w 0x1dc640388171276 0x1dc4409cced0fc1 0x208609280590286 0x9a4429c0751569) (w 0x205c49d8bed040a 0x1f844508807120a 0x2084005813f0ee2 0xa44121869b024a)) (q (w 0x33cc2fc424386b2 0x26043d6469b9302 0x90c34d8fb90ada 0x2a34dc3590ada) (w 0x260434d87ad828e 0x1a6e121856d06b2 0xe7e412839f105d 0xd6402c8ced0572))) (q (q (w 0x2d462e839e8573 0xd6415c800b017a 0x9f47828ab48573 0xc3c35681b10da2) (w 0x29241c982390562 0x205c49d8bed10aa 0x228440386f7120a 0x2c04f813f10e2)) (q (w 0xae42b68981024a 0x17ac14882430d36 0x3ab2121c3591c0e 0x1d2405e800b00b2) (w 0x90c1ac82a313be 0x181c04842b98ad6 0x1f844178663111e 0x2d469d430f904a))))) (q (q (q (q (w 0xd6418785110176 0xc3e15c856b0486 0x2540c0810d05e9 0xd9414081a5073a) (w 0xd3452587c51eb6 0x3e5c29985351fc6 0x13402988071072 0x1dc440b86970892)) (q (w 0x21ec7bf800b13ce 0xd643f081250cc6 0xbd615c882f0522 0x1f844178461100d) (w 0xbd427884ed0572 0xae4004862a8573 0xae6187856b0486 0xae615c851106b1))) (q (q (w 0x2f45e086211c39 0xd6418782b90176 0xd6215cc56b0486 0x2a17ac2b91bc2) (w 0xd6415c82f51042 0x2f431142b98522 0x15ac15c82f58176 0x2e7215cc3590486)) (q (w 0x25941c581b51986 0x16c02c8141121e 0x242187c2a30016 0x20944178663111e) (w 0xd64148830f0fc2 0x24612182b90c0e 0x2d47eb888310ed 0x2ec05e861f0c4a)))) (q (q (q (w 0x90c1ac8091073b 0xc3e514830e8123 0x1f8441783bb100d 0x90c15c8091061e) (w 0x1732048c29106b2 0x6e42ef821f081e 0xb2c45a81cd0762 0x2f417982f90c3e)) (q (w 0x123400580bb016a 0xae470383590122 0x1e7459940918486 0x279c39485330a52) (w 0xc3e41284e70f4e 0xebc1cfc4a51499 0xc3c23f85290a96 0x1640a185cd0bba))) (q (q (w 0x381c1ac800b00b6 0xe7404882430572 0x39c2048c24306b2 0x2eb2048c0910522) (w 0x15846e04243880e 0xc3e4e685448573 0x1bec04c803915f5 0x33b403080810f46)) (q (w 0xe76235846286b3 0x31621ddc02d09b5 0x89c1b14461800e 0x11ae47d81b888c7) (w 0xa94246c4830c45 0x240a48c868c43 0x1a6e20385288c57 0x14b2356c0ef18bd)))))) (q (q (q (q (q (w 0xf42368c4070292 0x1a6c4f846fb87ca 0x1dc65378c8e8d37 0x1d523cec1251329) (w 0x26b456a47558ac2 0x2392410c9cd1436 0x26d430e487998e6 0x2d7a441c65d13a2)) (q (w 0x3584722488b8b3e 0x83410382829173 0x1a1634287e491e7 0x265e4208d2d105d) (w 0x265a206c4270819 0x8c26d49a9924e 0x4e428c49ad804e 0x26f60cf880e936b))) (q (q (w 0x6e24f5c19f1015 0xdfc77e4a2983fe 0x29ae1fd8bba9467 0x1ed2537c13308e1) (w 0x1eba0cac7cb032a 0x68c3de4a9d8336 0x14043e241a3901e 0x2b1e788882a9557)) (q (w 0x1512571c19f13cd 0x23d257dc3ad075e 0x10cc18748f58386 0x2a1a187cb250ad2) (w 0x10b43cd4b258876 0x2cce03f87e08f37 0x35d24dacabd1369 0x17f25b8c9fb156e)))) (q (q (q (w 0x364c6bd4a5594aa 0x151c1e18fbd02da 0x2dc51c4b758cf6 0x2d8c61c4b77800e) (w 0x10b433d81a90c0a 0x2dee2a284350866 0x2df65b8856b139a 0x3d5a5c6cabd132d)) (q (w 0x2d2c4478927164a 0x20bc19f86630f4a 0x2eee2d58b82976b 0x271c40b819f1769) (w 0x14cc5c64bc18a66 0x2ddc42d4b8d9a8a 0x187c3e2890b10b7 0x127c255819d149a))) (q (q (w 0x2dd43cd8545176a 0x14cc6a28b8d061e 0x19ec417813915f6 0x151a5bac33f1782) (w 0x216c32e4b7d96fa 0x127c255861f154e 0x2dd45be830f16f6 0x151c57d8bc10cf6)) (q (w 0x6fc172485b867e 0x113c2384307860e 0x1d3a5bac4910896 0xc8c6eb474f816e) (w 0x19642be861a96f7 0x6740698e5c96fb 0x67c5318a86971b 0x114c0cf8b4a94c7))))) (q (q (q (q (w 0x14cc40b8673176b 0x2ffe42d8bc1908a 0xc3c6fc8a6b1081 0x29ae42d882f0a66) (w 0x29346fc845f1369 0x20bc2998a6b15f6 0x148c74b49b590b6 0x6743e28a6b9a52)) (q (w 0x151c6fc84531696 0x21145ff89b50cca 0x2a7242dc53310b6 0x114c41549b5832e) (w 0x2ffe33d8600953b 0x279c38f819d0f7d 0x2b1e563883a98b3 0x21042b58e611435))) (q (q (w 0x137c2998ae298bf 0x321e4e3881710b6 0x14cc38f8bff1089 0x1514219884d09be) (w 0x216e643885b094a 0x1ef24e5c3c91395 0x1c3c466883f145e 0x39c08d4a2f9142)) (q (w 0xc343434c878186 0x33365be84d8991f 0x1f52667c0d30d91 0x1c7c40881a18342) (w 0x22944084ce193ce 0x6564da8194914b 0xeee4e083bb1375 0x21024dac5210725)))) (q (q (q (w 0x23d2500c7db1402 0x23d43f24d2f80fe 0x333a69dc07f101a 0x333e3df87ef1f36) (w 0x2bec25289fb0a15 0x35be14e8cb09aa3 0x57c0b68f4906be 0x36067448cfc9aeb)) (q (w 0x2f926c9cd09164d 0x34c64c4be5965a 0x36ae42d88069b4b 0x35be1af8d6f06b9) (w 0x29ba6f0c1dd1835 0x21244cb870f09da 0x112c22789271082 0x181c4f38b4b0f4a))) (q (q (w 0x187a537c533138e 0x35641a8800b0906 0x6e4722c1d1187e 0x2f941be837b1552) (w 0xdf44fa8d2711b2 0x36ac6f088d917ca 0x22c445949f58a8e 0x29fe22f8a7e9cc3)) (q (w 0x145c2218b750ab1 0x213c49388d10e82 0x11c228bc6a30d4e 0x124405284f10896) (w 0x1c3c4f38b4b1932 0x14cc25888411092 0x27d43f089c70c0e 0x77c07889c093eb))))))) (q (q (q (q (q (q (w 0x2e5c02c8ea696eb 0x7f40494e6d9c02 0x15142168d509d13 0x27d45b884a50a02) (w 0x29ba4face71105e 0x1c3c4de4a6f8962 0x117c498853314de 0x27d42b589cd1436)) (q (w 0x10b433b86008e1f 0x273438785450866 0x2eea387c9f50ad6 0x1c3c41749bd8cee) (w 0x3ea469481b88e1f 0x273430f856b1dca 0x1e6c2a2849f0956 0x15124fac67b0cce))) (q (q (w 0x27d43874a6f8f36 0x3a9c5f2470f8a8e 0x20c6af49f5965a 0x27d40ee8e0d0b6e) (w 0x6e46f08e44965b 0x2cb41bd837d1552 0x2bb450d4b2d900e 0x19f43338b2d139a)) (q (w 0x2cb63878d6495db 0x32a429088cf1089 0x233e3f0808b102e 0x7545b8c4cf1381) (w 0xdf455481b91d0e 0x233c5ba8e6d06f6 0x2bec5768533165a 0x216c2a3870f100e)))) (q (q (q (w 0x2bb6229883a919f 0x1d404f8517031d 0x12c4677826b0016 0x48a28bcd4d0c0e) (w 0x2eee1988b2d806e 0x5b40dc85171952 0x27d42c1817306fa 0x135c38084d5019a)) (q (w 0x145e4e385331732 0x19542d382d30371 0xf3445781650436 0x18644fa835d06b6) (w 0x38340054be58c26 0x6e41138a050b4e 0x5a41bd837d06c6 0x2f96241861917ca))) (q (q (w 0x145e40386670a2e 0x6e2457c3cd115d 0x27d41be8351187e 0x1924329861f115e) (w 0x199c5f28b990a2e 0x32c41364517900e 0x13642c580230b4e 0x2a5f2c3cd03ba)) (q (w 0x331426982270182 0x2744330858b0c2a 0xdf40dc81d10b4e 0x2f944fa816902e6) (w 0x35fa060c6651732 0x1d043b5883b0346 0x14640dc87330652 0xd6c09282050436))))) (q (q (q (q (w 0x1974798855f06ba 0x117c30c861313a2 0x30633285330182 0x169c0dc821b04a1) (w 0x68e4fa81dd1c1a 0x68a5f2c1d11c1d 0x2e645f281b906fa 0x13042638433086a)) (q (w 0x201c28b80c116ba 0xf340ee858c8183 0xdf469c81b88347 0x30461e81a313ea) (w 0x233c387885b100e 0x50445840c18a8e 0x33f228bc35b06be 0x243c30a865f0662))) (q (q (w 0x2e640dc8dd30466 0x3aac0054cb189ae 0x145c65882211162 0x13542be87011cda) (w 0x216c2a380c1100e 0x2a843de4517919e 0x370440787ed1076 0x1d0437f87651543)) (q (w 0x8140c985590e9a 0x2c0a0835f1886 0x32c626f855f138e 0x111c22283fb15d9) (w 0x1d0438b807f15db 0x13740c983b50ab2 0x271c26f80f31886 0x6cc01e89d49aa3)))) (q (q (q (w 0xa9c04283610466 0x1f8446c8d510012 0x14045cc85331cda 0x2526a8cb5d086a) (w 0x64c72d4e0f82be 0x743f08e0f1886 0xf3457484dd019a 0x213421a8d51000e)) (q (w 0x145c26f850116ba 0x201c4e38afb1732 0x1c3c2a388cf0182 0x1ef228bc53310b6) (w 0x35463f6883b171a 0x243c005476b8ed6 0x19740db83329c8b 0x383c1ae4e5b93a2))) (q (q (w 0x3a5659389ad003a 0x1ccc3a08ca90ab1 0x3a5e4e381250a32 0x3a5c1b082050ed5) (w 0x1f8474a84df0a02 0x10b421a8e4516ea 0x120c24f86190a8a 0x157c403851708be)) (q (w 0x1c3c2a388cf0182 0x333228bc53310b6 0x186430a804f1962 0xd7c00580f3053a) (w 0x39b446c8c3106ba 0x26c621689b08ed7 0x12ac30a85451e92 0x162c2d383330cba)))))) (q (q (q (q (q (w 0x136400e80230052 0x201c5ba83cd1732 0x76332808b10b6 0x18643098e5b0f3d) (w 0x2dd40458665003a 0x354200ec85b100e 0x8145504cb19a5a 0x1d94658812506be)) (q (w 0x1d343a086ff0e66 0x7426f8ca90ab2 0x22c3f0876b16ea 0x201c4e385170cca) (w 0x151c46780c10abe 0x76299885b0e1e 0x33f46c080091165 0x1dae02a80988a2f))) (q (q (w 0x2c2a28363085a 0x145c241849f0c32 0x2a865dd885b100e 0xa8c71881d505e1) (w 0x22cc3d183629963 0x2744330861503fa 0x32c42d38aa10cca 0x2102550c85b100e)) (q (w 0x1d941b182051b82 0x2bb23b2c5590e82 0x17c26e8075076a 0xa9c458835101e6) (w 0x15643a087170eca 0x203c737883a999b 0x333422f88db07f6 0x32a42ac874d0dfe)))) (q (q (q (w 0x196a46dc3650abe 0x1d942c5861503ee 0x236c33284c71952 0x103455084df0a02) (w 0x5cc0ba8169138e 0x32c43f085a702da 0x741be837b0372 0x1c3c2a3855f100e)) (q (w 0x304467853310b6 0xf340eb858a881b 0xdf40dc85a7081a 0x216c403801d06f6) (w 0x197a00ec547119e 0x169c67e861711fa 0x161c0fc89d4881b 0x15411081b90b4e))) (q (q (w 0x23641ae835f1162 0x16323b2c807187a 0x1d9400283cd189e 0xd8c5dd840c8ecb) (w 0x39840dc876b0012 0x6e2206c37d187a 0xdf461e840d14e2 0x313c2d38588881b)) (q (w 0x103400283cd0372 0x5a40b9837d02da 0x30f421a842d0eca 0x39cc0dc4169900e) (w 0x162646c8e60881b 0x136430b8e0f1165 0x16344418029003e 0x201c1e68b751902))))) (q (q (q (q (w 0x22c5c4840d0b12 0x10d421681690cca 0x1b720b4c807187a 0x1d963f787bf01a6) (w 0x271c28084df18b1 0x27342a281690a66 0x216c46780c1003a 0x76417870f0a8e)) (q (w 0x2ba2060c379074d 0x57c332835d0c32 0x357c0ff83a10746 0x7740d1858b0b6e) (w 0x201c1bc89f5079a 0x1dae1958a6882d3 0x1dac28545178a2e 0xd7430c8517094a))) (q (q (w 0x69c517451786f2 0x1dac62148838326 0x16241af804f1862 0xde446c835d053a) (w 0x273450d845f1106 0x23644ab85330a2e 0x8840dc83791cda 0xd7414e858906be)) (q (w 0x30228bc37911b2 0x220e33285898352 0x2bec0b488070a2e 0x151c00e885b0e1e) (w 0x1294075850a8a2f 0x27a2467c70109ba 0x117c2998957024a 0x236e57d83cd119e)))) (q (q (q (w 0x236c1ae86191109 0x233c42d880706f2 0x742a38afb079a 0x1d1246dc5170e1e) (w 0x57c1af82330676 0x2dd446d808b0a2a 0x201c1bc8517000a 0x151c42d8afb02d2)) (q (w 0x5a6417801d0e1e 0x201c28ac6790b11 0x151c42d801d02d2 0x255c2998c5e803b) (w 0x742b589cd0e1e 0x2f5440b401d905e 0x205c5da884482d3 0x5a6299870f02d2))) (q (q (w 0x270228bc16d0139 0x3d2426789bb1602 0x201c28a81688e1f 0x7600e854710b6) (w 0x32b20b4c6c50f65 0xc1446dc39306ca 0x10cc213891891fb 0x9a40e78d029233)) (q (w 0xf0e1e181b904ce 0x20443f7819f11f9 0x67c6bf48fd9086 0x24c445088cd102e) (w 0x24c443886f711fa 0x23f41bc8cac91fb 0xa7415386650786 0x1294743861f149a))))))))) (q (q (q (q (q (q (q (q (w 0x24642a2849f0956 0x14cc1148afb061e 0xf0e6d5801d0a8e 0x2621cfc49f073d) (w 0x4944d6835d02da 0x120c30c85190016 0x249c2998a4d08be 0x2b8c69d48fd8f4a)) (q (w 0x351429988fd09be 0x17342e48205045a 0x10b42198435084e 0x36ac2a3839f0a8a) (w 0xc3c1e187e115f6 0x395417048fd803a 0x24c63d386910f2a 0x24c43d88c0714a1))) (q (q (w 0x1a144cd49318a42 0x1a44498880d0fca 0x12ac30f82810f4e 0x22c3cd8545093e) (w 0x14cc3f088fd0cca 0x741878d450786 0x24c61bc8ef491fb 0x23f66d5854711fa)) (q (w 0x132c08c49d59782 0x233c28588b50042 0x146422f8a4d0c3e 0x4940af816511b2) (w 0xe7c1bc853306ba 0x840d3809482cb 0x293457488cf0a16 0x10b41cf88210c32)))) (q (q (q (w 0xde459788b1086a 0x35143d2892702ca 0x23f457d839f0a8a 0x36ac4ea801d061e) (w 0x151c4ea88830a8e 0x74c7da41659b56 0x275c1dd89c10a16 0x5642e6822d0bf2)) (q (w 0xe7c2a28433084e 0xeee00e830f15f6 0x132e24f84ab1d0d 0x10b42a3870f0775) (w 0x297c7438545086a 0xa8c00e830f0996 0x5966d583c302ca 0x2f021ddc07f1221))) (q (q (w 0x1fba1e1c1651486 0x35fa21ac8331a5e 0x34ec13b819f0776 0x29041e143bb886a) (w 0x2b647ca43c382ca 0x27441538d750372 0x12b42558b990c3e 0x24642a28b5d093e)) (q (w 0x38e2256c6650452 0x127c2558b9913a2 0x3db40dc450b94de 0x13040ac84331732) (w 0x22c2858bb916ba 0x201c57d8547095a 0x740b283c30cca 0x12ac4db44ad90b6))))) (q (q (q (q (w 0x142e57d854516ba 0x17343f082050775 0x142c21984271232 0x14cc4e38807095a) (w 0x74187816510b6 0x1f3a1ddc3c30cca 0x3d2a0afcb3702be 0x151424f84ab1732)) (q (w 0x213477944ad8f36 0x57e332815f095a 0x34840dc8f4919f1 0x316426f89b70c62) (w 0x10cc21385c902b2 0x35a40af8df90a16 0xf0c33283bb1b56 0x2bec0b285470a66))) (q (q (w 0x24920afc01d061e 0x1f8403f86010892 0xed41e8802704d6 0x187c17482eb09b2) (w 0x151424f84ab0cba 0x26f40dc85df0f36 0xeee57d853316f2 0x67c1dd879b16b9)) (q (w 0x57c00e830f02ca 0xf0e13b8baa8777 0x275c7e98db905ed 0x1f8410f822b1c62) (w 0x35fc3a688f90786 0x109c2e68205033e 0xeec400850b0866 0x59442d85330fee)))) (q (q (q (w 0x271c0af801d061e 0x380c7e68bb68777 0x17341e1c1591c62 0x132c2a28433084e) (w 0x57c00e81650776 0x17341e18daa8777 0xe7c2a28433084e 0x2bec0b283bb0cca)) (q (w 0x760af801d061e 0x201c15183790225 0x57c00e831d1fa6 0x20bc2a3885b02ca) (w 0x57e6ac88b0803b 0x5965cb80591c01 0x74526839f1a61 0x3374077800a861f))) (q (q (w 0x167c713439f85f2 0xbca1ddcdf10cee 0xf0e0dc8de31986 0xf0c0e68cc505ed) (w 0x132e0118e16895b 0x2fc2285c2690fc1 0xc9c5d145458b56 0xcb45fb85448a8f)) (q (w 0x24d22fcc1b50b56 0x1f4149470f80fe 0x208631789d08f9f 0x1f2242dc3bd097d) (w 0x1a863fd87ff0d42 0x367a441c02503cd 0x345c5538a61058a 0x30ec13448cf863a)))))) (q (q (q (q (q (w 0x27f472848fd84ce 0xdd46bd49118316 0xc741c38dd10372 0x118601184609233) (w 0x3792492c6771ecd 0x24d653d89250596 0x1c324dec06102f1 0xcca4eac4ef09e6)) (q (w 0xbec7e14a2f8596 0x1972526ce6f0726 0x15ba528c3171aaa 0x37841338cbb043e) (w 0xa5e14b8e1c94df 0x25a4a4c0ef1291 0x1ac0d64aa1848e 0x14dc2ad4ae3812e))) (q (q (w 0xb146f24afb8896 0x1172580c2f309ae 0x24bc64f4ba3884a 0x2eae067868c925f) (w 0x63a356c54d0d59 0x2407a4bb59e16 0x2a43814bb7800a 0x7bc6324bbb8926)) (q (w 0x9740508047002a 0x23e40c7818d04be 0x26a5e0c2b7111e 0x24842ad4ae395c6) (w 0x7d60fa859a97ab 0x1bfc1cb8bc10729 0x2c06580865e9783 0x2c041f28a8305ed)))) (q (q (q (w 0x22c280832309b6 0x2fde03f819097e3 0x301e0bc884d0245 0x27261dc6ab0321) (w 0x272621c11b109a 0x16da087c179021e 0x83c5254c59836a 0x114c491855c98bf)) (q (w 0x32c6040897698cb 0x333615080b506c5 0x386267eccb10015 0xba470a4d178542) (w 0xd5c59f4d219ab2 0x2e466d4d2d8542 0x256c0054d2f828e 0x24440a495b83b2))) (q (q (w 0x256e4ad82f69a63 0x192e30f864b0ccd 0x16326a8c32105e5 0xc541794d5583b6) (w 0x1d403f8aac9ad3 0x36063968be29aeb 0x20fa6d5c4670a39 0x23b44ee4dd18ac2)) (q (w 0x35f40dc48ed81aa 0x31b663682689c1f 0x200270bccc316d9 0x1dbc2ed4e198516) (w 0x8cc02e862a9c3b 0x148629086848c57 0x110a342c19b1239 0x18ac1184ab19562))))) (q (q (q (q (w 0x18ae092818c8463 0xd32713c4670a31 0x119c25f48dd91ba 0x182448887fa9c73) (w 0x17242128a8e8c13 0x3946299855a9c8b 0x1612349c2770d25 0x18fa72aca7707c2)) (q (w 0x18fe3d48ac312c2 0x1e9272dc72d097d 0xb0430f4c7798ee 0x87c64e4e61859e) (w 0x39be1ba8ea4993b 0x14740c8843f097d 0x32b467b83a89d0f 0x15fc1334cf78452))) (q (q (w 0x3a5e018809a9d2b 0x26e43d44ea78106 0xd407488ca9373 0x584011811a806b) (w 0x586018809d0136 0x21ea465cbc10cc5 0x168c3014eab89be 0x1b422c809c9d5b)) (q (w 0x3bce26f89e69dcf 0xd7a77accd30d41 0x2f40054efd86f2 0xddc6564f0b9732) (w 0x22c2844f118436 0x196451786609e93 0x3d2e7b48cae945f 0x9dc44e807f1101)))) (q (q (q (w 0x22761268dec9103 0x220e134888304cd 0xaaa0f4c02503d1 0x9dc5614f5d817e) (w 0xacc05186889ecf 0x1b9c1c982e105ca 0x198c13d82790dfe 0xacc3444f6d9586)) (q (w 0x3e1611488da8d13 0x1d827cdc57f0cc1 0x3a344b4476183e6 0xb5c7784e8d8bfa) (w 0x26e61fd89b885af 0x6340c780dd1be5 0x3a367998e8c9be7 0x3f82799c3251af5))) (q (q (w 0x119c6df493d927a 0x1c0a7d8c7e90fda 0x2a1c0528491008a 0x3c39c8f7f025e) (w 0x287c4508905031a 0x2d2c4f383db0256 0x3c105897c825f 0x287c0c6834d0086)) (q (w 0x1e9437588a1120a 0x1384272870c950f 0x1cfe38c873e9f6b 0x1c324f2c79113c9) (w 0xea2228c451089a 0x30aa7dec9c70cd2 0x52c2954fcd8ad2 0x65c3c7414b8a52))))))) (q (q (q (q (q (q (w 0x271c18e89568f1f 0x3f861138e129fbb 0x76c5fd856b13bd 0x2fee11382291686) (w 0x1e927f1c2cf0371 0x4e44004fe5938e 0x19e41484fe99056 0x292a148c6690cca)) (q (w 0xc741d44feb8516 0x39be1898e6e9fdb 0x1adc10d83771d09 0x117c28e4e858cca) (w 0x12fc24884729fdf 0xfa404b4ff1897a 0x6c201dc3b30076 0xa0c345834b06ce))) (q (q (w 0x63406c80dd00f2 0x198c34b888f143e 0x6321f4c38d138e 0xbf418083691df6) (w 0x2b0c42a888f01ba 0xe344e3866312aa 0xd2c1b386869fe7 0x3d827fac1891dc6)) (q (w 0x3fd450f87951d8a 0x271c33186970506 0x1e403e8f61871a 0x3fcc1b483011feb) (w 0x21c437b8395072e 0x2a1a7f9c38d138e 0x3fcc1f481af047e 0x198c447818b01b2)))) (q (q (q (w 0x2c620d7c38d138e 0x23bc66d43e9884a 0x12d2543c009028e 0x6946914b1981a6) (w 0xce019809c9a47 0x9a242cc30310b1 0x22408e4ff78452 0x15c6cd4ff9823e)) (q (w 0x3ff609e81769ff7 0x3ffe18a829505e5 0x235a800c1ab0139 0x38a42d983af07de) (w 0x3d22801c2950546 0x3b047c050058992 0x259c7224ec185d6 0x40264e38c98a00f))) (q (q (w 0x32a2805c19d0f75 0x37e2806c1930752 0x33464c89c71232 0xa8c17580e9201a) (w 0x3e043328ec10fc2 0x1f146d0870e9d83 0x55a387cf47104a 0x127432e500f9e7a)) (q (w 0x287a808cde50912 0x49480680cd1bf2 0xa8414a90110a56 0x3a4078900f0546) (w 0x403e76082eb1f02 0xa8c80789192011 0x3e04074900d019a 0x362425d500f85d6))))) (q (q (q (q (w 0x36263d3872913ce 0x19e4808cca91931 0x3a4066900f0cd2 0x34b4265500f9f02) (w 0xa8c80787e11126 0x3c41758da905da 0x21ea265cec11f02 0x3d1c5f04d2d9e8e)) (q (w 0x1e9c3948847105e 0x3a40668825138e 0x3e0415184cb01e2 0x9941a883a28997) (w 0x403e6fc80f89d83 0xa8c48c90138fc2 0x36a426582911d82 0x132e17582ed1f02))) (q (q (w 0x35aa48cc3bd1c71 0x2d8407a4d6b8856 0x5046fe4e3996ba 0x1f8406690089d83) (w 0x3b0424d8595202b 0x38a42d581b90442 0x3f8415182950776 0xbb426582eb0cee)) (q (w 0x28d449c84ba8937 0x3b064e388a09273 0x3b0439689391049 0xbb41324fe1938e) (w 0x132c04084cb044e 0x1286250848aa02f 0x235a80cd0170fc1 0x1840bb80c701fe)))) (q (q (q (w 0xe9480685950282 0x235e17584cb0326 0x108641d84211055 0x52436d84c50e95) (w 0x3bcc32e44c5800a 0x3341d190088db7 0x235e17588d72032 0x3bce65d84d30b19)) (q (w 0x211480dc277102d 0x40168028666a03b 0x12865eb84a10cb9 0x400c0d9900f0715) (w 0x14176856f1de6 0x406446b82950cce 0x126c15184cb05d6 0x400e0d68a129de7))) (q (q (w 0x2e140dc83770496 0x11747798c7f0ada 0x22c31b83af0762 0xd4c1a8865d0cce) (w 0x126c80c825311ae 0xd4e151829505d6 0x38e41d883ad2009 0x4064129800506a6)) (q (w 0x199a1a9c2a10996 0xde4804900d0116 0x94c46b80cd06a6 0x3e721a9c2eb2032) (w 0x26f246bc3530cd2 0x26f60c985950282 0xd4c80b86792029 0x3fc31b865e970b)))))) (q (q (q (q (q (w 0x197a71cc2eb018e 0x3d406484af09f2 0xbac14a82a11c72 0x3f7a71cc4cb000a) (w 0x2094760871b1936 0x112422e83b115de 0x169c10083d1013a 0x38e43298dfd0b5e)) (q (w 0x14151852d137a 0x15c03a849b0cca 0x64c265804b00a6 0xd4c33c8b850b2a) (w 0x48c18780f48097 0x16bc2d38201175a 0xb3433286531bfa 0x3a0c7f0430f86be))) (q (q (w 0x3b46544e3980a6 0x137c4e4858b1c72 0x12c5f9830f0cbe 0xd7c5c281930b2a) (w 0xa84151805700a6 0x1417682eb019a 0xd4c33c86650996 0x33407690108097)) (q (w 0x3f82187c6790cd2 0x2ee43a54b858292 0x12245c28fe10a56 0xc3c07a85030a0a) (w 0x33426f89c90b16 0x19e43f08665000a 0x235c25789bc861f 0x1f842658f3d0c6e)))) (q (q (q (w 0x12261a98679202e 0x37f403082010125 0x14160c985950282 0x19e428290090fc1) (w 0x18de1f58ba28a0b 0x12c80b80cd0a09 0x197a025c4cb06a6 0xa84151804b061e)) (q (w 0x405c26582ed05d6 0x1652025c48906a6 0x32464c81931cfe 0x13147f080ed09f2) (w 0x33432f858709be 0x24a187c56f0fc2 0x337c5a544c58326 0x2bbc07a81a50a0b))) (q (q (w 0x11245ca845d0762 0x13c02a87a3012e 0x131400283d100ba 0x6e42d785a70402) (w 0x13c02e830f0ca6 0xd441ab8221045a 0x405c244804b00aa 0xd4c33286690cf2)) (q (w 0xbac14a82a10546 0x12e24d84cb05da 0x5060a4814119bd 0xc3e116898118fd) (w 0x18e002806307d9 0xd4e17b83bb03c9 0x122619085ab1c51 0x10340ca8acd015d))))) (q (q (q (q (w 0x1f844e3832305f6 0x142448353063a 0xd9415182950096 0x126e02a805306be) (w 0x6e424d81ad00c5 0xd4c191831d081a 0xa8c02580050912 0x344a1a9ccef052a)) (q (w 0x12b46ac8d2103b6 0x12c14a82a3044e 0xa5471782f68937 0x388478944ad8096) (w 0xa8c25682e90997 0x271c05744ad8096 0x271c22986cc8b5f 0x1082366c07f04ee))) (q (q (w 0x337c3668f7b00fe 0x22c3e244218a9a 0x1f8421088250d0a 0x163c33180af111e) (w 0x38a42ca87e1138e 0xc3c35b82950546 0xba40f28e290afe 0x1414a82a30376)) (q (w 0x126c2568e730366 0x3e342d740af86a6 0x3f7417d88710dee 0xc743f08e73032a) (w 0x12b405782f70646 0x2be02583530936 0xc8424484cb05ed 0x12c14a82a30372)))) (q (q (q (w 0x3a141c3901286a7 0x10866a280f8870f 0x3a141c384898fc2 0xa541d581b8870f) (w 0xe1c75283511f8a 0x8a42e543ab9a8a 0xa546ec83aa8937 0x19941c38353070e)) (q (w 0xe1e7378fc686a7 0x8b41d5cdd30015 0x6e44ac83751baa 0x1d436444ad870e) (w 0x345c03982050076 0x142407a8bb7075a 0xe8c264862f06f2 0x7ec7148b830cb6))) (q (q (w 0x64c3f084ad036a 0x3340dd8aa31fda 0x1adc1c3808b05e6 0xc741a98e770cca) (w 0xec1c384888077 0xd4c17886650d6e 0xc4c74281b881eb 0xec21043538632)) (q (w 0xee07a83530fc2 0x3d63328ddf0039 0xc660e683191a19 0x388c0c986651f7d) (w 0xd4c6198f2886a7 0xe1e33281931a9e 0x6e2244c6651f75 0xb041d143198632)))))))) (q (q (q (q (q (q (q (w 0x12b618986651bae 0x28c2265c2c11ad1 0x4bc3d744ad895a 0x279c27a89bf0352) (w 0x12b44248d450cca 0x12b63f083870632 0x12b466f81a90911 0x122601d88070a1a)) (q (w 0x2b9a256c03b100d 0x92417d831b1b4e 0x9ac13483a303b6 0x21246a286651326) (w 0x228448288aa8d0b 0x1a146a280750d9b 0x1f841c38489095a 0x64c55d8352870f))) (q (q (w 0x28f478c43538cca 0x12266a2835313ce 0x22d429783b10821 0xa9417c861f016a) (w 0x337c2a68a6f090a 0x14cc041800b1996 0x99c10f8d0d1ab2 0x10460ed826b0cca)) (q (w 0x156a256cd451141 0x368c6fc452f9ef2 0xea412689930d56 0x2414256831d169a) (w 0x214c4c944ad8cca 0xd4c342c6651e9a 0x12b401d831d169a 0x199434283a290a7)))) (q (q (q (w 0x332c55a468586a6 0xec25683530cca 0x9246d38f9886a7 0xd4c03a826b04d2) (w 0x1a1417d831b1e32 0xe1c6a284890822 0x199425688531092 0x367218dc2530076)) (q (w 0x28d21a9c3130cca 0x35140c9836d09ce 0xdfc41c803b1092 0xd4c06686650746) (w 0x414389436d8626 0xd4c01d836d154e 0xc4c1d182cf06fe 0xe1c41741058cca))) (q (q (w 0x4142a684c9154e 0x94c33283a3059e 0xc4c68583530626 0x41633283130752) (w 0x416082831b0631 0x19940dc803b1315 0x37343874319863a 0x3da46cf8b5b0c5e)) (q (w 0x6cc04586650746 0x1f8407c8fbd0326 0xc6418e803b020a 0x4143f080f91bf2) (w 0xc6608287e10842 0x1fc0ce87df1ead 0x1f8442088070f8a 0xc4c082808b0076))))) (q (q (q (q (w 0x15b46db431b8632 0x2d746dd85dd0b3e 0x6d433288cf0992 0x6d479f431d836e) (w 0x137c476882486a7 0xd4c4678847063a 0x1f14417819d1efa 0x22c3f080f91a8a)) (q (w 0xc6c18c8313036a 0x364201dc03b020a 0x3e618c8665059e 0xc6e3328193137d) (w 0x1c3a18ec1051f89 0x1f8407c8d451be2 0xec18d854d0626 0xc74082808b0632))) (q (q (w 0x17d207ccdf90077 0x3712189c9c7203a 0xcca18cc8ff1c2a 0x18bc55b8df10a06) (w 0x6cc0db867716b6 0x1d403f8f50863b 0x7dc4ba81b886a7 0xe1e317873086db)) (q (w 0x2494253895f0a11 0x12f2208c6771be2 0x108627480d781ae 0x12260dc81cd1e2d) (w 0x249c256c51b105d 0x1a167208e430d46 0x2a0a148c2910ccd 0x12c17b47138b02)))) (q (q (q (w 0xb401589c08fbf 0x22d60128bd290a7 0xdb64e1824506d9 0x205a467cee90ded) (w 0x233e4e388cf0726 0xbcc17c836d172d 0xd54712436d8546 0x23b6273855891af)) (q (w 0xc843efc7df05e1 0x1e0c090495983a6 0x1fc34c82608f07 0x11fc7b5856a8d33) (w 0xcac1d049bd98c2 0x3e607c89c69393 0x3e4a518c0091915 0x19e47704a3d8a9a))) (q (q (w 0x2a9e11185ce9547 0x278a4e4c1ab1391 0x1c35649e3862a 0x17e633d85f88d5b) (w 0xeaa2a3c6790a8d 0x19c46b943ab82ca 0x2bbe33b8b5a95cf 0x272a048c66d0121)) (q (w 0x2469749cb875a 0x66e0cd8858969b 0x18a24dc89d0935 0xcb468c40638366) (w 0x227633a8a6290b3 0x34c23c9c66d0f25 0x2fc5bb4a63938e 0x5860d2816096b7)))))) (q (q (q (q (q (w 0x3cd231ec3af0c79 0x19cc5264b778ce2 0x19d633a8bdc949b 0x1a4a1acc1a506b1) (w 0x271c67046738ce6 0x87c2ef88bc8d27 0xe344e38394917b 0x63c42786f7072b)) (q (w 0x24631d8090970b 0x3e8a42cc1b310b1 0x6dc1dd466b8cd6 0x2e8e3388c648777) (w 0x3392338c6711e81 0x116c31e4bb98012 0x2f4e33d8cf68c7b 0x34ea1acc14306b1))) (q (q (w 0x3b45f84bdd938e 0x30ce2808d4897e3 0x226a632c59f1741 0x226e69389fb063a) (w 0x63a231c14908c5 0x38442d492f925e 0x322e79b8e6290b7 0x46a670c1a50125)) (q (w 0x1352672c06d10c2 0x1b4c13f4cf78c26 0x1bac1a54d138d5e 0x1fc6be87e09a2f) (w 0x264c1d34d1980ea 0x1c4e1f287129a43 0x41680981050521 0xa42697c2cf0745)))) (q (q (q (w 0x319201dc1050076 0xe1c30041059ed2 0x6dc6cf8677049a 0x3d22148cf690366) (w 0x319630d8c190982 0x5e402d85271b35 0x221c254887b0326 0x271c632856b0b9a)) (q (w 0x149e26f803b0892 0x199a031c05300c5 0x92c122884d0a4e 0x367c1c2824d0c02) (w 0xec7b481b3036e 0x19dc2d482910cba 0x137c26c8f468523 0x271c66f84a10f42))) (q (q (w 0xe1601d82a10096 0xe142a684c51a59 0x19dc045803b138e 0x1ddc1be8b9d0496) (w 0x6cc7b487df1f6e 0x1f7c0f286671b52 0x19dc30084490522 0x3da40d98a61049a)) (q (w 0x129c39886048523 0xa4432d824d0cc2 0x1cc430042918cee 0x149e33b824d070b) (w 0x127430f8081163d 0x19dc2fe864d0a4e 0x9a413381d9049a 0x1972148c291048a))))) (q (q (q (q (w 0x18041488677070e 0x187a148c24d0cee 0x18bc5be43878e9e 0x1d0466f8a0c8a4f) (w 0x181677a8e43109e 0x390c3bbc9051d81 0x15342ca8cdf0d42 0x337c4cb47a18076)) (q (w 0x390c3518927163f 0x2e7677a8b7d9c82 0x390c632c9a90d45 0x34b671186a11c82) (w 0x388c4f34d3199be 0x353e4c68ff69a77 0x2a6b9c98d04d1 0x15a424181a31d66))) (q (q (w 0x353c6794d7d9d8e 0x247c6a18dbc9a9f 0x1334005885f0456 0x6dc3198b030906) (w 0x6e26c8c5690346 0x36126cecd0f184a 0x87c24d8fcd1d02 0x15a46ce81b91f42)) (q (w 0x18046cd85cc9b3f 0x22f62ef821f117a 0x1cd628c87350319 0x2a3a6d1c30f19e5) (w 0x39143004da78bd2 0x26d413f4da98bba 0xd9410c86bf0d9e 0x316c1af8193067e)))) (q (q (q (w 0x2401f89810126 0x30147e68ffb00a2 0x98412f82050472 0x111438e86ff11f2) (w 0xed4756844900fe 0x330442f81bb03f2 0x6e40f585a31456 0x36742ef808b0fc2)) (q (w 0x2f146a286650bd6 0x153454785b908ee 0x27e457146bf8762 0x367c154808b0076) (w 0x6cc004898d061e 0x2b5c2f4845d081e 0x2abc1d786bf110a 0xec42a68a8f178a))) (q (q (w 0x221601e8ae28d7f 0x9a4154808b0076 0x30ac002898d061e 0x17a422e81b30492) (w 0x2d6c1d8854d151e 0x30641d78aaf0d7e 0xf447ce84d88bd3 0x351461589b5800a)) (q (w 0x26d411749f98a9a 0x67c1298d4513f2 0x13624dac03b0b5e 0x343400582eb004e) (w 0x1f840e68f0704d6 0x11dc5e282a3136a 0xebc55786bf16b6 0x17a42ef81b91832))))))) (q (q (w 0x17a62a683b1151e 0x6560c9817b0329 0x26d63dc80d30fd1 0x27e63e280d30fe9) (w 0x35141ab81951932 0x30ac4c0835e95af 0x212476c87929a1b 0x64c17d8fa519be)) (w 0xd5c56b83a70746 0x1f8404586651a1a 0xad79a9e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241184),(1,220453289410566),(14,133605495619799),(25,936841641964175495),(26,6752269527285920596103),(29,1581239),(37,1121499123834839191),(49,779210706868437131),(69,14966702233),(72,1035949972367917177),(87,77380439938290508061106315),(96,1153027620029595805),(107,12617969311017995788313),(113,25993897478173524536410118),(122,133605629862103),(124,14966775937),(128,106394622792095409355063328),(130,1121528813870096568),(135,544759209185847611513894019212),(137,6936818046012461826194),(147,4722780864068981317664),(151,4722780864067102048285),(157,27202970889757340920266758),(160,102814740209757),(165,67103500542408130997485714),(167,119859250954395),(168,3383607),(171,77380440032884794013974680),(172,1058458625931436205),(173,131945757810735),(175,8965959891371196465286),(176,7969930274887085269127),(178,1094478076094898315),(180,10552375363259330912270),(181,936852636879143048),(202,66498004475290311619412001),(205,4722659247085215490062),(208,1080949679992610849),(209,1040455773166362759),(215,32341164017163529934340122),(216,222104838832168),(244,1035927981531652239),(250,36271648864101102483046444),(280,599233709365912283562754015403),(289,67103463585864089290883211),(301,576487143736950822),(321,17833685210871661313736710),(324,136355885252797),(328,75264598474101915362189485),(329,34456525915544701768908806),(331,968375087236817043),(346,112443752355270242096283730),(348,13355960682153648021546),(358,121508719665298),(363,59822521210098784730594229708680224808),(378,133605830647955),(387,11437526317883373985814),(391,1080993118353318027),(393,111230030706454522499825711),(396,4685776416824698670783515229126811),(397,122608499990561),(398,75264598474125005643235501),(411,1116998273120780440),(413,1116994424628682904),(425,12550774799),(428,8892317028064202793099),(438,1094477526070411414),(440,2250764014361208225820),(450,140753663525076),(451,9003105598140916899991),(458,1441187618913386528),(461,7674710309364042915976),(462,34759827421229969580310534),(463,7932924208295196278922),(469,8965964399369407094918),(477,9187568552323835166893),(481,6899906536868590977174),(482,14462706768234112671750),(494,13208332681419164295238),(497,7416487435122425118868),(500,923349534779752584),(502,6198826668279202939014),(507,1085496717779533997),(518,842272097640358027),(520,9187564043225508806808),(528,1540278906014588953),(536,6346400623067902591112),(538,72544035498877165318299690),(552,224307956056145),(554,38690090853206458142228512),(560,8929224050653896237191),(561,986391134678147211),(562,104576326562183575138156550),(565,810744151469572235),(568,34457559077345613054541842),(580,8633913996644156039340),(582,1094498968694833299),(583,25390246441301327309316143),(589,1058470169796796589),(592,77380440023875945290465426),(598,1558365324012240922),(602,576510784042172438),(610,78074721927201),(613,851280947034923158),(635,36271058496239748084465688),(642,981870489264324640),(645,11409670190),(648,96217670500486),(650,136902151200925),(651,8154397733216500940936),(655,134702188298408),(656,1116998272919207993),(657,122608499892377),(658,77380440032896890051510454),(659,633900564712543781512793440455),(663,1585399018820436000),(669,224306613780509),(670,824194469158314016),(674,9445854494552153923753),(675,1121515068766822581),(676,828762947153240211),(683,1288149350664757280),(690,224308023312483),(708,140750441898141),(714,12886179873),(715,136902151053469),(717,36271648864101102147436584),(718,297139463225581012236298698758),(727,1004408282301333551),(733,66524816048183),(743,1085496717980573866),(752,1058458625931321514),(755,77380403125892995611984040),(756,601709891823529915310404985012),(758,119859250946183),(760,1245217),(763,15906709713),(764,1121529364297031849),(765,77380144830936418998681800),(770,72544183234991230369923086),(772,10552519497145680920598),(784,1094498968694874259),(789,157240564908046),(790,112443752355270242096021554),(794,9150639005139001606187),(795,131957033410763),(798,8892303533211192443049),(799,316949224232465717916732882976),(800,11585037213481465954351),(805,9187573045476692795570),(811,9445854494553496297657),(817,3539072),(821,544997684231733304),(823,544971292731113504),(824,7584022560),(825,34155991687204313848209440),(826,4464621020978478514208),(831,213856219643910),(832,34758831188952051322503190),(833,216055242899462),(834,65892212967520139009589262),(835,213308745809960),(836,34456636623030742931537938),(837,222652312666118),(838,224851335921670),(839,224853617901608),(840,3449143),(841,1080969474154922072),(842,1932114615060791328),(843,3547451),(844,3793251341224872521281136385900576),(845,8634076146574324023435),(846,102816082444422),(847,1288108114348269600),(848,579421831705618373486062075918),(852,70370891874318),(853,2351232),(854,1035948325248360595),(855,218256548134952),(856,220455571390504),(857,1121528812595183789),(858,3187043),(859,1153027620029792429),(860,3186983),(863,601709892008010871244563587252),(866,157233853964302),(867,508942496047685664),(868,1734183115005916004366),(870,576510784042172430),(872,8191345281055344517259),(874,11437526296992653131814),(876,576490992228941846),(877,77380440032864447276744736),(878,157233317150742),(880,1094492919233421465),(883,3547447),(884,3383611),(885,3416379),(887,1693419988129865753),(888,66497856824778177679360139),(890,6936818045462168944774),(892,3088705),(893,128108541304966),(894,65288783476248604570755222),(895,3547457),(896,999917878962176135),(897,3099395317538511470598),(898,218258695880776),(899,3318091),(900,3318099),(901,222656742391880),(902,224306009833544),(903,1035945572240318496),(904,181974812164168),(905,131957033328807),(907,3383631),(908,2744448),(909,3514703),(911,7584055384),(913,4722776358269995270214),(915,3383639),(916,3449175),(918,3514711),(920,16174973137),(921,3383643),(922,3394610782210772647950),(924,3514715),(925,3431499767861029175324),(927,4722848424660730306640),(930,1004408832326566061),(932,1099011914909311159),(933,8191340772507713495179),(935,102266997989527),(938,35063092001903540909523014),(939,3449191),(940,3481959),(944,33853797224871843798065196),(946,86447051359340069157986336),(947,3416427),(949,869297543762387097),(952,8929264587446643253417),(955,2351296),(957,8191345281055680061587),(958,576508586428514329),(959,8966117539351138853014),(961,3732409073848838952774638649884808),(962,3449203),(965,968382781602865235),(967,11806492703664504242205),(969,4464634533977927385120),(970,576491542320398358),(973,140753663402189),(974,11585253399457786454071),(975,8633923006042299809964),(976,70730388663688867928571918),(977,94018982731912),(978,3408000),(979,3440768),(980,3473536),(981,576509136654090262),(982,986391133134340230),(987,117657945169943),(992,71031291808897980798419078),(998,963856092365529116),(999,34456525915544701768949770),(1003,116010826260627),(1006,1288131754116513806),(1007,1121499123901980838),(1011,132504104665241),(1016,1288061931168702478),(1020,1117010367815032890),(1025,111612175663243),(1033,11409645614),(1037,936833944040595592),(1039,1117024663345430617),(1040,9445854495651665715369),(1041,136353804386393),(1050,7969822188495894134932),(1054,108203104088588605979025455),(1061,1504264404861640778),(1062,14832836817),(1063,3383583),(1064,2629919),(1065,1094484123408851079),(1066,576496490458251296),(1067,1117024659184681049),(1068,1121528813333258409),(1069,1540287703248683063),(1070,3449209),(1071,1094503917638443206),(1072,119311441690777),(1073,3383599),(1074,4464621029224211546137),(1075,193519952724033),(1076,869297544030822539),(1077,1035947773545725979),(1078,2892063),(1079,1062944631224893501),(1080,3383424),(1081,38690090808156164995727385),(1082,157231907782663),(1083,576527280542253112),(1084,73450766923757856256327884),(1085,70374650413088),(1086,4722884455657577693222),(1087,128103306305670),(1088,4169256925423617785888),(1089,1035927981598785704),(1090,515043509718027865225952346246),(1091,119311240405195),(1092,71334740879533037279838348),(1093,9187564043226314383574),(1094,73450766883216111613165715),(1095,3547423),(1096,7464226349789387355817909219360840),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,14967038042),(1100,828762948495417479),(1101,75264598474126657528004790),(1102,3394610781114079911995),(1103,1080983767806247005),(1104,3506304),(1105,2482463),(1106,8855301932278463569979),(1107,55617266144289887205113992),(1108,8523395679932774555783),(1109,1288079525166710798),(1110,11142315338119512449038),(1111,1044962121572802695),(1112,1094477525801844870),(1113,8633918497494601515146),(1114,1094477526070321287),(1115,999917328803635350),(1116,75264524655623515695136942),(1117,869298094524833945),(1118,9445818462456734146733),(1119,2629947),(1120,1044962122311065775),(1121,9445854489604284416153),(1122,837769592356388891),(1123,103914385440826),(1124,106115288629401),(1125,4722659243236857741326),(1126,3514721),(1127,7083819971070583324686),(1128,3481935),(1129,2951812344557387202574),(1130,4722780858017976107030),(1131,986392234793754779),(1132,102814874558598),(1133,792338148881836467957459779616),(1134,1292566082363932698),(1135,707150362641645626),(1136,3099395317540793450536),(1137,127005875364010),(1138,1094495120471548102),(1139,3481903),(1140,316932297315451575566598406158),(1141,1292563332980850710),(1142,12987084355170455969824),(1143,1053958323832209555),(1144,2547999),(1145,17833685210873310782750726),(1146,4722830383870988599310),(1147,4722830383871055749134),(1148,3547439),(1149,96218878427275),(1150,1049465169229766826),(1151,1040432131183337622),(1152,1117010367546597430),(1153,38688873246482259215908886),(1154,3514655),(1155,9445854496201354182809),(1156,77380440028378443594170535),(1157,122608500015257),(1158,213310893555784),(1159,103366643826827),(1160,10552375365460568571926),(1161,576508585958440982),(1162,1504264404861640718),(1163,129205167055014),(1164,12618090917005437362198),(1165,98416693690502),(1166,1288077325338148889),(1167,1094504467595583658),(1168,2892111),(1169,194069171585038),(1170,1121528813870317752),(1171,3416411),(1172,1094503917571162290),(1173,136904835915888),(1174,136904834941030),(1175,508947441970757646),(1176,132504104689821),(1177,1085494517078286505),(1178,9187568552323835429075),(1179,1044962120432017583),(1180,846824135369770922095881674774),(1181,85766269542459),(1182,856727655831627952069055873050),(1183,13208413754460270542886),(1184,116560246309013),(1185,4722884429816101527578),(1186,216198623187435542),(1187,9445818460808272208006),(1188,8191327264458348617875),(1189,999917329071677587),(1190,7969817691493806317718),(1191,9445849990953869033640),(1192,100617059377294),(1193,1035930179346415643),(1194,70370891841550),(1195,16644964481),(1196,1121499123834757255),(1197,6899911046515867697290),(1198,842274297670213779),(1199,140753663369417),(1200,3481969),(1201,72846304000435343800713352),(1202,129206173802669),(1203,131957301846188),(1204,1153054011463368876),(1205,9445818461904763715753),(1206,8486484158686758821927),(1207,3039543),(1208,1067457028019396764),(1209,576527279736946744),(1210,102816753819802),(1211,102816082665614),(1212,316932297315501120111107112986),(1213,58337054090517623562469515),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,129207784136843),(1217,3416435),(1218,11142315338119445266446),(1219,1612380482732572742),(1220,316932297315451575566866841614),(1221,633900562867666694564205658281),(1222,129207784038539),(1223,96218408665131),(1224,3481963),(1225,103915594293390),(1226,11585073225236054728730),(1227,1558374128561127450),(1228,4722848401019082522671),(1229,11437445227251558137903),(1230,905332938857848998),(1231,1657395039200673840),(1232,15201234093015732813856),(1233,1094495120404332698),(1234,999917328870465671),(1235,8191349782456284315798),(1236,1878129702104432666),(1237,1116998273120706712),(1238,999917878961627271),(1239,1153058410046562505),(1240,995408228329308296),(1241,8634112159971199967296),(1242,981884784526180375),(1243,77380440032895240448442568),(1244,576520133112717354),(1245,73450729886136376067539078),(1246,601709589444483044662576472214),(1247,140750441848992),(1248,1094477526070509718),(1249,1094477526070542490),(1250,869297544030929050),(1251,1572993),(1252,106115489931417),(1253,999917328266371207),(1254,133605831188693),(1255,8966135555399117086874),(1256,1153058410180837545),(1257,999917328870744214),(1258,224306345377817),(1259,118209782145162),(1260,576510785988304918),(1261,999919527894032538),(1262,1288077324331466777),(1263,1094498968359362743),(1264,133056142303399),(1265,100617461899411),(1266,1020139972515876141560916090905),(1267,70374918914080),(1268,576511335945879578),(1269,119859653066785),(1270,3357699280767241740306),(1271,127007620407462),(1272,8634076146574324023500),(1273,9187564038827596390553),(1274,8965964399368870273158),(1275,132506990739649),(1276,12215058455),(1277,136905372786896),(1278,1288079525166710806),(1279,1153027619626918041),(1280,1558374124400377947),(1281,73448995856160252103032966),(1282,8523206506205483950226),(1283,9445818460807399899309),(1284,134702725243050),(1285,122608500015261),(1286,193530153369632),(1287,1288061931168702486),(1288,7933050323380293140618),(1289,7674746346958362968204),(1290,38689020838453646253621274),(1291,70371898556442),(1292,1585337445162647584),(1293,1117026313418997970),(1294,1049439880529387670),(1295,70370891874326),(1296,1085497818096238760),(1297,136902151184556),(1298,4722762843619466625046),(1299,202317723697256),(1300,128105521250476),(1301,1085494518957400233),(1302,193522167259168),(1303,633900564306647844700552495256),(1304,134156727279763),(1305,9445854468161525776541),(1306,576517383058546710),(1307,8670987639222433071242),(1308,69521204589670402100478086),(1309,100616656593031),(1310,1094495670428688586),(1311,576509136654090295),(1312,16711925953),(1313,16712081630),(1314,8966176068551625236614),(1315,56221766037669437796352171),(1316,576493741612089370),(1317,576493191252230170),(1318,96722588789153246367678496),(1319,140750441873561),(1320,9445854480806043885734),(1321,1396163716999209010),(1322,9445818463004812189856),(1323,12322825909438941159438),(1324,9445854495651665453209),(1325,109413756493959),(1326,132506923557069),(1327,74962440756647601322213550),(1328,8486331036855090659496),(1329,74961887318285597900062784),(1330,1288077325875019802),(1331,13208413754460270772294),(1332,869297544769020057),(1333,1153044113106641049),(1334,9445854489055267061929),(1335,8929264580848835207334),(1336,1121523315976364201),(1337,1121529913046130869),(1338,8966176093294126874824),(1339,1044962122311319752),(1340,981886983817609243),(1341,1121530463808970968),(1342,1558304301049856011),(1343,972895727079022663),(1344,5192913426124863505728079415009431),(1345,1080992019110232231),(1346,1121529911972389045),(1347,8634076146022420430995),(1348,8670969634721743126733),(1349,13208337187767973240879),(1350,75264118773201901591347400),(1351,1062978719844090060),(1352,828762948696744074),(1353,869297544366366874),(1354,1504258906229702730),(1355,851278747542053002),(1356,98416425255046),(1357,67103352950441142341681286),(1358,131956025802833),(1359,100953497265085990207881230),(1360,936843841725644936),(1361,1121529912375124149),(1362,936831745017315463),(1363,1085496717980688557),(1364,136355885326525),(1365,136903762042904),(1366,11141234734),(1367,133605831123122),(1368,360328654267564046),(1369,508963938671919136),(1370,1288131758478589966),(1371,9187573055923462799573),(1372,3210111812980367835146),(1373,1153027619090071709),(1374,2842752),(1375,16711688345),(1376,9150679551831715512498),(1377,576496490189815840),(1378,186368428949510),(1379,104580938887782971285930043),(1380,8523395679382683443335),(1381,1094478076094881946),(1382,576496490458316832),(1383,15717659162145441464860687),(1384,851283145454321821),(1385,111233498888057286883606542),(1386,1080993118353596618),(1387,2765612307597917354731083049530835537134518388),(1388,96218677207186),(1389,8966090515553142882451),(1390,710654962694531072836135034905),(1391,1153027620029702304),(1392,9187564043226314358984),(1393,7674710320909586120840),(1394,1153054011530477741),(1395,193521630511136),(1396,999917328870269063),(1397,11806492703664571342873),(1398,12323506033797517328398),(1399,136905372631213),(1400,1085494518957662409),(1401,224851335962634),(1402,136901614207129),(1403,1121523315976626377),(1404,8966203116541158547657),(1405,1585337443686129696),(1406,140753663525065),(1407,132506722107585),(1408,5050919224414168924528865281761430),(1409,9150679564477508780242),(1410,1094504467595583690),(1411,8191327264457341984921),(1412,1044962121573015718),(1413,183624683593798),(1414,15090940898555117887506),(1415,1085496717980950733),(1416,106115557032093),(1417,9150666008041980919840),(1418,16108069005),(1419,6937411063155642406598053234081868),(1420,4722776342875020197913),(1421,999917324843294791),(1422,1630361895557636173),(1423,1558374128561651738),(1424,8966104026352293486731),(1425,127008761258150),(1426,12765561280205943169039),(1427,8523395679932774531207),(1428,1089975025887764626),(1429,8929066404872709161106),(1430,7969822195093433688212),(1431,1058449279075721355),(1432,1540287703315832914),(1433,1425423),(1434,9150404801458388541468),(1435,1058452027854921882),(1436,1153054011261919433),(1437,999917878961135639),(1438,999920078253408331),(1439,599233709365912283561411625098),(1440,599233709365916789913845137612),(1441,1094477526137757862),(1442,121510733349021),(1443,32038452888361113923944458),(1444,826975986097646090927729082438),(1445,70374918848544),(1446,8634076146022420242579),(1447,8560329705972183711912),(1448,8929061901822569136274),(1449,1153058410180575321),(1450,77380440028388890766655667),(1451,8966090515553142907027),(1452,1540294300318351379),(1453,8486475169636828995731),(1454,136903762043084),(1455,1044962122311344342),(1456,136903761952921),(1457,136902150979737),(1458,9187568552323835470040),(1459,1121529364297220297),(1460,1121523865061171353),(1461,8966117539901095518355),(1462,8929070911221921120426),(1463,17531343052985563827470346),(1464,73450471757835527735664806),(1465,13577844094016550699079),(1466,8966158069546815512711),(1467,508955139558866966),(1468,9445854495651665469621),(1469,1121514516997619865),(1470,8634058096980703576078),(1471,614090803558139169737283010694),(1472,85220741349398),(1473,9445854489604351516841),(1474,2398346971950310670350),(1475,1153054011463368893),(1476,9187519004481060266153),(1477,10589548074588344909856),(1478,508957339119116313),(1479,1094498968963309715),(1480,1288059731944095769),(1481,1067475172176052429),(1482,8191340771957957787802),(1483,1094478076094898330),(1484,1121529911972421813),(1485,779210707002572936),(1486,8634058113479887552526),(1487,12765561280206009982991),(1488,1121528813937164460),(1489,508955141102370830),(1490,4132304886632685076520),(1491,4462605538907061055616509398958228),(1492,1103484725191131290),(1493,1841985993033465862),(1494,8191340768109532520602),(1495,1842034374364004401),(1496,13208413748962376736809),(1497,1288077325875019790),(1498,1771099123350495215630),(1499,117657945956491),(1500,1094495120404111499),(1501,28110587807869520008265734),(1502,1950108670390173718),(1503,8966176086144348250251),(1504,130870942632526845019684878),(1505,1121529913046376658),(1506,1121529913046393045),(1507,77682450086326068823122067),(1508,136354006221005),(1509,1117020815256895700),(1510,851282596369686674),(1511,1094477525197996179),(1512,1099011913835520147),(1513,8892389095555858817184),(1514,1508776250087964704),(1515,1089990971155439762),(1516,9445854489604351402137),(1517,9445854489054595588249),(1518,8486367065094702358570),(1519,8707921672960839467182),(1520,12618090910408166268950),(1521,12618090910408166268998),(1522,1121523314097250473),(1523,11437373169657520111641),(1524,9003105606937009922230),(1525,2066283061724913541134),(1526,576493741612023834),(1527,819746951604134034),(1528,616567288431679163469495910553),(1529,134706416558269),(1530,67405547493827958780666004),(1531,157233317101590),(1532,74962367014719950362837190),(1533,73449143452635238231269527),(1534,8375664078813198925959),(1535,132506990543041),(1536,3431499767311273361436),(1537,1058448728716075162),(1538,1094503917571096746),(1539,4239479217460481894408915371786376),(1540,576510782230208526),(1541,224854087524358),(1542,1747432393037717551),(1543,222657211752454),(1544,1639371844329545772),(1545,96718788228419618550841369),(1546,1819489987075645487),(1547,102816485294234),(1548,133605831155925),(1549,11745411207),(1550,1058449279075868826),(1551,1094503917571219669),(1552,1049465722005479566),(1553,124807925784691),(1554,1085494518957334697),(1555,1094478076094881962),(1556,8670987648019666911370),(1557,1058470171877130378),(1558,508955141370806286),(1559,1153027618821636249),(1560,1094478076094660755),(1561,9187573043827760636039),(1562,3506241),(1563,8117414157133615882380),(1564,1049453073125277836),(1565,70370489188366),(1566,1121529913046163637),(1567,127005338452137),(1568,106115557187752),(1569,66799055180945065252061320),(1570,8043627195683594010770),(1571,1288079523354746894),(1572,11585037196439035723823),(1573,1896072624640639014),(1574,6899906536868456636566),(1575,8191327264457341853834),(1576,9445849990953869033645),(1577,9003105606937009897652),(1578,8523382168583801094294),(1579,864795044317855900),(1580,1117024664621220021),(1581,8966135548799832473746),(1582,8486502191235264069766),(1583,4722848400468722704410),(1584,1094498968963571890),(1585,1094498968963571893),(1586,1292661750546268186),(1587,73450582456316567458594962),(1588,8929066404873044705419),(1589,1040432681274695830),(1590,9445818460804581007502),(1591,8523413684433464967302),(1592,73147133372170714242826386),(1593,1040449725651321031),(1594,869297544769151136),(1595,576524531696025650),(1596,11437499272096421175334),(1597,1049460773398061206),(1598,13060772240176380764199),(1599,8855495625550381531290),(1600,127008760782983),(1601,8523395679932774949014),(1602,1040455769877831815),(1603,65289927079803932852248712),(1604,1089992620221554834),(1605,11437373169657520201743),(1606,132504104018001),(1607,14315218372491477352488),(1608,9187577549626411516057),(1609,114358605643791),(1610,129207784546474),(1611,1080966175620202523),(1612,70371898556438),(1613,1504258906229702670),(1614,1058470169931014317),(1615,183626025746446),(1616,936861433173614728),(1617,1540279456911474743),(1618,164378196393990),(1619,17531121683048928624328710),(1620,12886147105),(1621,1153027620029800601),(1622,103366643802282),(1623,103366643802285),(1624,102816082665611),(1625,1117026313418776754),(1626,102816283992218),(1627,1116998273120755879),(1628,8191340768108727459987),(1629,1040455773099180166),(1630,1094503917571063974),(1631,1035945574924869696),(1632,1094503917638443174),(1633,102816753819818),(1634,101716571013289),(1635,995415378779332754),(1636,842269349196808334),(1637,140750441783453),(1638,842273747041968275),(1639,2776769478865242402116728922995282164307984398),(1640,74961998034795331998515350),(1641,981886983817895994),(1642,1504261105521393734),(1643,100953939833753197487767566),(1644,73450730043779953600913542),(1645,8634076146023963771018),(1646,968374537145409671),(1647,14631010397),(1648,707149263667298440),(1649,8486321992267675230262),(1650,532362579718464875734703906952),(1651,9445602263284059644064),(1652,3357699280217485934598),(1653,6789163015433339715732),(1654,11745443979),(1655,12550791307),(1656,101716571005070),(1657,8670987648018593210506),(1658,842274846889312426),(1659,74055672591455035493900486),(1660,136902151053472),(1661,1099011912359174291),(1662,842269349196742790),(1663,127008761045127),(1664,11745435783),(1665,96217066496134),(1666,96218677297287),(1667,96218677321863),(1668,11745288327),(1669,127005942538415),(1671,1085496717980590253),(1672,77380440032895240448180391),(1673,4132358931477682290728),(1674,8670969634721742692491),(1675,1878034033922162714),(1676,15772000271),(1677,130303873360038),(1678,70730683680983610035609766),(1679,1053944579802652841),(1680,9445602256686251507854),(1681,7969898749689559433364),(1682,7969898769480768733332),(1683,136905372827879),(1684,122608499925149),(1685,8228225256203448934566),(1686,70730204065627246883995662),(1687,1153056207734767797),(1688,8634058113479888535566),(1689,1117024664621359272),(1690,13355929156955920621615),(1691,1094503917571219657),(1692,1121523315976298665),(1693,702645113344196696),(1694,1049453073729175692),(1695,9482747978299311702166),(1696,936841642433953932),(1697,8892398125847945208020),(1698,2031745),(1699,1117024664621293736),(1700,1094495120471548039),(1701,136349643120727),(1702,15704219723),(1703,1058470171877269679),(1704,1121496924475957398),(1705,134704335896755),(1706,1040455772025577647),(1707,9187451419145870164116),(1708,11745411211),(1709,1414234198319259698),(1710,65289927187896921448718471),(1711,128104850071694),(1712,136905372811433),(1713,8634098642579275219111),(1714,136355549790400),(1715,999914576467411037),(1716,824258249557745814),(1717,111611974221965),(1718,166029410254886),(1719,8965964399368870363290),(1720,9150562451642387767445),(1721,1058470168991449227),(1722,1359887),(1723,1085473625619144864),(1724,16175055041),(1725,132504104698040),(1726,9003105611887832391855),(1727,193521630543904),(1728,15827824379233628250182),(1729,1277985),(1730,1117026313418735794),(1731,73146875099735434166681735),(1732,549711571813506426841721995286),(1733,13208386729564038815782),(1734,128106460790951),(1735,1067481767030939814),(1736,5030644245775778653231108641431727),(1737,8523395679932774736007),(1738,93698687838172068329078806),(1739,11745214503),(1740,11744370703),(1741,119860794843274),(1744,15435751495),(1745,8855495625552462045359),(1746,576490992027566105),(1747,8855495625552462184620),(1748,9445818462457271369933),(1749,12765664862997775466522),(1750,9150666051479267508390),(1751,96217066496138),(1752,8965941876972686794890),(1753,136354877808745),(1754,9482684926257677164683),(1755,8707921672960638042284),(1756,824254950284607626),(1758,1080993118353195178),(1759,1558304301049856026),(1760,1630361895557619754),(1761,1153054011328569487),(1762,981870491076845706),(1763,129204361732262),(1764,96218408697990),(1765,102816485187731),(1767,190222692999197),(1768,9150638968851158327395),(1769,103366643605651),(1771,968375087236792473),(1773,9150679559526753444023),(1774,720661161926811784),(1776,15503581319),(1777,842273747646120104),(1778,134706416476340),(1779,18438258805648117498970122),(1780,136902151209129),(1781,8043694750228364476572),(1782,129205234262191),(1783,1099011914909573335),(1784,1121530463808970936),(1785,15090724712026558668814),(1786,1841985993033531402),(1787,8191345281055143190685),(1788,1966209),(1789,8670969634171383144587),(1791,140750441906333),(1792,1094478076094898346),(1793,1094477526137757831),(1794,6899911046515666509959),(1795,1117024663882883200),(1796,74961592165889465115672726),(1797,1044962121572728967),(1798,8634121186418619629703),(1799,1058444880223993998),(1800,1153058407831904440),(1801,96218677297291),(1802,842270998598623371),(1803,8929070911222122463402),(1804,8855274888140710928435),(1805,999919527893614667),(1806,1747458235386396716),(1807,1040432681274720431),(1809,10470228001),(1810,986391134476779675),(1811,12765664863547799822362),(1813,1121529363625943209),(1814,11437499272096421175318),(1816,136901614297260),(1817,8966135536155247419546),(1818,70373710807054),(1819,1094495120404078731),(1821,9003105611335123452051),(1822,824254950418882710),(1823,828762948898177171),(1824,119857236893723),(1825,10552519480646496944142),(1826,1062978719844090065),(1827,8486484121854260568154),(1828,8486322025257118032006),(1829,8486322025257453633670),(1830,66526628151328),(1831,66526359715872),(1832,1585388573459873824),(1833,117659959230487),(1834,1044962122311319761),(1835,132504104698016),(1836,1094495120403939478),(1837,1932092074401251350),(1838,508957338582122518),(1839,183623408468015),(1840,133604757184693),(1841,1396163716999208998),(1842,106115489857593),(1843,1288061932712206361),(1844,9482720952853525373111),(1845,8966176069101918019757),(1846,8965964399369407144070),(1848,1572897),(1849,102815948316811),(1850,1819518574713471015),(1852,968358042658816138),(1853,118207768879242),(1854,1121523315305357481),(1859,856757880895007686586844528662),(1860,833258850534670476),(1861,1067480117562171565),(1862,9445818461907917955247),(1863,1094477525802148006),(1864,1630397080600928330),(1865,1094498968963342483),(1866,1049465722005479594),(1867,936836693692104839),(1868,6863017558368784269427),(1869,846779546430816403),(1870,1121528813333184681),(1871,10847144907794660253719),(1872,74962256293718159898493070),(1873,1842038771873669164),(1874,122608500048056),(1875,936844940499165319),(1876,6936696433977169445003),(1877,119305602203680),(1878,1153054011261845673),(1879,8966117539901095764115),(1880,15772016779),(1881,129207784300683),(1882,1080990361923018823),(1883,8929174493463661822102),(1884,106115221422141),(1885,1914089222441812010),(1886,157233317150746),(1887,100617059156103),(1888,3506368),(1889,576522881891786822),(1890,213858971246598),(1891,1099011915513651410),(1892,1117012566838542363),(1893,1116994972370542650),(1894,1085496717511073962),(1895,9187573055923462774873),(1896,116561924006025),(1897,1094503917571096749),(1898,11744403471),(1899,864793943195303969),(1900,16644243545),(1901,11745411087),(1902,157787502641184),(1903,96218677100583),(1905,213858702778378),(1906,132504104640691),(1907,1085480220876841096),(1909,96218407854095),(1910,19647221518752543628550150),(1911,1288059732145324039),(1912,891425031574052344718489354278),(1914,70730204065627240575270926),(1915,767614100285683728870908674075),(1916,106115422945437),(1917,2176950012070290743302),(1918,869297543829495962),(1919,7504788693721075031186426613301288),(1920,8195009592078595304595239553302568),(1921,601711403312841325522302951578),(1922,222654258888719),(1923,100617059377291),(1924,130304208887976),(1925,75264598230903135491145862),(1926,4362567736),(1927,8966176092743229816966),(1928,106115422871725),(1930,13651108587333000773682),(1933,1612380482799722566),(1934,1639371844329496620),(1935,576519582752784426),(1936,4722884455657577725994),(1937,1010267275345448851108805279782),(1938,1117026313419038930),(1939,1288079525166833696),(1941,986394433816969373),(1942,8855504637700055998634),(1943,140750441906209),(1944,103916399558813),(1945,1085473625686319257),(1947,3288653839),(1948,7084391996402779259034),(1949,140753059315824),(1953,130304678666394),(1954,105559291002912),(1955,14362542169),(1957,9187564043223696793773),(1958,1153027619828375709),(1959,1153058409979445417),(1960,102815948193838),(1961,9187564019033635643561),(1962,4722884447410435317786),(1963,1288149352677900302),(1964,1094503917571121322),(1965,83021718093850),(1966,1089987120515678387),(1967,136902150955161),(1968,1318502717786347765770225310580742),(1969,106115221528733),(1970,3320675157441081655311),(1971,4722875425365424463904),(1972,1121528813870096557),(1974,2596430713750923623050349996458016),(1975,1153054009718284457),(1976,183623811121199),(1977,194069171585071),(1978,134702188167317),(1979,981902378725490711),(1980,1966161),(1982,14631256091),(1983,576510785250131994),(1984,842273747645841542),(1985,846779546363879592),(1986,792352656434416219274722344992),(1987,8117414164280642871450),(1988,119857237680263),(1989,761196308224655500),(1990,96722920582822204751077408),(1991,1058470170803527819),(1992,6936818045460759527558),(1994,6899861494274374975636),(1995,128655343083563),(1997,77380439974341297527259303),(1998,83021718216736),(1999,1085473625619234989),(2000,74962256293718160435437736),(2002,8117436690524915581076),(2003,1153054011463360681),(2004,1085496168560468137),(2005,140750441873441),(2006,869295894427836569),(2007,16644751449),(2008,856725237389530740534217719834),(2009,16711688216),(2010,224306345467980),(2012,14362288217),(2016,1932164099391881230),(2017,127005942538286),(2020,128650578813027),(2021,1414163272303001629),(2022,8966176092743498285194),(2023,85222285721734),(2024,842269349062525062),(2025,1094492919300546707),(2026,6789108968389319221384),(2027,999914576064487513),(2028,1058470171944280203),(2029,6936682921528952782988),(2031,126456722931745),(2033,134702859387048),(2034,3408064),(2035,66497856869826268782346380),(2036,1080983769819512859),(2037,4722884429266077171738),(2039,1558361475654434842),(2040,846853145309220564801958363154),(2041,292766415063482400),(2042,19647221532260593261871119),(2043,129205167054990),(2044,7969822186296669536399),(2046,56826413324833400558870668),(2047,842273747780182166),(2048,936854835633946760),(2049,62871522182373698807464076),(2051,8855495625552462225580),(2052,105556270645270),(2053,126454038577185),(2061,105560699969583),(2062,131954280636463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141e880f309b1 0x22c56b83511856 0x2d6c2f48c5b1a9e 0xebc07a854d0d7e) (w 0x18945e28aaf1832 0x17a623b861b095e 0x21243e286ef0fe9 0x1bbe06987948d7f)) (q (w 0x351443887910d7d 0x9c016826a8d7f 0x343607584d915af 0x1e526cec2271959) (w 0x21243fa88c7060a 0x20ba6cfcd45067e 0x3346cf8cdf1402 0xf4400584d91b3a))) (q (q (w 0x2d6c140808b1a1a 0x35142a688a10e72 0x18945e28c5b0d7e 0x2d6c2f484770c36) (w 0x280660c83af155e 0x3b6440b831110ed 0x34366a288490f8a 0x3b426c8ad707a1)) (q (w 0x280401d8d0d0116 0x18945e28c19075e 0x3722500c4770c36 0x68c3108ad783b6) (w 0xcd2686ca010116 0x161c1358ff903fe 0x201c09787da866b 0x69466f8d9d905e)))) (q (q (q (w 0xcd465b811d0326 0x22c6868c5b016e 0x2f146a28aaf1832 0x153423b861b095e) (w 0x2f1435f43359402 0x11dc65bc61b0c4a 0x3df44cb4d0d866a 0x53c02681809b3f)) (q (w 0x1fc3d0414f82a6 0x5ea6e6c7e11b77 0x44034ba7974e 0x32a46eac841105e) (w 0x68c56b4dd985aa 0x34343108dd90fc2 0x17a42a68607066a 0x34b219aca010ae2))) (q (q (w 0xec65b4ad78a9a 0x47265bc477066a 0x35146ce4d0d8356 0x69c55d4d2d9b06) (w 0x376466f8d2c9bb3 0x8d461f4d2d8cca 0x32dc0458d2d0372 0xcd401d8c5b0012)) (q (w 0x17a423b8bc50a9a 0x16ec46343359402 0x373c3ed89f506ca 0x1ce442088490fea) (w 0xa8c19f8d451142 0x17a45e281a3105e 0x2abc19a8a010a9a 0x32a40608e228b77))))) (q (q (q (q (w 0xa8c35f40c18326 0x189419a85bb0116 0x11dc5578bc50c36 0x31bc5028cec866b) (w 0x286c45884cd0b1a 0x16ee15182a7066a 0x1efa0afc1d102bd 0x17a63dc87bd1d86)) (q (w 0x1afe30d864d09b1 0x1afc26086170cb9 0x16146378f110666 0x3cc5c481b90cca) (w 0x2aca500c2a70546 0x1f844228cdf2036 0x193c6ac86b71c46 0x19942c7859f0b02))) (q (q (w 0x2d3c7888a2e9567 0x131c266861b1566 0x6e4458840d1402 0x153433285bb1712) (w 0x32c445845bb8546 0x57c2dd81b90116 0x1b720afc5bb0116 0x34c0ce828111d6)) (q (w 0x1ac1be817e8b77 0x16340dd85ba9403 0x2ace03580968b77 0x1fb42248dcf0f8e) (w 0x9841028fcd19ae 0x1a9c49388e711a2 0x28025e2c7e90d46 0x311c0c687c7024a)))) (q (q (q (w 0x16ec3f48353178a 0xa8c07a854d033a 0x6322ddc58d0376 0x5fc0c081250326) (w 0x1eba5e2c37d00d6 0x2f165e28e23188e 0x110c3d784491565 0x3f343de83fb1b9e)) (q (w 0x239c4688261040a 0x2f1435186a7124e 0x3d42dd87b900fe 0xcd40648c81000a) (w 0x75c0dc801f054e 0x1f841e6858d0376 0x15340af81a30116 0xc4c03a8f5082bf))) (q (q (w 0x163c4968453193e 0xfec28e873711a2 0x21044178cb5024a 0x1adc2b888710ef2) (w 0x117c332861d0c9e 0x16142cf8df90a9a 0x3f322ddc623099a 0x18e42dd89810446)) (q (w 0x16340fd81b9196a 0x188c30e84cd0b0a 0x57e19a854d02be 0x54c637821d15b1) (w 0x20402f45bb8bda 0x140348c6f1006 0x16342c281fb0372 0xfec64f892c8e6f)))))) (q (q (q (q (q (w 0x634353884111a2 0x64c0bc8e229007 0x2acc401882e9567 0x3df42b8807f00de) (w 0x281439b800a9007 0x193c17985bb0346 0x2bdc1d984cf0c3a 0x16140fd81b9066a)) (q (w 0x188c24184cd0b1a 0x200a39bc54d02be 0x1cdc04587e10192 0x187432782f30b76) (w 0xcd457b83b3099e 0x16342c281fb0372 0x57c3118483099a 0x2b8a2ddc54d01ea))) (q (q (w 0x22c1d18c81003e 0x102410f82450016 0x16ec7698f59084a 0xecc30e864f0cca) (w 0x7ec0dc833515ee 0x120c266858d0b0a 0x4e46df45bb8c46 0x16ee2dd8d848e6f)) (q (w 0x14448f85f7012d 0x200e769898d044a 0x375240dc81b02fd 0x18c5d3491f8c0e) (w 0x373448f80638326 0x21fc40182d50ae2 0x77c00583350192 0x22c3f081d50372)))) (q (q (q (w 0xaa401d858d03b6 0x16ec26685850906 0x200e2a680f502be 0x163432784d305ed) (w 0x16043304a058b0e 0x1612571c665098e 0xba45718bc58d7e 0x18e430d8a0505da)) (q (w 0x200c30d85bb066a 0x390446e8e4285d3 0x1d466f8ad6940b 0x15344c983811963) (w 0x98c0438250996f 0x1a5634a86ec810f 0x335e6fc88070692 0x201c7208695069d))) (q (q (w 0x10e40bf844919be 0x21c1348205048e 0x15342098df901ea 0x9a40bf8cb0810f) (w 0xe9c0438f09049e 0x19941998cb71e5e 0x21e0f080f50a9a 0x390440b893b12f1)) (q (w 0x1a566fc8595100e 0x2da434a81a5174d 0xbec07a854d010e 0x25e610f8fcc810f) (w 0x25e404385e30bf9 0x19940f0858115c6 0x205a043c4c70a9a 0x337c66b86a11276))))) (q (q (q (q (w 0x9141d38179032a 0x99c224808d040a 0x1d40378ff90872 0x3d43328d1b04d6) (w 0x18120f0c54d0826 0x16062a68e2300fe 0x223c3bc83130ec9 0x1fc222871d0e2e)) (q (w 0x5fc0c9816b0892 0x160403881791e9a 0x22c3f08085007a 0x5ae07a866503c2) (w 0x22c04283a31109 0x3f344bc8637048a 0x167c327816b1da6 0x131c04385870b1e))) (q (q (w 0x6e41d98bc5076a 0x2dc50d8b8915ee 0x1c00482f50162 0x200c30d82e918b6) (w 0x19940af85bb0502 0xe6a043c3350a9a 0x3c241d18c2b131a 0x38441f88a8f049a)) (q (w 0x19940d985b3075a 0x10dc2e4415f8116 0x30e43d18d6b00e6 0x39720b5c201035a) (w 0x6320f0c12d136a 0x333c3ed81e11dba 0x1334005802f00ea 0xd4431184cf0906)))) (q (q (q (w 0x5ac1d18389061e 0x1f840458cdf1c46 0x8143268909200e 0x57c0dc82011b7a) (w 0x21c33285250c9e 0x33e4654416b8a9a 0x258456941e18326 0x35fc3a087470e2e)) (q (w 0xe260f08ccf05d3 0x16060368b15151d 0x234a2ddc075012e 0x18162298597203a) (w 0x9840c6851312d9 0x289c3c088f9111e 0x18141fa85c90ba6 0x7842dd8ccf0712))) (q (q (w 0x6e4102820102d6 0x1f840af8dbd200e 0x163c043854d0116 0x57e33285250c9e) (w 0x6340c785131369 0x174c5138781111e 0x2ac20b5c3f50b92 0x5ae229816b1efa)) (q (w 0x20ac4008b190f7d 0x37e40b583898fde 0x5ac174838882d7 0x220a0b5cdf90a9a) (w 0x16ee0dc82e9843e 0x368c0b5860583c2 0x1234065416b8a9a 0x47c09081a51eea))))))) (q (q (q (q (q (q (w 0x21c19a816b1cf6 0x356403a86650a4a 0x16ec0fd82011abe 0x163c326864f02be) (w 0x57e3328525010e 0x5ae21b842b0b91 0xe2221bccf10b75 0x137c302887b08a6)) (q (w 0x37e433286611186 0x188a302c54d1b46 0xeb46d7848316b6 0x181432884371b4e) (w 0x16ec0d98dbd0456 0x199429280870a9a 0x2f744408434886f 0xbec19681e11bf2))) (q (q (w 0x10d60d98dbd040a 0x5fc1d181ad0065 0xd4452283570192 0x13043118a47054e) (w 0x369c0b584350cc2 0x19940d98dbd200e 0x21c19a80f50a9a 0xce21b87e10116)) (q (w 0x1fc64f89211afd 0x5fc1c48cdf086b 0x1c2f680c91566 0x37e419a80f50a9a) (w 0x25a302c7e10116 0xeb43028085007a 0x28dc7228a8f07ea 0x91411282470492)))) (q (q (q (w 0x15340dc808b0446 0x64c21a83888c0b 0x28bc0bf83a719be 0x1445ae824d0192) (w 0x24187898107ea 0x30ac2e88c950b96 0x1f8401981b90c0a 0x19940af84370116)) (q (w 0x37e42a6833501ea 0x57e66f8b128067 0x369c060816b02fe 0x22c11183570192) (w 0xc3c6d18c2b152e 0x18e450d8c530906 0x153433280331b0a 0xce6fc833501ea))) (q (q (w 0x88c21ac9590371 0x1d24615800b14be 0x262187c30f0546 0x26044c6817f035a) (w 0x369c117838302d6 0x32401d80f5200e 0xcc310830f0116 0x5ae2a68335010e)) (q (w 0x2a3c0d683ad1425 0x9240a9817f1c8a 0x6cc1228225048e 0x32401d80f502d6) (w 0xcc310830f0116 0x5ae2a68335010e 0x9340bf81ad07d9 0x144c0898d00a2))))) (q (q (q (q (w 0x30ac2e885cb0366 0x22c064816b1b7a 0x188419a80f50a9a 0x14ba0b5c0330076) (w 0xc3e6fc884f0e82 0x10de7218a790319 0x383a297cdf90d55 0x14bc21b807512a2)) (q (w 0x15340b58da30066 0x18164c081528a5f 0x5fa31bcc9d0705 0x65429745818b02) (w 0xcd407a80c90b02 0x368c31b86210c0a 0xcc01d816b0a9a 0x87c6b98c2a8a5f))) (q (q (w 0x14bc0768e3d0372 0xce2a6803302d6 0xecc5ae83c90c79 0x2a3c2ef81b9066a) (w 0x153401986651b52 0x120c153862282d7 0xf24260863c8a5f 0x2c0b583b31436)) (q (w 0xcd4615822f0a5e 0x36a454785df0372 0x5ae019854d0cca 0x8be26084cd0c79) (w 0x8bc50d8b5d1705 0x6e419a83b30b5a 0x19946d48a8f0bbe 0xeca2c0c0330a9a)))) (q (q (q (w 0x177c0dc8335045e 0x15343328da9151e 0x251c26c422f8066 0x3cc1178a1b16ba) (w 0x241d985ad0b02 0xcd4045816b000a 0x2a3c2ef81b9010e 0x153401986651b52)) (q (w 0x8be3988f4e82d7 0x353c19a8c530c72 0x2a3c2ef81b902d6 0x153401986651b52) (w 0x3c1c3108dae8b03 0x5ac2c081cd04d6 0x36a454785df0372 0xce019854d0cca))) (q (q (w 0x133c4b481ff1439 0x6cc3328d611436 0x211413b899e82d7 0x163c36e86a712c2) (w 0x286c2d7866103c2 0x3b426484cf0fc2 0x2d0c17b8489019a 0x6cc01d80f90cca)) (q (w 0x160619a803302d6 0x16bc6548f671089 0xc846ed84890fc2 0xec07c82fb063e) (w 0x3f0436545ad8366 0x53c0ca460584be 0x9dc30241958326 0xe0c0ca807f108a)))))) (q (q (q (q (q (w 0x16bc04580f50a9a 0x26ea302c03b0fc2 0x32430289df099e 0x6ec0e981cd0116) (w 0x5ac0d98621010e 0x277a302c3350066 0xbac2c0463796e2 0x160630284cf0c46)) (q (w 0x18142c085ad05ed 0x5ae019833502d6 0x18c4228f971101 0x1b1c42245818016) (w 0x64c038817f06ca 0x17b41e48ba70766 0xcc07a85af0b02 0xcd4064803b0a9a))) (q (q (w 0x9c00540718c42 0x1c43f08d5904d6 0x1944191869509b2 0x153430d8a1b0372) (w 0x5ac01d8621066a 0xbec17c82810c6e 0x36bc135407185ee 0x114c33945819ab2)) (q (w 0x1ac04e8193108a 0xbec01780750f42 0xec3f085af05ee 0x9dc7cb89888b5b) (w 0x206c03f884506ca 0x36ec01d806300ca 0x1f842d785ad0016 0xfac06481b90b02)))) (q (q (q (w 0x26dc191858f07e2 0xcd407a86650cb2 0x188407c8033010e 0x130417b816b0076) (w 0x18dc0388d53099a 0xfcc444407185f2 0x13362c0808a87e7 0x188401d8071067a)) (q (w 0x22a038c2f702d6 0x199419e894f1b1e 0xcd403881b915de 0x5ac01d8033010e) (w 0x54a038c2f70c6e 0x3e5c5da45ad80a6 0x16bc03f884504ee 0x16b41368aef0fc2))) (q (q (w 0x6540bf815300b2 0x56c5c241958076 0xe6c2d7806300ea 0x99c1f587e11532) (w 0xd9414882450b66 0x21c07a806b032a 0x18dc01d854d0066 0x6e431080c9019a)) (q (w 0xbac330887f02d6 0x133c50d84c90c46 0x3c40768665066a 0x249c6cf406380e2) (w 0x337c2ca86090d46 0x18dc03880cd00c6 0x18e01d854d0066 0x1c617684cf0c45))))) (q (q (q (q (w 0x37340ec88fb0015 0x18c0b586210372 0x56e01987a100ea 0x18740058a0319d9) (w 0x22c0ec816b0c42 0x1bec26c419580c6 0x2dec28088c30c2e 0x7640ca86390646)) (q (w 0x21c19a86650116 0x54a0cac06300e2 0x264c134817f043a 0xa460ec8d0300d6) (w 0x1fc422827711d1 0x2e9c1b2819305d7 0x16bc2f68aef02fe 0x1ac14887e103ca))) (q (q (w 0x21c07a854d0372 0x6ec0b5803b01f2 0x654064815b00c6 0xbaa176c621066a) (w 0x5fc1b2824d129e 0x1f840f285af0bda 0x3e4332806b0522 0x32a40dc81bb0076)) (q (w 0x56c0ca80c905da 0x1534043833501ea 0x18c0b5803b0c42 0x65634c85ae82b7) (w 0x81412387e1098a 0x38040ec88b5003e 0x3e4206837d0016 0x6e415181bb0076)))) (q (q (q (w 0x3e2470a81e48523 0x6e417d8291029a 0x56c151836d05e6 0x18840b5806300e2) (w 0x1d0a031c0870a9a 0x201c720855b1352 0xfcc2248ce119be 0x220c1248247098a)) (q (w 0x31b2038c9c70366 0x1c4517415b8cca 0x332c28240718366 0x1124049819300e2) (w 0x220c124824707e6 0x3d4332815b1bf2 0x220a038c1b30a9a 0x1c454183eb1542))) (q (q (w 0x18e40038c5b0982 0x14209897718a6 0x7c012802d0a9a 0x18c0d981e303ce) (w 0x2bbc19a80870066 0x944bb8c530c72 0x21c19a81e303ce 0x1afa038c1b300c6)) (q (w 0x20c7258e7b0906 0x1f14045826b0102 0x6cc04385b307ca 0x18c629863900e2) (w 0x314c31c8aef066a 0x1fd20b5c33500c6 0x5ac41788071632 0x16b20b5c0630a9a)))))))) (q (q (q (q (q (q (q (w 0x15c20941e385ea 0xc3c6ba843683cb 0x1534577859519be 0x18c629863900e2) (w 0x9141d14291866a 0x1994045832f04ce 0xbac6ba8ad685d7 0xcc2a68cdf0522)) (q (w 0x18c629863900e2 0x26d44aa4291866a 0xe6e694829085db 0x120c0bf80b10c45) (w 0x20c1338d03048a 0x15340f180f500d6 0xfce148807104d6 0x32606480b10919))) (q (q (w 0xfac04a819302d5 0x1304517887f0b66 0x17b417a81e318b6 0x6cc2a680870cca) (w 0xfcc045839b138e 0xcd4629863915de 0x256148806b00c6 0x114c0b58eab145d)) (q (w 0x2545d381930712 0xfcc04580c915de 0x18e4148839b138e 0x3d42a6866518a6) (w 0x2560d98063066a 0x2d2a0b5ca010359 0x78e6fc884508a6 0xce40bf8cdf15de)))) (q (q (q (w 0x27141bb8745048e 0x153407a819302d6 0x32404a81b300c6 0x199456f416b866a) (w 0xe6e4e38b4a8523 0xe6c22486011ef1 0x337c71182910737 0x19947a1816b1f2a)) (q (w 0xcd406480950a9a 0x5ae1a986a88193 0x49404a82911952 0x35dc6fc43538192) (w 0xd4e04a8353138e 0x2ac21f5cd4d105d 0x112435943f39aea 0x37e46a283eb07e6))) (q (q (w 0x12360698a1e87e7 0xd4c0c983f302d5 0xcc19a80c9024a 0x1c604a80710a9a) (w 0x22c064c21b1105 0x21c0d9809500e2 0xfac64f407180c6 0x35646d74095908a)) (q (w 0xd4e29784cc82d7 0x3512149c2b10525 0xfce4e38df910b2 0x1f140ce80d31932) (w 0x1604262c7e10fea 0x1c41a981b90a5e 0x242442b435380c6 0x233426f8d7f0a46))))) (q (q (q (q (w 0x25a46fc88a113ce 0x337c0fb866503f6 0x19940fb83a306f2 0xc1418184f6899b) (w 0x335429a8f6d0772 0x205c338845315f6 0x210441c882f0fea 0x35fc45088cd0e36)) (q (w 0x133442288a1119a 0x181c0fd89691bf2 0x6e40dd833f0cca 0x7dc1d488168773) (w 0x6e40cf81930cca 0x153425883530772 0x1c40318033010e 0x7dc46181e0810f))) (q (q (w 0xd4e33281b903f6 0x9ac6438d5d1a05 0x22c01b83310a02 0x64c67c81e10b2a) (w 0x148c40b41e186a6 0x3df458c81af0f8a 0x20bc40387f51082 0x15340dc81e103d6)) (q (w 0x35840dc41e19bf2 0x21c629863903c2 0xcd4019806300e2 0xecc3988f6e8067) (w 0x3b471e40638cca 0x5f42ca40718116 0x67c40a40878326 0x2044182884283c3)))) (q (q (q (w 0x14e409743358fde 0xee603f8bea825f 0x133678687e50f6a 0x20422c0c4531561) (w 0x203440a87b510ca 0x1f840608a168b5f 0xd7c09286650116 0x17b60dc8caf1a8a)) (q (w 0x178421283f70b65 0x197432d8b5d09fa 0x366a1fbc6650666 0x94430085cd009a) (w 0x10ac20742518bbe 0x10ae127804d0b9a 0x15343328ccb1bd5 0x136455280f28bc3))) (q (q (w 0x26dc1f885f707ca 0x5642e68b5d0cb2 0xfdc128842b0bc2 0x18640dc854d0ad2) (w 0xd7c33282a3054e 0x18547c1808b0bda 0xfac55841598066 0x9462a6807f1ef2)) (q (w 0x9440c98adf1951 0x13e450342518cca 0x15ac1288a7b0b3e 0x3e0c04587e102b2) (w 0x6e41af81250bda 0x56633280330c2a 0x14843fa86ef0f89 0x349c6a283390746)))))) (q (q (q (q (q (w 0x1fc04a42518cca 0xfde6fc87a911a2 0x22c3f082510a9a 0x88c10d82490ad6) (w 0xa8c14081b902b2 0x2d4c69d41598066 0x271c1998b130cca 0x9462a6859519be)) (q (w 0x264c133802519f9 0xa8c15382510116 0xddc1be861506a2 0x94601981b902b2) (w 0x22c3f085210999 0x94469385fd1d2a 0xd9415182810ad6 0x1654332824d06a2))) (q (q (w 0x6e40ac837706fa 0x1bfc7c642518066 0x148408085af0e9a 0x16ca080c9c7129e) (w 0x13e427e88870c02 0xccc080865d0cb6 0x25942dd808b0fc2 0x337c2ca82510ad2)) (q (w 0x5641bb837d049a 0x153433286150546 0x400a080c0330372 0xf4431c84d90a02) (w 0x120c1d683b10c3e 0x2c6cd840f1b8a 0xdf44b28f8900b6 0x15a41ad842b06ee)))) (q (q (q (w 0x40465a854d0446 0x3af20acc0330372 0x337c09287e1061e 0x6e40808cb50a9a) (w 0x10ae187818c84a3 0x86c1ad899300ea 0x153466f812504a2 0x9460dc8101196a)) (q (w 0x25846e083131055 0x1a8c35388410ece 0x10e406684490316 0x184c31783b309b2) (w 0x28bc32e858f0b4a 0x15ac2af80f50cca 0x23e46b643138a9a 0x15742c5874d0376))) (q (q (w 0x10e430f84490c9a 0xc4c26f8b5d0982 0x91c04587e10666 0xf34102821b0492) (w 0xdf446c841306b6 0x271c18e82511ce6 0x4042a68cb5024a 0x5642b580f50372)) (q (w 0x130430f42518066 0x332c0a643138ca2 0x243c7888cb51c76 0xc7633283770a9a) (w 0x13642c58dd317dd 0x11247b9855a8667 0xecc46c843919be 0xccc1da83c7079a))))) (q (q (q (q (w 0xc74309862f0c9e 0x91c6938df90626 0x243c1ad84130492 0x1adc1bb87e10116) (w 0x32d433282511e22 0x3d40dc81010a9a 0x94601981590ad6 0x32a4045808312ed)) (q (w 0x32d40c982911dae 0x136425386388523 0x99c24185830c3e 0xd6c1be814d1b8a) (w 0xcc2a6821b1c2a 0x285c3f0431d996a 0xa441288d45063a 0x6e40808cb5024a))) (q (q (w 0x94601981590ad6 0x337c03f8c650319 0x23642ca83190fc2 0x494128803b16ea) (w 0x6e4080854d196a 0x40601981590ad6 0x249c3a08d7f158d 0x33430486a3109e)) (q (w 0x56c24184d9100e 0x37842bf85830016 0xce4189826b08d6 0x32dc56b8ea500ea) (w 0x15ac0dc81010076 0x5662a68cdf0066 0x1404175832f1f35 0x1aac21b42518cca)))) (q (q (q (w 0x2c0818ada8523 0x6e43328d2108d6 0xbae03a82908207 0x160c0ee890b0206) (w 0x9446a2854d0202 0x40e01981b90ad6 0xbae6a282eb04d5 0xc4e26084fb1581)) (q (w 0x1534080810305d5 0xcc0dc856b04a2 0x6e40ac82510626 0x199466580330ad6) (w 0x15a42dd41038372 0xec019810302b3 0x1fc6658ef48207 0x1fc6948b7c84a3))) (q (q (w 0x1f8a128c66504a2 0x2284366890502d2 0x1a92175c03b02d3 0x1fd47ab81c31896) (w 0x177c2fe858f1072 0x1fc41782eb1bf2 0x15a42a6803b0cca 0x40c04587e104a2)) (q (w 0xcc0dc855f0a9a 0x2d5c00541038202 0x99c01280810b06 0x22c18989931106) (w 0x9141d4803b065e 0x19940818193074e 0x34a471180330372 0x360a012c1b90206))))))) (q (q (q (q (q (q (w 0x345a081c1b91a52 0xe9c3518e4106ca 0x10dc56b8ef50356 0x153466f866500ea) (w 0x137c08a8d3a85d7 0x160c0ad84d91bf2 0x264c1358ea50afe 0x5642b582eb1a42)) (q (w 0x186414081b90cca 0x40415480b70066 0x337c08180250076 0x28641c441158a9a) (w 0x8142e685df1bf2 0xfd43758741069e 0x10dc34286a3109e 0x1fc2a68e4119be))) (q (q (w 0x1f8c1dc87b282b7 0xeb401e415b82b6 0x25946cd840f012e 0x2400383a30496) (w 0x214128815b05f6 0x199408a808b0fc2 0x1c14081b90a9a 0x40401282a90012)) (q (w 0x199466581030076 0x14440be40258372 0xf60d2806b186e 0x378401e8cdf0735) (w 0x378401e41038ad6 0xf414841158b2a 0x40c68d81dd138e 0x19942a680f5022a)))) (q (q (q (w 0x9a403a808b0ad6 0x199408a81031e12 0x94045856b01ea 0x153401981b90202) (w 0x40e38d8094807b 0x15fc2fe89c71142 0x9344c9826700ea 0x19942b5803d048a)) (q (w 0x9401981b90a9a 0xcc04581590116 0x137c1f58c2c807b 0x120c056811589b2) (w 0x4520adc54d108a 0x21140ad817f016a 0x2e7461b808d0c06 0x93c12680f50cca))) (q (q (w 0x120c68d85830afe 0x40478482691a06 0x6e40ac856b1bc2 0x30da08ac54d0066) (w 0x3564122800b011a 0x1ac2bf8e951842 0x378469885fd0c02 0xfac2c0415b8ad6)) (q (w 0x56c125c8451efa 0x40407a8665022a 0xcc0dc8159007a 0x2ef43b641158a9a) (w 0x21043e28dc101a6 0x56e41787f5100e 0x45403a8269040a 0x564080803d0abe))))) (q (q (q (q (w 0x5a208ac0330a9a 0x32a44e3882f00fe 0x56e7cb815a82b3 0x153408a81590fc1) (w 0x9401e8ca90202 0x4566d287e0807b 0x1fc08a81690f71 0x346436641158fc2)) (q (w 0x32a44178807138e 0x92a0acc56b0a9a 0x76c1358d2700ea 0x375442487e11d16) (w 0x15c416a854d0c0e 0x37543f0424b8ad2 0x18ec4d58d0b049f 0x32a416a86070496))) (q (q (w 0x5642a685690ae2 0x9ac152816a82b3 0x3b404581db11fe 0xc4c1d78a3882d7) (w 0xa9430f8b7b0c72 0x5640b580ed0906 0x6e40808025007a 0x36e4133424b8066)) (q (w 0x15ac10f82a51d62 0x940ac808b02d6 0x404019803d0372 0xbae758800a84a3) (w 0x22c1288cdd0496 0xf40ac816b0ad6 0xcc0dc8101004a 0x275c6d882f8804b)))) (q (q (q (w 0xf601281cd12a2 0xa42080c0e71fa9 0x271c1c585951bda 0x8a446c8bce82b3) (w 0x271c36682ec82d7 0x92c0b487fa8497 0x5a62a689c71952 0x30dc643806d10c1)) (q (w 0xe0c0b48037034a 0x3d42a6815902d6 0x3404005803d0366 0x19c20acc0251d62) (w 0x3b64338416989be 0x40465481691212 0x7e40fb81b30cca 0x137c349416b804a))) (q (q (w 0x337c1d683d109b2 0xf8422e424b8a9a 0x1cc430809709b2 0x10c40d680e70496) (w 0x1d413581f902d6 0x120c2b481b302b2 0x3ac40198d010016 0x6946434073804a)) (q (w 0x1ce0398844812f 0x180430185c511f9 0x3d6c26c41598cca 0x5ae43d84df1efa) (w 0x32a401b8861190d 0x120c012816b0326 0xebc1e889c70a9a 0x5ae0128d0100c6)))))) (q (q (q (q (q (w 0x1412125c4f91041 0x2d46548c0302d6 0x15345ad84d901ce 0xf440058483138e) (w 0x5642248d01075e 0x15a40398a5d00c6 0x94758803d0066 0x13ec654887a82d7)) (q (w 0x564224816b09be 0x271c0398a5d00c6 0x3ac4019803d0ad2 0x3b6443d403d804a) (w 0x22c65489c700c7 0x92c1174073807a 0x1ce0398665004a 0x7ec0ff8f9d05ed))) (q (q (w 0x22c65489c70c06 0x1cc224803d0fc2 0x4022039c665004a 0x22c3f089f91952) (w 0x1ce0398159807a 0x19944e88d111a55 0x354454082f082d7 0x1994718816b0c2a)) (q (w 0x5ae01281b30066 0x5ac422845300c5 0x22c654807302b2 0x271c0198569007a) (w 0x1f842b8891e807b 0x6cc2a689c10912 0xf42b581d505aa 0x940388ca90066)))) (q (q (q (w 0x56648f87e080e7 0x162c0ff8d591686 0x32a403984d313ae 0x153416a807103aa) (w 0xf42b58571004a 0x43f140738066 0x56a000c7e90fda 0x157c654803d00e6)) (q (w 0x24ba0adc54d0066 0x20443da80d307f6 0x1ed458c87f682d7 0x32a44e387e51016) (w 0x2f94263866083f7 0x3b2a117c6650b4e 0x3c3450f87950686 0x271c18180d310f6))) (q (q (w 0x1ef409c81ae84a3 0x9420d7c7b30f72 0x2002128c1af08a6 0x6bc128882b1632) (w 0x3b6c61641af938e 0x1ec43f784f507f6 0x6bc3f987e90fda 0x74465481eb03f6)) (q (w 0x56c3f08d1f045e 0xf42b580250a9a 0x1cea0adc0730066 0x1d9c24b84f1163a) (w 0x20b45a58fe50ce2 0x1b34414882b153a 0x1c6464f41af938e 0x1fec3ff880107f6))))) (q (q (q (q (w 0x3b6c1488155035e 0x40400541af938e 0x7ee6f080371ab2 0x74411781af0b2a) (w 0x15340ad808b1a3e 0xf42b580250abe 0x7ec654415b8066 0x13620d7c1d10b2a)) (q (w 0x80c241857d0626 0x378401b8e8f0016 0x7446ac8e7b02b6 0xcc01e856b004a) (w 0x2414315835c83f7 0x205c78688a106ca 0x3a3c135807504a3 0x6bc0e8815b138e))) (q (q (w 0xcc012803d0ad6 0x6be03981fb0a42 0x2c04b859504a1 0x383403a84c71162) (w 0xcdc1358d590b16 0x6bc17d81ff03fa 0x7440ad8073138e 0xcc01e856b004a)) (q (w 0x3ce4092842a812f 0xcc4654854d19be 0x744117826b00ea 0x131c4e8861502b6) (w 0x9401e856b17ca 0x6be01980970cca 0x7ee37b87170889 0x11240fd8393118d)))) (q (q (q (w 0x27d403683650872 0xcfc4e380f5035e 0xf1c1d982fb076a 0x1d41988ca90496) (w 0x6cc2f2854d03ca 0x8bc135866517ca 0x25c2d38e0d02b6 0xf42b5802503a2)) (q (w 0x5ac40740978066 0x232a0b5c7e51016 0x32a40b589c704ee 0xa043cf41af8a9a) (w 0x2bac12a836505be 0x1d9c34886f71b82 0xc0c35186a5109e 0x1fbc3b280d30336))) (q (q (w 0x6bc415883b0f7e 0x6cc2af854d02d6 0xcc01e89c7004a 0x22c3f08ca902b6) (w 0x1f8403f8073012e 0x19947d34073812e 0xf4019856b00e6 0x3e9c2b5403d804a)) (q (w 0x1ce01980250cca 0x64c1d48cc50989 0xf401d80250cca 0x1ce03980330b8a) (w 0x282c22481ff15fd 0x1cc52a409780c6 0x216433280970326 0x1ce01283f3007a))))))))) (q (q (q (q (q (q (q (q (w 0x337c04bc8711341 0x21642a680731c46 0x148c01283f3007a 0x3472039c03d004a) (w 0x56e0d9856b1ac6 0x5ae01e85230049 0x262a08ac9570229 0xec0d98115065a)) (q (w 0x181c000854d0cca 0xec0b580730a9a 0x56c3f0856b0ae2 0x601e8033004a) (w 0x162c1da819d0bd1 0x388c50581f703fe 0xf40b580730002 0xcc2b5802507e6))) (q (q (w 0xc3c2ab40018a9a 0x1e7c1a9837919be 0x8bc30a858b0fc2 0x39f4196865b098e) (w 0x15ac0d986650b4e 0x9401e80730002 0x57a08ac54d0066 0x199408a80c10b12)) (q (w 0xfcc01e816b00e6 0x6000854d004a 0x337c5c689170fc1 0x6cc48483a306f2) (w 0xc2443240c1865a 0x1f6c4638de8822b 0x212406084df13b2 0x67458c8807022a)))) (q (q (q (w 0x21143e2883901a6 0x1534332882f0fea 0xec0b58073071a 0x15a401283f3007a) (w 0x3392000c0330002 0xdec4fa81810062 0x4062808b01ea 0x133c30f4025834a)) (q (w 0xa6470f88ff0596 0x4dc3e740338002 0x2c6450f879512aa 0x39841d1403d81a6) (w 0x43328aa30982 0x19b40008849064e 0x306318884880e7 0x34c4ec81a90fb5))) (q (q (w 0x140473087c5074a 0x20bc3fa84df0982 0x15343328aa3064e 0xf208ac0730002) (w 0xabc303819d0612 0x6ac4df403d905e 0x19943fa803d0f8a 0x42a681151092)) (q (w 0x1324091403d80e6 0x133c09040738232 0xb44161861f0982 0x3672039c00100e6) (w 0x2c0408269044e 0x16544e3856b1bc2 0x8a46ce411599be 0x40da8d7d1106))))) (q (q (q (q (w 0x22c01e8595138e 0x2f420adc54d19be 0x4520afc0010906 0x22c01e854d02b6) (w 0xa746ce411582be 0x271c00081150c3a 0x153466f803d0b2a 0x56e4e38d9c822b)) (q (w 0x13647fc858304d5 0x120c29780e70ad6 0xb2c162815b188a 0x3d1426f82cf05a2) (w 0x4542a6808b19be 0x56e01e85950002 0x3fe401881e704d5 0x36447588e7b023e))) (q (q (w 0x337c7a284df02b6 0x45431882cb05a2 0x40da854d0116 0x25a08ac03d0b2a) (w 0x45401e8595138e 0x26d204bc54d19be 0x1ccc3048437173e 0xe4c62286f7109e)) (q (w 0x130432e82fb058e 0x271c332861f08be 0x57c08a803d0b2a 0x25c66f80010c62) (w 0xafc36d41158a9a 0x16544e38665022a 0x337c0008631007a 0x201a08ac54d012e)))) (q (q (q (w 0xa74622415b9276 0x153408a836502b6 0x404b863102be 0x5ea04bc03d102e) (w 0x6940a74115834a 0x1b543fa4115822a 0x1e9c34888171092 0x12343e2416b938e)) (q (w 0x5ac64887f51efa 0xa0401e89c70a9a 0x415f829d058a 0x66e73d8ff882d7) (w 0x201c7ab8f371fe5 0x414e881702d6 0x271c45089050a9a 0x5ea0b5c7f5007a))) (q (q (w 0x64c0b5414f829e 0xb0c160829f029e 0x3d404b8001053a 0x10ec256416b8a9a) (w 0x2284482818d1696 0x1f144f28844835f 0x18c224855108a6 0x334438802500c7)) (q (w 0x249c0d78849143e 0xdec1ae81251fca 0x25c01e89c702d6 0x205c2a686650002) (w 0x27e450f41af807a 0x2e64260865d0652 0xd7409281af0c62 0x19940b589c706f6)))))) (q (q (q (q (q (w 0x6be000803d012e 0xd94060815f029d 0x8144868bed145a 0x9a477180c5034a) (w 0x1d403c87c50fc2 0x3d5c58c8a1f1e4e 0x14dc3fa8f7d100e 0x21c43a081af0a6a)) (q (w 0xf44e388a1120a 0x153407a8001012e 0x201c59286cc8183 0x225c06089c71696) (w 0x6bc01e8fe5124e 0x1b476880728183 0x187c0c086330596 0x3140c9816b1cc2))) (q (q (w 0x25c01e80c11952 0x53a039c0f50002 0x120c5fa8025058e 0x32a40628073099e) (w 0xf404b80c10326 0x9600080f50a9a 0x8140ec81950fc1 0x6dc0da83c31cda)) (q (w 0xec3708ca901f2 0xb1c17c81bb05f6 0x9414c84cf05e6 0x223c7ab403d8002) (w 0x1ce76c85590e9a 0x1fc3f08cdd05d5 0x120c3708ca900e6 0xbcc165861d0ad6)))) (q (q (q (w 0x13045bc8299099e 0x3e401d80010cca 0x18a039c54d004a 0x32a4039884910e2) (w 0x19942608b790dc2 0x9407c803b0002 0x18e012803b102e 0x15c4019856902b1)) (q (w 0x32a416a854d00c6 0xb2c30e803b0dc2 0x9414c84cf05e6 0xf601e80338002) (w 0xb1c01e8c450065 0x1534267848305e6 0xce01280010532 0xf666f8b8b0c11))) (q (q (w 0xf40308b8102fd 0xbcc08980cd13ae 0x2a1416582d11fa6 0x32a40198e610c3e) (w 0xec07c82990dc2 0x153407a8001004a 0x14b464485308003 0x172478485d0804b)) (q (w 0xf633b8a628067 0xc544f188990015 0xd3c145884680c7 0x25e07087ea80e7) (w 0x17ea060cb6116d1 0x204207ac4a5109a 0x102c59040f988a6 0x56622988008227))))) (q (q (q (q (w 0x14920afc6771e9d 0x14aa0b5c63114e6 0x1c0420584d71f9e 0x6560008a3d08fe) (w 0x2d220d7c58f1e35 0xef404b41e58832 0x384a0fbc4bb0972 0x8e45a341fb8456)) (q (w 0x7f61a58349008e 0x5960b282331c01 0x137c2738d491049 0x92e0618ffc845f) (w 0x3d62cf80f516c9 0x9461de856114cd 0xa4609082c90235 0x24f2162ce4114f1))) (q (q (w 0x142a163c9c7157a 0x2792164c07500fe 0x83c5f642df89d6 0x2ec058817885d7) (w 0x23143f442ed855a 0xc3e6af87e085e3 0x24144aa86dd00ea 0x26e441d43139142)) (q (w 0x214c1e743199056 0x2d0c0ff858a863b 0x944413433383aa 0xcde41688291032) (w 0xce64c984cb0371 0x156c43384e50a75 0xe264d1801c86a7 0xe6e003800119b1)))) (q (q (q (w 0x339a1d2c60716cd 0x107c2de43b9864e 0x10bc4fd43c3882e 0x2d447f43f39a4e) (w 0x15a417a4417854a 0x11dc27d84d6883f 0x313c591442b8002 0x15a400083c71a6e)) (q (w 0x2abc60c8a9a88bb 0x36a2235c4770002 0x2fa432e4489961e 0x1ffc2b087fc891b) (w 0x12b667187ec894f 0x225225cc8830115 0x273c50d44c1841e 0x8663618218898b))) (q (q (w 0x131e2a6847f15d1 0x3d2265c8b11805 0x164441e40f58cee 0x133e1ba8aca899b) (w 0xeca269c375184d 0x393a27acc1f1a6e 0x4e428e44fb89ce 0x7fc6f1450588ce)) (q (w 0x361a288c2f705f2 0x3df44ee4521800e 0x21bc1c945578f8a 0x162618a88a68b03) (w 0x16be6018c571839 0x337a2d9cd090fc1 0x393a2ddc5330a5a 0x16ea2e2c2770c7e))))))) (q (q (q (q (q (q (w 0x121426245bb8cca 0x1c02262c2f50cca 0xa464245d19e4a 0x32040ee8ea08bc3) (w 0x161c0ff8dac8bcb 0xfc410085b68bd3 0xe5c6458bb28b6f 0x19a437f888f0dce)) (q (w 0x17de074800a8bdb 0x1994241888d09b9 0x18163328fd68bf7 0x3b1a2e5cf2d0b95) (w 0x2bc230ac6670c92 0x180c1d983e119ee 0x2d7455b8a7b0002 0x185e2cf867707e6))) (q (q (w 0x19721a7c205069d 0x11dc31784d7070e 0x2f347f3461b8002 0xe1c32f46218552) (w 0x11fc000814a870f 0xecc29384d48297 0x28a226ac00116ba 0x19ec1d489bf1aee)) (q (w 0x23f40468afe8c57 0x18f66098efa8c6f 0x18fe11485cb1bd9 0x1c3232cc1451525) (w 0x279c43d8535089e 0x22844668afb13aa 0x14cc59e8c9e8cc3 0x287c052851c8ce7)))) (q (q (q (w 0x1a1645087390266 0x12f2087c1a5021d 0x110a349c3bd09ce 0x14ac1fa853317aa) (w 0x394429446958a62 0x2ac442783f50e82 0x1a5634a8125031a 0x8a46618a090cb5)) (q (w 0x13ac06b46998cca 0x31419482d281af 0x1a8619182f289d7 0x11a623480db1d0d) (w 0x1aa6338845314ad 0x2752355c2bf11fd 0x69c61746b79756 0xaf447046bf8cf6))) (q (q (w 0x190c11f83db09da 0x1e9c42e839312e6 0x242361c8710dee 0x99a365c1d903b6) (w 0x1b6e31f822913c2 0x287c56683430f29 0x3fc2370c38d138e 0xf3c49b46ef8e4a)) (q (w 0xec40b47179bc2 0x2c07289aa8e87 0xe0a3a2c03b046a 0x1c6466a43839ed2) (w 0x1d1e09687b88e33 0x11023b2ccbd108d 0x12fc272855519d2 0x1cb438d83bd146a))))) (q (q (q (q (w 0x29c30847a19142 0x14d429b890c8f6b 0x2d7430d83b28f7b 0x1f3e63088468c37) (w 0x6e23f6c4f50329 0x19e42cb8ccb1466 0x8143488d949007 0x70c0c786c90d4a)) (q (w 0x19b6336855c901f 0x19a467c83b90371 0x37e46a289c71aee 0xa041ad43b99f2e) (w 0x37c450481b89033 0x8140e188391f52 0x271c6fc8f9f1a8a 0x15bc3098b989037))) (q (q (w 0x3ea46f888b90372 0x271c7cf8d450076 0x19a41ba83a29043 0x9fc4a24853938e) (w 0x6e40f586af0da6 0xb9417382b110a6 0x271c1c68f9f1036 0x17ac0c988410412)) (q (w 0x1a441dc8df91f2e 0xe6440c82e28563 0x271c34882b105f6 0xac61dc82051f2e) (w 0x64c15886a50db9 0xec3fa42b18772 0x211a1dcc9c70733 0x117c1da8c3d0eaa)))) (q (q (q (w 0x136c312856b0372 0x163c2d5892d09ae 0x14044838f9f1042 0x1f14197808b1186) (w 0x35142f589c70cd2 0x38441280d3019a 0x21046fc83b90562 0x3bc2158cf9704a6)) (q (w 0x31044e346af8ebe 0xecc76784bc8da7 0x6ec2c589ef076a 0xbec37387291cc6) (w 0x394c208876d0ed2 0x185c06085bf104a 0x157c2b783f30ba6 0x167c45c85fd0c06))) (q (q (w 0x10464e3803b0cd2 0x70c03f819d0d91 0x21046a284111072 0x1f1406982530562) (w 0x237473342b18772 0xdfc40387db0256 0xd941dc89c706ea 0xac419787e686ff)) (q (w 0x31ba158c9c71a8a 0x188c4234411800a 0xac61588df88c2f 0x1d6464d8c8d1515) (w 0x12f44e3872b11a2 0x2d9c1d94623877a 0x2a2a2a3caa30a8e 0x2f7a364c6e30eb2)))))) (q (q (q (q (q (w 0x1d561d18f9f0ada 0x17f41d9864f0c5e 0x6e42ef8afd1a4e 0x19a45ae85450a8e) (w 0x1d7e4e382b104a6 0x6e431785df0ea9 0x193c2d585470766 0x94c33485a90b3e)) (q (w 0x2b922a3c9c70562 0x234464d47558cd2 0x112403f8bb30d4e 0x20e441283b90326) (w 0xb3c0dc8cf91cfa 0x288c4e346a7938e 0x1da433483a28ed3 0x271c15885470eaa))) (q (q (w 0x1db43538afe8edb 0x271c15885470eaa 0x1d545d045478ebe 0xac42a386510c9a) (w 0x1da469781b88a8f 0xe8a328c9c70cd2 0x1acc327842512ca 0xec44e386690eaa)) (q (w 0x19442d589f68d4f 0xac42a385dd0d4e 0x1fc3114547938e 0x151c3b4865a8c47) (w 0x188c1dc46518cd2 0x151c3b48df11072 0x1fc407462389be 0x271c6db831b0da6)))) (q (q (q (w 0x6e41dc82b104a6 0x20e4303856d1af2 0x1da432885ab1be2 0xac42ee8547138e) (w 0x211c0008d788637 0x188c4128b5d0636 0x1f9c284431b938e 0x1da432885a90762)) (q (w 0x34c3e245a9938e 0xee433485a9120e 0x16a618d85470ed2 0x16a45ae8b610f6d) (w 0x1da432e83b90636 0x173a18dc5470cd2 0xc6c15883a3048a 0x2a522d4c669138e))) (q (q (w 0x186c3ad88250e36 0x16a42af856d0aee 0x9142e683f5084a 0x163c57e8f9f0746) (w 0x19a430084490eaa 0x177c69388390386 0x271c1dc82b10636 0x1b9c5f388248b53)) (q (w 0x15dc6bc875d0002 0x186e4e3855f0ada 0x149442386c918f1 0x201c33485470076) (w 0xcbc3e2861b154e 0x1d542c788390386 0xac41dc85df1a4e 0x16a417d89c70636))))) (q (q (q (q (w 0x39142a68a428a8f 0x1f1430d8547104a 0x70c2d482fb065e 0x349c300858f1072) (w 0xee418d85df0eaa 0x37e415889c70cd2 0x18ac5c342b19a8a 0x3da4441431b874e)) (q (w 0x9a401d86368a8f 0x16a64e382b10fc2 0xb9417d81050745 0x34c0c786a50d22) (w 0x167c1f980c10f8a 0x19a46a281930b52 0x9a403a82670376 0xee44e382b10fc2))) (q (q (w 0x33e42a387688183 0x19a406083a9074e 0x1f844e38d450076 0x288a060cdf90562) (w 0x35141d483a7048a 0x41633489c70182 0x193c10d803b0919 0x9146bd86690bfa)) (q (w 0x271c1248d270ad6 0x1f8410f8d451bf2 0x362a1d4c0c10562 0x2fac3ac80751b2e) (w 0x64c716828b0dc6 0x87c420821b100e 0x19a42fe858f05f6 0x34c1248d271072)))) (q (q (q (w 0x9146bd832f0f8a 0x271c15887e10182 0x12366a281050772 0x37e424683a9108d) (w 0x19742a28fe28753 0x37e46a287690746 0x1a02246c669138e 0x1bb44828bb31b32)) (q (w 0x304102828b0692 0x3840c982b10fc2 0x1b4a2a2c1050772 0xea424645479ea6) (w 0x1f842a380c08753 0x35ea158cd450562 0x19a412282490cae 0xea40608d45138e))) (q (q (w 0x16ac73081b8848b 0x9143b48ba10746 0x19a44af8509093a 0x12366a283a9138e) (w 0x201c09588dd141d 0xe8c3ed83650562 0xee43b481a701c2 0x414122848d0326)) (q (w 0x8146a286691bf2 0x4164e388250182 0x4140008d791bf1 0xdfc0dc4105938e) (w 0xea428085f90f8a 0xe8c0608205020a 0x19a44e382450ed2 0x151441240c19a8a)))))))) (q (q (q (q (q (q (w 0xd9415888070182 0x19a412287690746 0x4144238d45138e 0x269413640c19bf2) (w 0x1c141ee8718820b 0x85465386c10782 0x1e9c3ab83fb1e3e 0x2f3c42342158182)) (q (w 0xac61cd8846848b 0x187455782891861 0x21521bfc2a705ea 0x200440888a50342) (w 0x25dc626439b8182 0xee60608a168753 0xf76135888f0d3d 0x2ddc57387e10e9a))) (q (q (w 0x2aec711448d81c2 0x39c224ec1931952 0x200c711450996c6 0x1d0a2a2cca90326) (w 0x14242a24547833e 0xff428e45098326 0x4cc23443fd826e 0x14764f6844288d3)) (q (w 0x16a658186331d8d 0x7c414582fd03f9 0xa2c12c86d883fb 0x5aa12cc0c11fd6) (w 0x19e4673416b8ad2 0x11fc42345df864e 0xab630382ac88ff 0x211a14cc299108d)))) (q (q (q (w 0xa7c423429d853a 0x17e63188846853f 0x211a2fec61d108d 0x15a4423461b8c3e) (w 0x187645888468ad3 0x211a2b7c6070add 0x184c42346198c32 0xe5e06083968c27)) (q (w 0x122a155c6070555 0x3042ae448b8c0e 0x156606085588abb 0x191a30fc0c10c89) (w 0x30432146238182 0x11de23b88468c57 0x211a23dc47b108d 0x120c4234485890a))) (q (q (w 0x17ce06085f28907 0x156a2f7c0c10bdd 0xa8c423455b8182 0x18be31788468547) (w 0x211a153c2a7108d 0x3041c942a5854a 0x17d606085f48727 0x2552318c909108d)) (q (w 0x181c2b646338182 0x18de06089028adb 0x211a321c0c113cd 0x286c4234645939e) (w 0x193e06087948c8f 0x2892328c9c1108d 0x30450a46578182 0x19a60608a3e8cb7))))) (q (q (q (q (w 0x211a340cb03108d 0x2be4423469f956e 0x1a9e42f88468d4b 0x21c2359c0c10e45) (w 0x30443b46c18182 0x198e06086628d93 0x1e92369c0c10f4d 0x30445046d98182)) (q (w 0x1c1606087a88ddb 0x211a391c0c11495 0x30450f4755939a 0x1d7658288468eb7) (w 0x2d023afc8e5108d 0x181c4d747698c0e 0x1df6060877c8edb 0x304a3cacbf9108d))) (q (q (w 0x2dac42347a58182 0x1ea663388468f4f 0x2d423dbcc63108d 0x149442348038c0e) (w 0x203e060887a8a4b 0x31c240ccc3d108d 0x181c634481b8c0e 0x214e3038bf29043)) (q (w 0x211a42bc0c110f9 0x33ec42348599862 0x217e659884690bb 0x211a432cddb108d) (w 0x29d4423486f9b0a 0x21de6a4884690e3 0x2d2a43dcdef108d 0x30446a487d8182)))) (q (q (q (w 0x2206701884690ff 0x211a3a4c749108d 0x2d0c42348859c02 0x21ce0608872910f) (w 0x211a444c6071c55 0x316c423488d9732 0x229e71b88469143 0x211a458c0c11491)) (q (w 0x39ac42348c59c66 0x234e72c88469197 0x38d246ace69108d 0x2f1c42348dd8182) (w 0x23a6749884691cb 0x266247dca31108d 0x30442a49038182 0x2426539884690ab))) (q (q (w 0x211a485cc05108d 0x304790490f9d5e 0x96e060825a923f 0x23da093c0c1024d) (w 0x30464c48f78182 0x24be0608f7e9243 0x244a49dc0c117d9 0x3044a149138182)) (q (w 0x11560608454927b 0x25ca4a1cf03108d 0x30470349458182 0x253e5c78846928f) (w 0x118225ac0c10969 0x181c75b44618c0e 0x25565dc884692a3 0x211a3b8c6070ee1)))))) (w 0x2f585ea 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16309280983),(1,220453289410566),(14,133605495619799),(18,73148203427459771806204050),(25,1058470170803470504),(26,6752269527285920596103),(29,1581239),(30,636374026459819421294994178112),(37,1121499123834839191),(49,824258249356419210),(56,1004420926685913241),(57,11585645181838706425882),(67,8117432186925086769185),(69,14966702233),(72,1035949972367917177),(74,1504334232642338830),(75,1035927976699158551),(87,77380439938290508061106315),(96,129),(100,8486344547104015622312),(107,12618117929805699014681),(113,25993897478173524536410118),(122,9187568552323835470024),(124,131954280898624),(128,7932928700348475007112),(129,1932176197242535950),(130,67103316034415754728292487),(135,66498926902567639046103180),(137,8966176086146227085451),(138,544759510679549845813050114194),(147,414381199336103968),(151,576510784042172445),(157,27202970889757340920266758),(160,102814740209757),(165,73450361095387682943762578),(167,544759510679549847462585991314),(168,3383607),(171,77380440032884794013974680),(172,131953878245434),(173,102265050898493),(175,136905372598441),(176,7969930274887085269127),(178,73450877464594764998754476),(180,14563549216),(181,9445854495652940931253),(202,8966176086696251818199),(205,65289927187888124550307978),(208,1080949679992610849),(209,1040455773166362759),(215,1612416770911297606),(216,222104838832168),(240,136352327729185),(241,16106881056),(242,6774587279018832520536410773061702),(244,1035927981531652239),(250,36271648864101102483046444),(251,12618608874393092939858),(253,129204361674891),(254,52174531574125303540517569615538561070),(266,145657968840508864789447987494046799118346),(268,14905446625006609326090),(279,1094495115034959961),(280,599233709365912283562754015403),(289,67103463585864089290883211),(290,842266599142613106),(293,56826413324833400894414988),(295,579421831705699450376935620640),(296,108203325485551235583762519),(300,34758794277445106273533967),(301,26391433527334),(321,17833685210871661313736710),(324,136355885252797),(328,7969808679346279465096),(329,34456525938062699905761286),(331,968375087236817043),(332,100617462112370),(334,102816485367922),(335,99517816004722),(337,102816619585650),(338,100617327632498),(339,102816350888050),(341,819754100241612915),(342,837768498751094899),(344,1035946121862733938),(346,112443752355270242096283730),(348,13355960682153648021546),(354,119859250954267),(355,73148646144801838861910042),(356,1392655),(358,121508719665298),(363,59822521210098784730594229708680224808),(367,1020139972515876141560848982041),(372,8671005642625088069800),(373,4722848401019082498074),(374,599229476797202399425694245004),(376,981886985562406939),(378,124255217016946),(387,11437526317883373985814),(391,128104447197230),(393,1049431630500069398),(396,72544183234959341580550186),(397,9445818461905300709536),(398,8966081500107618345143),(409,8966158060200966676649),(410,9150666030035837517881),(411,7261716727097430492021553269448794),(412,57128497273344510236213390),(413,1116994424628682904),(423,1414224295198343194),(425,1010265462251754731707113406493),(428,8892317028064202793099),(438,1094477526070411414),(440,2250764014361208225820),(447,1117026313418793107),(449,75264524642091273853288628),(450,140753663525076),(451,616567893005278442977163165847),(452,1094496219915960474),(457,1441187618913452064),(458,1441187618913386528),(459,1441187618644951072),(460,1581110),(461,8855301948774091194416),(462,34759827421229969580310534),(463,7932924208295196278922),(466,1121528812863561843),(468,56524034363537195648860302),(469,8965964399369407094918),(476,3154378778),(477,9187568552323835166893),(481,1630361895557537869),(482,14462706768234112671750),(494,15975668589032565563424),(497,7416487435122425118868),(500,923349534779752584),(501,15705260107),(502,6198826668279202939014),(505,136905372786893),(507,131957100593199),(510,190221619183627),(518,842272097640358027),(520,8523413684433464967307),(523,8966158051953823932563),(527,1094503917570711699),(528,1540278906014588953),(533,1094492921246458006),(536,6346400623067902591112),(538,9187320822455069933703),(539,10552519497145680920590),(552,224307956056145),(554,4464625538324551630880),(558,8966176092743297212554),(560,8191336271652905345139),(561,986391134678147211),(562,104576326562183575138156550),(564,12766687287315840819219),(565,8966135551550423122054),(568,34457559077345613054541842),(571,118211795902578),(573,120410819158130),(575,120410953375858),(577,118211661160562),(578,120410684416114),(580,1153054011530428621),(581,981901281160478835),(582,6124827987613814546464),(583,25390246441301327309316143),(589,1058470169796796589),(590,140749099434017),(592,77380440023875945290465426),(595,8634112156672665083962),(598,8634112154473641828406),(602,50031738748950),(604,8486506676690265374873),(608,91277847448039477437923375),(610,9482743480200128585875),(611,1094495120403849351),(613,73450914353572713774268550),(614,886401642377635721902182293551),(615,1094480824873951386),(617,1094480824873951402),(618,633900564712543780962836250824),(629,75264635128894884081279129),(634,1094503917571219660),(635,36271058496239748084465688),(637,66526292607008),(642,12765664862997775466555),(644,2039841),(645,11409670190),(648,8597025012095827361942),(650,136902151200925),(651,8154397733216500940936),(654,826971452515142071625730637838),(655,134702188298408),(656,8929061901823173116039),(657,122608499892377),(658,77380440032892491400659058),(659,633900564712543781512793440455),(663,1094498968694907027),(669,224306613780509),(670,824194469158314016),(674,16711352353),(675,1499169),(676,828762947153240211),(683,10552519497145412935712),(684,193520221224992),(685,193520221159456),(686,193519952724000),(690,224308023312483),(692,129208120270962),(694,15436898419),(695,15705333875),(704,6490955433159391457044966790332448),(708,55315034689386229911437448),(714,12886179873),(715,136902151053469),(717,36271648864101102147436584),(718,297139463225581012236298698758),(724,9150679564477508763829),(726,981886983751221391),(727,71031476294353117611524250),(729,10134544430),(731,136355549880457),(733,1157536165378867293),(738,38690090848684714022527008),(741,1080993118353334442),(743,1085496717980573866),(744,74962366951662407680409735),(751,1121502422638174368),(752,127008760848519),(754,9150666051479267565703),(755,77380403125892995611984040),(756,9150666051479267647654),(758,130875701991586400339157024),(759,1657386792527921232),(760,1245217),(761,1657386792527724592),(762,1657386792259289136),(763,824242854582960266),(764,136905640812658),(765,77682450068309471021678739),(766,134155586650226),(770,1157540563022454873),(772,10552519497145680920598),(777,134705409843314),(778,75264598447103409892565202),(779,124258908258418),(780,124808731189362),(781,134154512908402),(782,842271545871089778),(783,1693419988130136120),(784,544749839051600474697813344396),(785,1693419987324829752),(789,1693419988130267192),(790,112443752355270242096021554),(791,136905641074802),(792,77380439906763660663775346),(793,2147663886),(794,9150639005139001606187),(795,3247018814125625311254),(798,53171716140775940716398939242125008902),(799,1080993118353318063),(800,11585037213481465954351),(801,6174736416),(802,8338928240844812271730),(803,1117016966630621298),(805,9187573045476692795570),(807,30790016974870),(808,842273746773524594),(811,396360749821411350),(812,986394433817034909),(813,3394610785512663023642),(816,1837539022818508825),(817,432),(820,48384350666807),(821,544997684231733304),(822,1585333595194130464),(823,544971292731113504),(824,7584022560),(825,100953497278563251502424078),(826,4464621020978478514208),(831,213856219643910),(832,9150643533480191475826),(833,216055242899462),(834,576510785048805395),(835,213308745809960),(836,34456636623030742931537938),(837,222652312666118),(838,224851335921670),(839,224853617901608),(840,3449143),(841,1540297599927115798),(842,67103463608342499840753678),(843,3547451),(844,75264303285683031262011567),(845,8634076146574324023435),(846,102816082444422),(847,9187564043225643262066),(848,1121496924475826326),(850,8892389116448459006066),(851,1058473471284658290),(852,12322933995826776825870),(853,8523229028602338467990),(854,1035948325248360595),(855,960749673774033640112840310822),(856,220455571390504),(857,409875400350056518),(858,3187043),(859,3283862732437419278342),(860,3186983),(863,1085473624411054233),(864,413),(865,21270102361636707541986367970941927456),(866,157233853964302),(867,508942496047685664),(868,66528238829624),(869,999899734335611001),(870,576510784042172430),(872,8191345281055344517259),(873,420),(874,11437526296992653131814),(876,416),(877,8929305124791964360879),(878,157233317150742),(880,2398342472750273396758),(883,3547447),(884,3383611),(885,3416379),(886,428),(887,1010262439420710375717817466898),(888,66497856824778177679360139),(890,6936818045462168944774),(892,3088705),(893,128108541304966),(894,65288783476248604570755222),(895,3547457),(896,999917878962176135),(897,3099395317538511470598),(898,424),(899,3318091),(900,3318099),(901,222656742391880),(902,224306009833544),(903,1035945572240318496),(904,181974812164168),(905,131957033328807),(907,8560329699376321978543),(908,576519582283071558),(909,3514703),(911,7584055384),(913,32438948806682),(915,3383639),(916,3449175),(918,3514711),(920,16174973137),(921,3383643),(922,3394610782210772647950),(923,1558304301049856059),(924,3514715),(925,3431499767861029175324),(927,4722848424660730306640),(929,1499200),(930,5030616993865876554747850454548614),(931,981868283596857368),(932,1099002566443196530),(933,8191340772507713495179),(935,102266997989527),(938,124259646742642),(939,3449191),(940,3481959),(941,2147696662),(942,1062978720179503218),(943,986407080079966322),(944,33853797224871843798065196),(946,1058472919313989746),(947,3416427),(948,579423041886100378984556101747),(949,869297543762387097),(950,1153058407831904371),(952,8523413677836462268531),(955,2351296),(957,8191345281055680061587),(958,47834125090841),(959,8966117539351138853014),(961,3732409073848838952774638649884808),(962,3449203),(965,968382781602865235),(967,11806492703664504242205),(969,4464634533977927385120),(970,74962256311735308865028210),(973,140753663402189),(974,11585253399457786454071),(975,8633923006042299809964),(976,38689426666822714819526662),(977,94018982731912),(978,11806208973589042167833),(979,8191345281052122964082),(980,68312389450507019835555954),(981,576509136654090262),(982,986391133134340230),(986,13651108582383788711955),(987,1017933926738862194),(990,213311497658440),(992,71031291808897980798419078),(998,963856092365529116),(999,1017933926738837618),(1003,116010826260627),(1006,1288131754116513806),(1007,1121499123901980838),(1011,132504104665241),(1014,73450914551755840752902348),(1016,1288061931168702478),(1020,1117010367815032890),(1025,6863013045421294633075),(1031,5906235424),(1033,11409645614),(1036,1121520564580032626),(1037,58337570698438026057629811),(1039,1117024663345430617),(1040,6899902034917157068915),(1041,136353804386393),(1050,7969822188495894134932),(1054,108203104088588605979025455),(1061,1504264404861640778),(1062,14832836817),(1063,3383583),(1064,2629919),(1065,134705007009907),(1066,35738154827808),(1067,517972787932479526),(1068,846779544618819698),(1069,1540287703248683063),(1070,1098981675721973874),(1071,1117016964818419826),(1072,119311441690777),(1073,3383599),(1074,9150602976892477169778),(1075,193519952724033),(1076,869297544030822539),(1077,1035947773545725979),(1078,2892063),(1079,1117016964482875506),(1080,8671014676764995158130),(1081,4464580488031405129753),(1082,157231907782663),(1083,986407080079450226),(1084,73450766923757856256327884),(1085,1099002568590942322),(1086,6174670880),(1087,414375148330893334),(1088,842274297670066290),(1089,1035927981598785704),(1090,846779546565165170),(1091,842274297670320242),(1092,1121523313761656947),(1093,9187564043226314383574),(1094,1121511768487010418),(1095,3547423),(1096,7464226349789387355817909219360840),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,14967038042),(1100,828762948495417479),(1101,75264598474126657528004790),(1102,3394610781114079911995),(1103,1080983767806247005),(1104,8338874179505261527154),(1105,2482463),(1106,8855301932278463569979),(1107,986406527370879090),(1108,8523395679932774555783),(1109,1288079525166710798),(1110,11142315338119512449038),(1111,1044962121572802695),(1112,32989308665882),(1113,8633918497494601515146),(1114,1094477526070321287),(1115,999917328803635350),(1116,75264524655623515695136942),(1117,869298094524833945),(1118,9445818462456734146733),(1119,2629947),(1120,1044962122311065775),(1121,9445854489604284416153),(1122,8338770595064497520754),(1123,103914385440826),(1124,106115288629401),(1125,8670816494190054449266),(1126,3514721),(1127,7083819971070583324686),(1128,3481935),(1129,986406526230118514),(1130,9482644370219249098866),(1131,986392234793754779),(1132,102814874558598),(1133,792338148881836467957459779616),(1134,4966629390),(1135,707150362641645626),(1136,3099395317540793450536),(1137,127005875364010),(1138,77682154866345702977593458),(1139,3481903),(1140,1017933924859535474),(1141,1292563332980850710),(1142,12987084355170455969824),(1143,1053958323832209555),(1144,2547999),(1145,17833685210873310782750726),(1146,4722830383870988599310),(1147,463901001410535438),(1148,3547439),(1149,134150553231474),(1150,1049465169229766826),(1151,1040432131183337622),(1152,1117010367546597430),(1153,481918149437308975),(1154,3514655),(1155,9445854496201354182809),(1156,1121520564311597170),(1157,1058472919582457970),(1158,213310893555784),(1159,8191345281054136230002),(1160,10552375365460568571926),(1161,47833655017494),(1162,1504264404861640718),(1163,129205167055014),(1164,12618090917005437362198),(1165,98416693690502),(1166,1288077325338148889),(1167,517972787932512298),(1168,3154378774),(1169,194069171585038),(1170,1121528813870317752),(1171,3416411),(1172,1094503917571162290),(1173,136904835915888),(1174,136904834941030),(1175,50032946708506),(1176,132504104689821),(1177,1085494517078286505),(1178,9187568552323835429075),(1179,1044962120432017583),(1180,846824135369770922095881674774),(1181,32989308600346),(1182,517946946456313882),(1183,13208413754460270542886),(1184,116560246309013),(1185,594282251440225659523716825202),(1186,66527433523256),(1187,136355549790391),(1188,8191327264458348617875),(1189,999917329071677587),(1190,7969817691493806317718),(1191,1017933924591100018),(1192,7785363769252576936051),(1193,1035930179346415643),(1194,986406527639314546),(1197,6899911046515867697290),(1198,842274297670213779),(1199,140753663369417),(1201,72846304000435343800713352),(1203,131957301846188),(1204,1153054011463368876),(1205,9445818461904763715753),(1206,8486484158686758821927),(1207,3039543),(1208,1067457028019396764),(1210,102816753819802),(1211,102816082665614),(1213,58337054090517623562469515),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,129207784136843),(1217,3416435),(1218,11142315338119445266446),(1219,1612380482732572742),(1222,129207784038539),(1223,96218408665131),(1224,3481963),(1225,103915594293390),(1226,11585073225236054728730),(1227,1558374128561127450),(1229,11437445227251558137903),(1230,905332938857848998),(1231,1657395039200673840),(1234,999917328870465671),(1235,8191349782456284315798),(1238,999917878961627271),(1240,995408228329308296),(1241,8634112159971199967296),(1242,981884784526180375),(1244,576520133112717354),(1246,601709589444483044662576472214),(1247,140750441848992),(1249,1094477526070542490),(1250,869297544030929050),(1252,106115489931417),(1253,999917328266371207),(1257,999917328870744214),(1258,224306345377817),(1261,999919527894032538),(1265,100617461899411),(1268,576511335945879578),(1269,119859653066785),(1272,8634076146574324023500),(1273,9187564038827596390553),(1274,8965964399368870273158),(1276,12215058455),(1277,136905372786896),(1278,1288079525166710806),(1279,1153027619626918041),(1282,65892212823396703455674382),(1285,122608500015261),(1286,193530153369632),(1288,7933050323380293140618),(1296,1085497818096238760),(1299,202317723697256),(1301,1085494518957400233),(1302,193522167259168),(1306,576517383058546710),(1307,8670987639222433071242),(1309,100616656593031),(1310,1094495670428688586),(1312,16711925953),(1313,16712081630),(1318,96722588789153246367678496),(1319,140750441873561),(1320,9445854480806043885734),(1321,1396163716999209010),(1324,9445854495651665453209),(1325,109413756493959),(1328,8486331036855090659496),(1329,74961887318285597900062784),(1330,1288077325875019802),(1331,13208413754460270772294),(1332,869297544769020057),(1333,1153044113106641049),(1334,9445854489055267061929),(1335,8929264580848835207334),(1336,1121523315976364201),(1339,1044962122311319752),(1341,1121530463808970968),(1342,1558304301049856011),(1343,972895727079022663),(1347,8634076146022420430995),(1348,8670969634721743126733),(1350,75264118773201901591347400),(1351,1062978719844090060),(1352,828762948696744074),(1353,869297544366366874),(1356,98416425255046),(1358,131956025802833),(1359,100953497265085990207881230),(1361,1121529912375124149),(1363,1085496717980688557),(1364,136355885326525),(1365,136903762042904),(1366,11141234734),(1368,360328654267564046),(1370,1288131758478589966),(1372,3210111812980367835146),(1375,16711688345),(1377,576496490189815840),(1378,186368428949510),(1380,8523395679382683443335),(1382,576496490458316832),(1383,15717659162145441464860687),(1384,851283145454321821),(1386,1080993118353596618),(1388,96218677207186),(1390,710654962694531072836135034905),(1391,1153027620029702304),(1392,9187564043226314358984),(1395,193521630511136),(1396,999917328870269063),(1398,12323506033797517328398),(1399,136905372631213),(1400,1085494518957662409),(1401,224851335962634),(1402,136901614207129),(1405,1585337443686129696),(1407,132506722107585),(1408,5050919224414168924528865281761430),(1411,8191327264457341984921),(1412,1044962121573015718),(1413,183624683593798),(1414,15090940898555117887506),(1415,1085496717980950733),(1416,106115557032093),(1417,9150666008041980919840),(1419,6937411063155642406598053234081868),(1421,999917324843294791),(1422,1630361895557636173),(1423,1558374128561651738),(1425,127008761258150),(1427,8523395679932774531207),(1428,1089975025887764626),(1429,8929066404872709161106),(1430,7969822195093433688212),(1431,1058449279075721355),(1432,1540287703315832914),(1433,1425423),(1434,9150404801458388541468),(1435,1058452027854921882),(1436,1153054011261919433),(1437,999917878961135639),(1439,599233709365912283561411625098),(1442,121510733349021),(1446,8634076146022420242579),(1447,8560329705972183711912),(1450,77380440028388890766655667),(1452,1540294300318351379),(1454,136903762043084),(1455,1044962122311344342),(1456,136903761952921),(1460,1121523865061171353),(1462,8929070911221921120426),(1463,17531343052985563827470346),(1465,13577844094016550699079),(1467,508955139558866966),(1471,614090803558139169737283010694),(1480,1288059731944095769),(1481,1067475172176052429),(1482,8191340771957957787802),(1483,1094478076094898330),(1485,779210707002572936),(1488,1121528813937164460),(1489,508955141102370830),(1490,4132304886632685076520),(1491,544751652587908354480348020884),(1492,1103484725191131290),(1494,8191340768109532520602),(1495,1842034374364004401),(1496,13208413748962376736809),(1497,1288077325875019790),(1499,117657945956491),(1501,28110587807869520008265734),(1503,8966176086144348250251),(1504,130870942632526845019684878),(1505,1121529913046376658),(1508,136354006221005),(1509,1117020815256895700),(1513,8892389095555858817184),(1515,1089990971155439762),(1516,9445854489604351402137),(1517,9445854489054595588249),(1520,12618090910408166268950),(1521,12618090910408166268998),(1522,1121523314097250473),(1528,616567288431679163469495910553),(1531,157233317101590),(1533,73449143452635238231269527),(1534,8375664078813198925959),(1535,132506990543041),(1536,3431499767311273361436),(1537,1058448728716075162),(1539,4239479217460481894408915371786376),(1540,576510782230208526),(1541,224854087524358),(1542,1747432393037717551),(1543,222657211752454),(1544,1639371844329545772),(1546,1819489987075645487),(1547,102816485294234),(1549,11745411207),(1550,1058449279075868826),(1553,124807925784691),(1554,1085494518957334697),(1556,8670987648019666911370),(1561,9187573043827760636039),(1562,3506241),(1563,8117414157133615882380),(1565,70370489188366),(1567,127005338452137),(1568,106115557187752),(1569,66799055180945065252061320),(1571,1288079523354746894),(1572,11585037196439035723823),(1574,6899906536868456636566),(1575,8191327264457341853834),(1576,9445849990953869033645),(1578,8523382168583801094294),(1580,1117024664621220021),(1582,8486502191235264069766),(1583,4722848400468722704410),(1589,1040432681274695830),(1591,8523413684433464967302),(1593,1040449725651321031),(1594,869297544769151136),(1595,576524531696025650),(1596,11437499272096421175334),(1597,1049460773398061206),(1598,13060772240176380764199),(1599,8855495625550381531290),(1600,127008760782983),(1601,8523395679932774949014),(1607,14315218372491477352488),(1609,114358605643791),(1610,129207784546474),(1611,1080966175620202523),(1613,1504258906229702670),(1615,183626025746446),(1616,936861433173614728),(1617,1540279456911474743),(1618,164378196393990),(1619,17531121683048928624328710),(1620,12886147105),(1621,1153027620029800601),(1622,103366643802282),(1623,103366643802285),(1628,8191340768108727459987),(1629,1040455773099180166),(1631,1035945574924869696),(1632,1094503917638443174),(1633,102816753819818),(1635,995415378779332754),(1636,842269349196808334),(1638,842273747041968275),(1640,74961998034795331998515350),(1641,981886983817895994),(1645,8634076146023963771018),(1646,968374537145409671),(1647,14631010397),(1653,6789163015433339715732),(1655,12550791307),(1657,8670987648018593210506),(1658,842274846889312426),(1660,136902151053472),(1663,127008761045127),(1664,11745435783),(1666,96218677297287),(1667,96218677321863),(1669,127005942538415),(1670,7969862735735947444372),(1671,1085496717980590253),(1673,4132358931477682290728),(1674,8670969634721742692491),(1679,1053944579802652841),(1681,7969898749689559433364),(1682,7969898769480768733332),(1689,1117024664621359272),(1690,13355929156955920621615),(1692,1121523315976298665),(1694,1049453073729175692),(1695,9482747978299311702166),(1696,936841642433953932),(1697,8892398125847945208020),(1699,1117024664621293736),(1701,136349643120727),(1706,1040455772025577647),(1707,9187451419145870164116),(1708,11745411211),(1709,1414234198319259698),(1711,128104850071694),(1714,136355549790400),(1715,999914576467411037),(1716,824258249557745814),(1717,111611974221965),(1719,8965964399368870363290),(1720,9150562451642387767445),(1724,16175055041),(1725,132504104698040),(1727,193521630543904),(1728,15827824379233628250182),(1729,1277985),(1732,549711571813506426841721995286),(1733,13208386729564038815782),(1734,128106460790951),(1737,8523395679932774736007),(1739,11745214503),(1744,15435751495),(1747,8855495625552462184620),(1749,12765664862997775466522),(1750,9150666051479267508390),(1753,136354877808745),(1754,9482684926257677164683),(1760,1630361895557619754),(1761,1153054011328569487),(1762,981870491076845706),(1763,129204361732262),(1764,96218408697990),(1765,102816485187731),(1768,9150638968851158327395),(1769,103366643605651),(1771,968375087236792473),(1772,1153027619090047129),(1774,720661161926811784),(1776,15503581319),(1777,842273747646120104),(1778,134706416476340),(1779,18438258805648117498970122),(1782,129205234262191),(1785,15090724712026558668814),(1786,1841985993033531402),(1787,8191345281055143190685),(1789,8670969634171383144587),(1791,140750441906333),(1794,6899911046515666509959),(1796,74961592165889465115672726),(1797,1044962121572728967),(1800,1153058407831904440),(1803,8929070911222122463402),(1804,8855274888140710928435),(1805,999919527893614667),(1806,1747458235386396716),(1807,1040432681274720431),(1809,10470228001),(1810,986391134476779675),(1811,12765664863547799822362),(1814,11437499272096421175318),(1822,824254950418882710),(1823,828762948898177171),(1824,119857236893723),(1827,8486484121854260568154),(1828,8486322025257118032006),(1830,66526628151328),(1831,66526359715872),(1833,117659959230487),(1834,1044962122311319761),(1835,132504104698016),(1837,1932092074401251350),(1838,508957338582122518),(1839,183623408468015),(1841,1396163716999208998),(1842,106115489857593),(1848,1572897),(1850,1819518574713471015),(1852,968358042658816138),(1853,118207768879242),(1854,1121523315305357481),(1860,833258850534670476),(1862,9445818461907917955247),(1864,1630397080600928330),(1867,936836693692104839),(1868,6863017558368784269427),(1869,846779546430816403),(1870,1121528813333184681),(1871,10847144907794660253719),(1873,1842038771873669164),(1875,936844940499165319),(1876,6936696433977169445003),(1878,1153054011261845673),(1880,15772016779),(1881,129207784300683),(1882,1080990361923018823),(1884,106115221422141),(1885,1914089222441812010),(1887,100617059156103),(1888,3506368),(1890,213858971246598),(1892,1117012566838542363),(1894,1085496717511073962),(1898,11744403471),(1899,864793943195303969),(1900,16644243545),(1901,11745411087),(1903,96218677100583),(1905,213858702778378),(1906,132504104640691),(1907,1085480220876841096),(1909,96218407854095),(1910,19647221518752543628550150),(1911,1288059732145324039),(1915,767614100285683728870908674075),(1916,106115422945437),(1917,2176950012070290743302),(1918,869297543829495962),(1919,7504788693721075031186426613301288),(1920,8195009592078595304595239553302568),(1922,222654258888719),(1924,130304208887976),(1925,75264598230903135491145862),(1926,4362567736),(1927,8966176092743229816966),(1928,106115422871725),(1930,13651108587333000773682),(1934,1639371844329496620),(1935,576519582752784426),(1937,1010267275345448851108805279782),(1941,986394433816969373),(1944,103916399558813),(1945,1085473625686319257),(1947,3288653839),(1949,140753059315824),(1953,130304678666394),(1955,14362542169),(1957,9187564043223696793773),(1962,4722884447410435317786),(1963,1288149352677900302),(1966,1089987120515678387),(1967,136902150955161),(1968,1318502717786347765770225310580742),(1969,106115221528733),(1970,3320675157441081655311),(1976,183623811121199),(1978,134702188167317),(1979,981902378725490711),(1980,1966161),(1982,14631256091),(1984,842273747645841542),(1986,792352656434416219274722344992),(1987,8117414164280642871450),(1989,761196308224655500),(1991,1058470170803527819),(1992,6936818045460759527558),(1994,6899861494274374975636),(1995,128655343083563),(2000,74962256293718160435437736),(2002,8117436690524915581076),(2004,1085496168560468137),(2005,140750441873441),(2006,869295894427836569),(2007,16644751449),(2008,856725237389530740534217719834),(2009,16711688216),(2010,224306345467980),(2012,14362288217),(2017,127005942538286),(2020,128650578813027),(2021,1414163272303001629),(2024,842269349062525062),(2026,6789108968389319221384),(2028,1058470171944280203),(2029,6936682921528952782988),(2031,126456722931745),(2034,3408064),(2036,1080983769819512859),(2037,4722884429266077171738),(2039,1558361475654434842),(2040,846853145309220564801958363154),(2041,292766415063482400),(2042,19647221532260593261871119),(2043,129205167054990),(2044,7969822186296669536399),(2047,842273747780182166),(2048,936854835633946760),(2053,126454038577185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a00ec01d108d 0x30447a495793ea 0x256651e884691eb 0x211a46dc0c111b5) (w 0x181c59449619ade 0x21e643c884692cb 0x211a4b9c0c113d1 0x181c49a497996aa)) (q (w 0xeee30383ba926b 0x2f024c4c0c115f5 0x3047aa498b8182 0x26864e188469333) (w 0x2cfa118c6070461 0x181c58049a38c0e 0x26ae3038bf09353 0x2db24d7c6071c2d))) (q (q (w 0x192c42349b78c0e 0x26ee0608ac28c97 0x29ba4e0caa3108d 0x181c6f249c38c0e) (w 0x27367858846938f 0x211a3c7c0c10f1d 0x2fec42349299252 0x27460608fea939f)) (q (w 0x28d24ebccc1108d 0x30460449d98182 0x277e0608f1e93bb 0x26e24f0cb97108d) (w 0x3047c249b98182 0x4be060812e93cb 0x23b239fc0c10e7d 0x3046c448ed8182)))) (q (q (q (w 0x304303893893cf 0x27a60608c3a9273 0x211a3d5c0c10f55 0x181c250489b9136) (w 0xdb61b688468943 0x2caa1d5c3ab108d 0x181c5eb49ed8c0e 0x26f64de884693df)) (q (w 0x31da4facc33108d 0x22d442349f78182 0x149e2938846916b 0x92500cbc3108d) (w 0xccc42340258c0e 0xb1e30382c68667 0x211a501c0c11625 0xe244234195832a))) (q (q (w 0x5960b288468713 0xc62503c0c11599 0x30418943198182 0x28260608c5e8627) (w 0x1b32039c60700e5 0x442346cd8182 0x8be11788468003 0x211a1a9c0c106a5)) (q (w 0x181c17641138226 0x14be297884685db 0x211a4cfc0c1133d 0x52c423431d863a) (w 0x117622e88468297 0x211a07ac60701e9 0x134c42344cf899e 0xbae06082ea89a7))))) (q (q (q (q (w 0x211a20fc41f108d 0x13d442345fb8bf6 0x135626a884689eb 0x19822e2c0c10b89) (w 0x181c29046618182 0xe1e1c388468a43 0x211a265c4cb108d 0x2efc423446b88d6)) (q (w 0x1dfe3bf8846941f 0x211a215c42b108d 0x30431e4417882e 0x160606085808c7b) (w 0x211a509c6071eb9 0x131442345d18ba2 0x185630a8846898b 0x1a52263c4c7108d))) (q (q (w 0x30434246958182 0x1b0e06086c28d0b 0x211a303c6070db5 0x30438c46db9e1e) (w 0x30606087a08e33 0x211a3d0c7ed108d 0x2964423437f86fe 0x16a62d488468fdb)) (q (w 0x20020b5c16b108d 0x19ec18d4847914a 0x22960d9896a8637 0x25ae42c8fd106bd) (w 0x1bc250ac47f19b5 0x158475d46f180b2 0x391c2df4a178e0a 0x286638289911372)))) (q (q (q (w 0x20e250dc4e71059 0x76c1354a1d8ac2 0x33447f8f76943f 0x30dc0a9817c9447) (w 0x28962c88d8a82a7 0x2822514c28b0c9d 0x1ca43694a2f8516 0x36aa519cbe11463)) (q (w 0x19fc09b818d008a 0x393c32183d50f7a 0x241451980db01be 0x15721eac6ed0e72) (w 0x2474274884f0e82 0x28d64478662923b 0x191a51cc40512b1 0x10146fb4a3d88be))) (q (q (w 0x29162b4863e947f 0x1e243b182d70c59 0xbf418086b10d1e 0x3260d980c885af) (w 0xc1431586f90725 0x65c09683b88d63 0xb8c74f82e08df3 0x291e035809c8f13)) (q (w 0x97a12cc25913d1 0x3b8c34381bd04ea 0x8fc12e4a49830e 0xdce1a282b706e6) (w 0x292e2b18e750c19 0xdcc1a48903040e 0x70434587510de6 0x4d40c281310386)))))) (q (q (q (q (q (w 0xa2c12c864f05ce 0x198c34b86e711f2 0x18321b9c6d30f0a 0xadc15e8c7918fa) (w 0x8343458a490ea2 0x282449e89d1040e 0xdcc06e80d90306 0x1b4c47c86e70f0a)) (q (w 0x185a0c1c28b0cc6 0xb447ba80cb0166 0x2dc4694373895e 0xbd63d487cf05ea) (w 0x3a9c04c80610015 0x1bce6af81b880c3 0x5ec16180b10555 0x24b479d47a986ba))) (q (q (w 0x1a642b74a498892 0xfcc1d946998b0a 0x23342ac45078a0e 0x295e182839294ab) (w 0x26be01d89af0741 0x222e570888b0749 0x1f820adc15b102d 0x139c33a4a599242)) (q (w 0x3c42904a5d860a 0x297e72d86ec81e3 0x5e2537c19f1021 0xb1428c4a73834e) (w 0x6743d9451999be 0x29e64c785c294eb 0x69c02980670125 0x301c8004a8190c2)))) (q (q (q (w 0x42443080671502 0x69c07b80ff0216 0x19e01d800501e6 0xec002803701e5) (w 0x426245801c81ff 0x69c07f8b111d51 0x3fe01d800501e6 0x3fc091897b1191)) (q (w 0xec00280f3034e 0x27240dc40ff80ce 0x3fc06280fd1ec6 0x42e01d800501e6) (w 0x1734081c1030dd9 0x259c0d3809300ea 0x15c29683812002 0x5bc50587a30126))) (q (q (w 0x3f407d810b02e6 0x1407981a701fe 0x232459640fb8076 0x69c1c08b1102c6) (w 0x22ec083809281ff 0x3fc0268053034e 0x14079806701f6 0x16ac461404d8076)) (q (w 0x1946ee817680cf 0x3eb407e81071192 0x69c02686bf1622 0x13601d800501e6) (w 0x19633d8dd90371 0x188a07dc04d1cf1 0x6a477340ff9f5e 0x42e45285e6820f))))) (q (q (q (q (w 0x12440548ac508e5 0x1f41de89d914be 0x2a6319875b0082 0x1f7a0b9c51d0889) (w 0x69e0db83171c0a 0x186a0d4c2db1375 0x27fc03243819552 0x11ce33280658d7e)) (q (w 0x5ee5a2813f02f5 0x21ec1d984ab0f41 0x12ae2b486a5161e 0xbd228ecb230765) (w 0x3f2a2d5c569148a 0x284429545cd86d6 0x2cbc7c846a5880a 0x223c76d818e8d7f))) (q (q (w 0x3f643d687c08f43 0x69c21a47a383b2 0x10d62438680834f 0x15a40da8299169d) (w 0xcc0ea82a8890f 0x121e2b489d7090e 0x6323d6c54b13e1 0x37d23e0c079026e)) (q (w 0x4cc57940cf819e 0x22ee1bd8e9a914b 0x25824b3c1d104d5 0x42a7497b95a2) (w 0x22d4744888093ff 0x21441c94a0b8372 0x282c46c4a118316 0x5740b3837b06fa)))) (q (q (q (w 0xb1c404415d910a 0x15d453f861082cf 0x6344288396858f 0x187c31487608aeb) (w 0x3814005461f8c46 0x1dd2442c22d0446 0x17d412085d91d46 0x2a120c453144e)) (q (w 0x6cc17445d98906 0x398c020829285d3 0x1b9c5328bb305ce 0x169c4eb4293911e) (w 0xed46af858a9417 0x1c9c5d984bd00ea 0x7443a68741111e 0x13d46414a2781c2))) (q (q (w 0x176253fc0010766 0x176600084d7164e 0x1fd440b83051289 0x163c3ca8d791092) (w 0x194c29247958d4e 0x1d940ef87950c9a 0xf3422e84df0d4e 0x15a40008005164e)) (q (w 0x203c29c8a9c88bb 0x11ac34045258c86 0x11ae2b480090906 0xaa61548c59090d) (w 0xaa443781b516fd 0xeb464a84290456 0x15a4450847714fe 0xaa622e846b0016))))))) (q (q (q (q (q (q (w 0x13d453f847709ad 0x3e3c15444778002 0x15a42ee800b0852 0xaa622e846b08ee) (w 0x21bc0dc8d3d090d 0x10da214c569131a 0x1bc403f82611146 0x6ec14482d1010e)) (q (w 0x6d414c8dad0bfa 0x1774154803b0852 0x10bc02783890fc2 0x8ac112822d0eba) (w 0x11ac005805900ba 0x325410283b108ba 0x6e202cc56908ee 0x1762b48a711212))) (q (q (w 0x26340dc8d411415 0x1cd43fd40878ad2 0x56c162807f140a 0x17f43108cdf0b2a) (w 0x117c04389c10bf2 0x17463788a10986 0xe242e487e1085e 0x10241158225045a)) (q (w 0x11740048981009e 0x15a423b8c95040a 0x120c30a404f80b2 0x164027800b0bb2) (w 0x1f3a027c45d0002 0x13c45388d31236 0x15a422e8477192a 0x198c03f898a809f)))) (q (q (q (w 0xee40238ee280b3 0x189c31488e080bb 0x69400f8b9a810f 0x3324135895303ce) (w 0x1d6c0548075024a 0x22c41280e10c66 0x1fd428480010366 0x6e43798bd8803f)) (q (w 0x19943f68bb300ea 0x14243fa8663111e 0x7c000808b104a 0x139c336401f89be) (w 0xa66274855c844b 0x241410282c90fe1 0xdac09586ed1276 0x102677187bc8553))) (q (q (w 0x241422784298f82 0x10be376880f0c86 0x11ae67989811041 0x15443de83d70e31) (w 0x1a0c22783c488ef 0x3742218447078b 0x121e37686330e36 0x241409b81331766)) (q (w 0x38fc74c44c38dda 0x2ecc03a8ff68aa3 0xb8c478818a8b93 0x17f663d8b088bb3) (w 0x117401483cd0ec9 0x3dc438d8ec08053 0xdf411189b688bb 0x15a402d8c7e8c2b))))) (q (q (q (q (w 0x281a02dc22d1216 0x1fc2116c811108e 0xa1c11c81f1159e 0x24ec116839b120a) (w 0x2004376875b1162 0x20440d088470faa 0x8b62a68a148343 0xa1e3d5843d101d)) (q (w 0xbb462180391689 0x1a2a176c06b034a 0x294c1738e75038e 0x38431941c781c2) (w 0x682310c07f0737 0x39c4d341a1992e 0x194e06689208c9b 0x112c1de8b0b10f9))) (q (q (w 0x1a3435e8fb50392 0x4d403e82870d16 0x1c6c490875b0c66 0xd941a446818dda) (w 0x99c6ad83a08d4f 0x1bb438d81728de3 0x1d7610289d082e7 0x1e5652b88511765)) (q (w 0x135a3d5c07f13d1 0x5744d0484781ce 0x214633d881682bb 0x1323bfc54d0efd) (w 0x3bc2fd404d8012 0xe9e33c83a68bf7 0x19a084c109198d 0xec40d40678cee)))) (q (q (q (w 0x2be33280ae9037 0x1852451c19d1239 0x15344de4615836e 0x4be0cc812e91c3) (w 0xe54478c34504b9 0x1bfc47c818d1217 0x246e7608663120a 0xb9a48ec45f14bd)) (q (w 0xaa43ed498d851a 0x2cc24dec03b102e 0x1ca4227844b1802 0x554369864309f6) (w 0x20942868fb9137a 0xbb40dc49bd8a9a 0x18c07280b1054a 0x3a741ac800b1522))) (q (q (w 0x22c44c8453108a 0x138439d40638646 0x21f44338b0b09ca 0x1b043a0870511a2) (w 0x3d1c06a89d885db 0x1f6c17680630f8a 0xec40b850d0552 0x18e19f854d104a)) (q (w 0x63c393843d0979 0x3544248add05be 0x276452442a98892 0x199422988450552) (w 0x3d1c01d8817033e 0xb7e41287c501aa 0x1d344478287031d 0x3d1c06a82df10ce)))))) (q (q (q (q (q (w 0x205c0cf88250f8a 0x3340c742df8076 0x20e46d08062887b 0x2c057846280c7) (w 0x22c191889912ba 0x15340318824815f 0x342c01d8817033e 0x22c19180af100e)) (q (w 0x140c59c850680c7 0x9e41458631108a 0x3d8413582e7046e 0x3fcc17d83011e6e) (w 0x201c55f88170dc2 0x18cc03e807900ea 0x1b9c41287f501c2 0x3d1c14340af8cc6))) (q (q (w 0x1fd40708633015e 0x2be2a68665104a 0xb9c40b83010d01 0x1b9c0988abf14a6) (w 0x198c3ad8f470516 0x2bc41c89d90152 0x1fd4070850d0a12 0x2be403854d104a)) (q (w 0x1f8404585451241 0x20943fa80e1015e 0x27ec42240af8a9a 0x228c5bb870f0892) (w 0x22c3e28f47033a 0x20943fa80e10fc2 0xa4c34c81b8897b 0xed41df874d144e)))) (q (q (q (w 0x29247a5877d0532 0x3843328845125a 0x19c42b88509067e 0xed43be42938a12) (w 0x12344968a490b16 0x19942b882930376 0x276441c42938a12 0x3843e28f470526)) (q (w 0x3844ec4293904a 0x8a44f98882891b 0xfe453c45038c7e 0x1e403e839d0376) (w 0x158442b876700ea 0x210436c863314be 0x137c00f856d0a06 0x244c41c8da1091a))) (q (q (w 0x7e3fa80e10a12 0x2bd432e851f1751 0x49403a89770372 0x2f6c332875b0c66) (w 0x142441280e10cca 0x12363fa84bd0526 0x203a281cae71089 0x123426f86711492)) (q (w 0x1424149801f0ae2 0x14343fa80af097a 0x7e2a688250cca 0x153400f806305bd) (w 0x18e1548844803f 0x1f1406a88a316ee 0x209433287e10116 0x1e82057c19f1f5e))))) (q (q (q (q (w 0xa646d0874d03b6 0xec40b819f0efa 0x114c031429381aa 0x209433287c50526) (w 0x18e01d8817033e 0x153400f8faf0ce1 0xa4e01d8817033e 0x378c628824d195d)) (q (w 0xbec4de82f3100e 0x21140cf88490cca 0x18c71e88390526 0xec40b80af1f5e) (w 0x1a7214cc54d003e 0xa6444c880701ca 0x163c31182fb137a 0x1e4433684490c06))) (q (q (w 0x67c42486650e82 0xec40b80af00c6 0xa4c422801f1f5e 0xa66360854d1072) (w 0xaa607280e91b91 0x113c15e823f0ec1 0x1b244a28f0d1376 0xbec16fc19f09f6)) (q (w 0x15c40ed82a918d6 0x2bc03182930532 0x2124412803b102e 0x18e2a6801f1f5e) (w 0x1fd418282df1049 0x7c7d78849015f 0x17ac2b8854d00c6 0x395c65589708527)))) (q (q (q (w 0x112430087e70356 0x19942398d83101e 0x1e640dd83dc8533 0x2bfc2c7862310e6) (w 0x674184880f0892 0xa4c40b82990f8a 0x7c7d78849104a 0xa4e03187f50a9a)) (q (w 0x1fc3e28a350d89 0x205a14cc7e10116 0x67c6c187c514d6 0x2112154c665033a) (w 0xa6414983098ce2 0x1fd42a6801f1f5e 0x180a149c2a900c6 0x1f8403a826b035e))) (q (q (w 0x1d6442286dd1766 0x1cac2248453111e 0x368434986370e5e 0x38415482931072) (w 0x21247d780630fea 0x19942a68825003e 0x6be23f852a80c7 0x360a149c52f05e9)) (q (w 0x14c574800b027e 0x15bc640429980c6 0x11fc14c88d287bb 0x2c01883e88533) (w 0x360c5a2813f12b2 0x234c3bf89d310c2 0x1f140c9847f0532 0x24a09fc001033a)))))))) (q (q (q (q (q (q (q (w 0x64c6c1803100da 0x2c4e583b30533 0x40ce87c50856 0xa2405d861a87d3) (w 0x74061818114e6 0x360c0cf881700da 0x274c26b83b30a02 0x64c1f484738906)) (q (w 0x40ce87c50856 0x64c23943e9827e 0x40ce87c50856 0x19ac3bc824088e7) (w 0xa441c8db30d82 0x1fd442281030b72 0x67c40b803b020e 0x140420a8d831092))) (q (q (w 0x26b400d84df10c2 0xfa403a84730016 0x40ce87c5027e 0x30dc24584dc827f) (w 0x201c46383b5147e 0x1c7c0c184450a66 0x1fc1d8819308a6 0x1b40cc870511a2)) (q (w 0x17743004183833e 0x1112120c4590cf6 0x114c0c183e99636 0x67c40b8241108a) (w 0x234403f8d830552 0x1d7413441838e0a 0x11144038075030a 0x30da239c3b50c0e)))) (q (q (q (w 0x24c00580371622 0x67c40b81930532 0x360c036819d0f8a 0x30c05e8a728533) (w 0x14cc14c80830016 0x137426d84df0e3e 0xaa40c187e108e6 0x1c14468845300da)) (q (w 0x67c40b8241108a 0x4fc6c1819d0f8a 0xd943ce88c68307 0x9060618c3714e6) (w 0x150c2198bff0129 0x20c0058241085a 0xec3fa806d00ea 0x25640b86630d2e))) (q (q (w 0x64c04c842d0531 0x2112120cd8300da 0xf740838839099a 0x2543f080850036) (w 0x1f146c181930482 0x1b4c3ab8841033a 0x1fd40c1870511a2 0x21240cf88170076)) (q (w 0xb444e3401b827e 0xcbc26b865d023a 0x1f1400d85010cf2 0xaa40cf819d102e) (w 0x2a00dc13f0326 0x31c05983b30792 0x844a5800a810b 0x214691811b0766))))) (q (q (q (q (w 0x360c15484db09ae 0x1f1400d88610326 0x8f4653401b833a 0x861fd8dc10b7a) (w 0x19dc333801f13fd 0x362c3ac8704803f 0x25609283b8810b 0x41e403865306da)) (q (w 0x1f8208dc365140d 0x86c4714107820e 0x201c432856b020e 0x3343d08662827f) (w 0x15ac15181db11fe 0x60c08d81648307 0xbec01d8817027e 0x278208dc80710ca))) (q (q (w 0x205c5038365012a 0x27fa09fc2fb0076 0x4fc403416580c6 0x264c03a88ce827f) (w 0x300c67a8365024a 0x4fc3f0822906b6 0xbec40382a30076 0x3fdc599411b8236)) (q (w 0x1bdc427818d00ea 0x26841b281250726 0xec40b82231196 0x60e17d8a06827f) (w 0x199a083c33f020d 0xeac179416582ca 0x185a11ec2a31102 0x3fdc2b583eb1fde)))) (q (q (q (w 0x14c351882f124e 0x494005818b08c6 0x3344e789a1199a 0xa8c44082f31c3e) (w 0xfac7f7418b820e 0x44708c5d105e 0x194447f882503b2 0x1bdc06680d50e66)) (q (w 0xd9409283931422 0x86c09f835b1342 0xc8c19081b90f8a 0x62c17d811b062e) (w 0xec40b82a3067e 0x1afa000c547020e 0xdbc40387db027a 0xd9401d881706d2))) (q (q (w 0xef45ac8f6481ab 0x261c13641079232 0x46e1158eb30abe 0xd9c09fcee30d0d) (w 0x11c1a5418b9002 0xb643ad422b8692 0x1e433f42419162 0x19ec032426d8f7a)) (q (w 0xa662b488a080cb 0xb661988b610245 0x26621e4c4530d29 0x61c0c28be10aa6) (w 0x10b62e98a1687bb 0x35a219c3bd11b9 0x198a06bc7bf1d6a 0x38643f744738dce)))))) (q (q (q (q (q (w 0xadc1ef81f4891b 0x1d041ca839715ce 0x15cc30641f58dee 0xa1417e82e10f12) (w 0xfcc5ae8a7a856f 0x167c1dd8ba0897b 0x11ac2bf89168777 0xfcc5ae8924899b)) (q (w 0x141c16584bc8a0f 0x147e3558c6a8a0f 0x15164ca88bf14ad 0x23343e08a2d0811) (w 0x378c1cf4409920a 0x238c0ed821b044e 0x1c34200868c8aa7 0x24bc28d800f08da))) (q (q (w 0x4b44ee875b12e6 0x1d6a200c6ed0e72 0x19840678633114a 0x11b637689050f82) (w 0x132674c84c914a1 0x112c221841910f9 0x19fa2b9c6ed0e36 0x18cc3ad807d0266)) (q (w 0x1bb448287c1019e 0x26242c5c661121a 0x13cc27786c10e82 0x14d4227858a89df) (w 0x262427786430aba 0x13be3608741112e 0x311c232c07d08c9 0x11940c6455d825a)))) (q (q (q (w 0xc2c159839288cb 0x1f7c264428f851e 0x27fc33281db18d6 0x1f1404583230a9a) (w 0xf0422342b389de 0x1f5c250430b80fa 0x230c28086fb09b2 0x22c07683231132)) (q (w 0x27fc33282b30f8a 0x129a159c4ef0a9a 0x9a475882c5069e 0x47c04481a50752) (w 0x122c00584a3023a 0x226422f87d70c22 0x2c20682ac823f 0xf8c05889410586))) (q (q (w 0x47c26c83d1075e 0x27fc6eb88990502 0x1c4076808b0a9a 0x2bb454e8444823f) (w 0x180c1648eb3055b 0x19940dc800b043a 0xd3e1da86ed0e36 0x313410d88db102d)) (q (w 0xd3e18a834e8753 0x199430182c90559 0xf8e1da86ed0e36 0x91c3018c930559) (w 0x6e4207803307c6 0xf841f3834f0012 0x199437d83d1075a 0x1bb438d856d0116))))) (q (q (q (q (w 0x9aa156c3b5062a 0xab40ec834f804e 0x26cc30842ad8116 0xa0424d821b11b6) (w 0xec66e85210372 0x15b403880ed0116 0x1b0437b854d13fe 0xea21f0c6d30f0a)) (q (w 0x1fda1d4c2fb0076 0x8521f1c80b0272 0x1ffc402860b0c4e 0x1f0409c87fd094e) (w 0x1b4c3c286ed120a 0x20a41a18f14842b 0x281c10a88270ff6 0x15cc0c680a107c6))) (q (q (w 0x1e1437689050c66 0x3f6c28c42158da6 0x2c05e80b3105e 0xb2419c8247043a) (w 0x1ce4129821500ea 0x6e411b845f0dda 0x85601d808b13fe 0xcc10f8eb31851)) (q (w 0xf841d481b9042a 0xc5415684d908be 0x1a5c3c2811f05f6 0x1b0433186d30dee) (w 0xacc2a689ff0ada 0x47e03880ed0116 0x56c06180bb1fb5 0x238c2a982471006)))) (q (q (q (w 0x15344ff8a0706ca 0xbec0ed87430076 0x1c447f81b918d6 0x47c04580ed0a3e) (w 0x45c2a4800a8177 0x2740878ea70102 0x337c0d2806b0132 0x47e0dc85330116)) (q (w 0xb04161811519bd 0x47c4f18d69052a 0x203c32184490a66 0x3b403880bb09be) (w 0x13bc3e240718a9a 0x7b4361407180e2 0x180c140858f05c2 0x295c337836506ba))) (q (q (w 0x1b9c36086f7060a 0x119205dc4490cc6 0x1ef208ac75b0852 0x110c00983d70cfe) (w 0x1f0409985130882 0x241438d8897023f 0x85643e880f0dda 0xad42b18d970af1)) (q (w 0xf5c1ef84410a1e 0x225c3de8477145a 0x1a3433f87530f1a 0x37406c807500f2) (w 0x22c10a875b031a 0x15344ff84ef0f8a 0x1c6c48286c10e82 0x1b4c3c287570dda))))))) (q (q (q (q (q (q (w 0x1fd4407887d092e 0x1f4071421580e2 0x8763e088ab13fa 0xfaa10fc0710fe9) (w 0x63440084c3117a 0x12e416485710d9a 0x6cc124824d136e 0x24140458665036e)) (q (w 0x3ab40dc42378dda 0x8a40c5424d8cca 0x19bc3d08319047e 0x744408820514ae) (w 0x6e40f58523187e 0x1124045824d1086 0x62e36086f70cc6 0x21c36786b9056d))) (q (q (w 0x8fc5d2827d0d86 0x204419a8a570cde 0x210c0dc81eb0a46 0x1b0437b808b04a6) (w 0x1b4c3c286630dce 0x1f6405d87ca810f 0x34040058fd50f92 0x180c10081ff0a46)) (q (w 0x63409284490cca 0x15406689dd0d9a 0x1bcc18988fd00ea 0x112c22486650c06) (w 0x21c0dc86ed120a 0x112c227808b0316 0x174c37689050f82 0x179a02ac453046e)))) (q (q (q (w 0x15344ff856d08d6 0x21e0458665036a 0x13640d2845f0a31 0x39ea0c5c54d0522) (w 0x21c0c580eb1c92 0x16d44af83e507e2 0x21e04581b50cca 0x244403a81a500c1)) (q (w 0x22c06680e70c66 0x85422484ef0f8a 0x1820c5c6ed120a 0x1860d2800b0102) (w 0x350c430847909b1 0x26411a8d8d00da 0x1f7403a82c904d6 0x24140d280610012))) (q (q (w 0x199430180871bc2 0x114c11b80550892 0x87c3768739042a 0x13bc03887c50116) (w 0x1860c5854d13fe 0x146c10289d119a5 0xb1421b843b0592 0x2663768739120a)) (q (w 0x27fc10f821500c2 0x22ec3e940618a9a 0x634243812507f6 0x1bb448287c113ba) (w 0x13b432141ff813e 0x9b411ac90d0403 0x19fc10289b9107e 0x27c0ff807d0592))))) (q (q (q (q (w 0x1842668cef0016 0x180c04385711bc2 0x113c224808b0cca 0x24143e087390896) (w 0x114c11b85d30dda 0x1f1410a821f00aa 0x27fc03884b109de 0x3de410a40558a9a)) (q (w 0x227c2ae405580aa 0x13b448640618faa 0x24143e08ee3085e 0x80438640878dda) (w 0x1f4099868d04da 0x210c04386330eb6 0x1f04225844f08a6 0x15430086ed120a))) (q (q (w 0x87c10a84490cca 0x62c41a809880ab 0x3c24194890705a2 0x27ec47e850113e6) (w 0x13bc03887c50116 0x112430080550c06 0x8544ff821f0cca 0x58446c40998a9a)) (q (w 0x264235884082c3 0x15b447e82051432 0x180430189fb0ba6 0x854224808b0cca) (w 0x13bc03887c500aa 0x6e204cc54d13fe 0x30c45d8d571f2a 0x33bc0b0800b01ce)))) (q (q (q (w 0x22c0d28ea70a02 0x2414227811482c3 0x3fa208ac6ed0e72 0x264030811502c2) (w 0x112427787c500aa 0x241410a844f08a6 0x27fc10f86ed0e72 0x286441440558a9a)) (q (w 0x15b447e846b040a 0x1f9c40540618ba6 0x3d0c12689750176 0x27ec41686650c02) (w 0x3a4416440998892 0x264092818d0876 0x112c03084cd1052 0x1c144c886ed120a))) (q (q (w 0x112430085d30c06 0xb22030ca9d0cca 0x24140c689d1040a 0x7b45d240998dda) (w 0x19bc36a836706d2 0x3140cd40bb94ae 0x92457a826b1ab2 0x27ec47e81e71e12)) (q (w 0x3a9c416850113e6 0x1940d2880b0176 0x1fec14580991c82 0x2a74300860300c2) (w 0x198c37b86e700aa 0x1124229821f0d82 0x1f140458253042a 0x27fc33284ef00e2)))))) (q (q (q (q (q (w 0xee43f040558a9a 0x77c1e6858c80c3 0x1c64c5866280cb 0x31e202ac2a900a9) (w 0x17e430d408b88e6 0xcec7b14099853e 0xafc30d41158076 0x8344be41618596)) (q (w 0x23cc49d418b840e 0x66e33186970696 0x1f820f3c569169d 0x27a404080dd0336) (w 0x20bc03a81390036 0x24c2128b95100e 0x5bc08784ff10c2 0x4640b18121059a))) (q (q (w 0x1dac1b2810101f6 0x7ac4e480370656 0xec3fa85f100aa 0x22dc1d9401b8326) (w 0x3f4049809b00da 0x1540a780c7021a 0x4444d640fd8742 0x154035800b0302)) (q (w 0x43e00d8b108203 0xe84192801b0371 0x58e2f88193021e 0x272c5cd8b450201) (w 0x5be02a800b0062 0x2d1408688b70139 0x1340a1817d02ee 0x1540b1806b02de)))) (q (q (q (w 0x64c08783a10be2 0x5ec27f8d24821b 0x43c08680e70186 0x135a086c1930be2) (w 0x3f6c62180bd022e 0x30c0dc806b02a6 0x2602a800901ce 0x15426b849f0211)) (q (w 0x213465040c3829e 0x53c0618861022e 0x16b47c381b88187 0x44426b810901fa) (w 0x2402a80c3018e 0x2407d83a1064a 0x64c2f883a1064a 0x6c588810d0036))) (q (q (w 0xc42308b9a8013 0x1544d782210016 0x7408040c386f2 0x30c00580311736) (w 0x5bc1bc886914d2 0x6e403588690496 0x245348379064a 0x1f6c00d81930be2)) (q (w 0x2d1451c40098332 0x76430877e8037 0x1dfc23f8b9310c1 0x24738406b80aa) (w 0x30e02a84dc8013 0x28a2063c055160d 0x9943f040fb819a 0x39e07382b081fb))))) (q (q (q (q (w 0xc8c4d487131005 0x40602a80ed018e 0x293a084c27700e1 0x2cec4b9410d8656) (w 0x27da087c0550eb6 0x2624043411188be 0x45e3608741096a 0x302a0a7c68d1f69)) (q (w 0x365c173415380fa 0x1dfa0b7c07502c7 0x4cc3ad4177819a 0x11c02489de82f7) (w 0x60607082e682fb 0x2c320cdc28b05cd 0x153a0ffc0db096e 0x3c443f0405580aa))) (q (q (w 0x83610d87e08403 0x18ca10acbe50fc1 0xda41ca421b850e 0x8de2f287e0843f) (w 0x1f82124c5c90fc1 0x3fdc3f0424b91b6 0x25ec1be8960849b 0x9b6436855884cb)) (q (w 0x360213eca450fc1 0x2802143cc3507aa 0x3df43ad429188f6 0xa7e4f287e0852b) (w 0xba202ac06300a9 0x12421940638076 0x2cc41ce8079031a 0x1ca44688b0b089e)))) (q (q (q (w 0x190c40780df111e 0x276433186d30e0a 0x3843fa42a9877a 0xace34586bc855b) (w 0xe3c0fe41c98392 0xca437e41fd9c5a 0xb063b88fa0856f 0x2c5a0cdc0e10335)) (q (w 0x35fc22983bd1616 0x138427281e48587 0x212c1de8d7f08a6 0xb1606f868c83cb) (w 0x1c0a164c6711065 0x2d641ff8c9b00fa 0x212c22982c31616 0x203a161cd7f077a))) (q (q (w 0x139c33442d188ae 0xc4e5328fb085d3 0x20dc41f84530e7d 0x1d6a18cc82d1086) (w 0xa9447f432581c2 0x86a152c00b0e8a 0x2a441b432989ce 0xba219cc21b09ce)) (q (w 0x3ed2174cfdf077a 0xce20ffc71b03fe 0x10ec28d433981c2 0x1d450f433b90fa) (w 0xe3e3768905031a 0x20bc1c78139100d 0x1f8c5168086872b 0x1bb44668989100a))))))))) (q (q (q (q (q (q (q (q (w 0x2ee14580ba8753 0xcec42484090fe9 0x1bb4482818d0eb6 0x3f944938f7d0677) (w 0x5c46e4395872a 0xd9c35881ca87ab 0x303435d85990c4e 0x19fc34187630e1a)) (q (w 0xf7e13980150d1a 0x1a2c20180171cbd 0x9841a38f010e0e 0x13c3a7885e87c3) (w 0x33fc1e743e38ad2 0x342c6aa8b2307c6 0x3d5a1f1c56903b6 0x24141ca87e100fe))) (q (q (w 0xe564178e710dda 0x334070804f1049 0x99c1f182a487cb 0x76c6858d591bc2) (w 0xc405c80f6854b 0x1f82091c123023a 0xee21f8c3b9071e 0x13c4217440d8272)) (q (w 0x1ce419d4117822e 0x12d219dc1390dda 0x7d42fa4117822e 0xf7c1f041f588a6) (w 0x1bb438d81350262 0x9cc33188f90c66 0x28b42b983b904de 0x147c0f581b887c3)))) (q (q (q (w 0x3541b380cd174a 0x2c1cb83930f42 0x306c7588dc705f6 0x17ac12981db1a16) (w 0x1d041f040d58dfe 0x23e437f890b0d82 0xfc41c9c07f0cc6 0x201c42480d50fc2)) (q (w 0x15c43318fe51306 0x17ac2dc83950a1a 0xf8633787f481ab 0x1e2210bcca5042d) (w 0x103e35e8f0112de 0xee47f289830725 0x34543528bac8727 0x3bac039442580aa))) (q (q (w 0x2d1421281250aea 0x33441287db0bfa 0x38b452985cd0376 0x1bdc0a886e90daa) (w 0x154182828b072e 0x2e940f6808a884b 0xc142f5836906ce 0x8e4345840e8117)) (q (w 0x38b41a4801503da 0x1bdc0a886e90daa 0x4d4098808b14ae 0xc1414585b90ae2) (w 0x1cc03c82168117 0x1b7c48286eb031a 0x2e940f68c790dca 0xda41b380d901ba))))) (q (q (q (q (w 0x109404585450bb2 0xa2c3f085eb0b72 0x14341c987f5060a 0x35440388490b72) (w 0x1ce2b883950bd6 0x1712045c77903e9 0x1546b240d588a6 0x323a039c07302a3)) (q (w 0x9cc13782df1d8a 0x86c1dc891b01be 0x1f840fac4e700fe 0x201c2b8884907c6) (w 0xe5425588250bd6 0xca442443e380e6 0x20941f182ad0653 0x1ce03983950956))) (q (q (w 0x7d6273867103e9 0x1ce02a80731ac9 0x18cc13c827b1fe9 0x87c04543e39fe6) (w 0x1fc084421f8dee 0x1ce0398816881f 0x191423d841f0531 0x1ca14cc0550ad2)) (q (w 0xf2c4b14073833e 0x1ce0398816883f 0x342c3f0807f1569 0x1bb4503890505f6) (w 0x26543fa442582b6 0x281c34b8b350256 0x10a6403815b0cc6 0x23b44244425884a)))) (q (q (q (w 0x2bc441286c10e82 0x1f8221bc0730ade 0x10dc0f1443b9aaa 0x14cc1ca8425168a) (w 0x13444a84425833e 0x1b2c092852b086f 0x1542b7838f1aaa 0x5415981ca871f)) (q (w 0x4d409888ad03da 0xfc403f8921130a 0x23e416a85710726 0xe3c3f040158cc6) (w 0x17ac2868849002a 0xace0398395084a 0xbec6aa8a5b079d 0x212400a80ff0fc2))) (q (q (w 0x1e441598a770b1e 0x15bc2f5850d0d82 0x561ca8073100e 0xeb41d78af10ed1) (w 0x1cc2b78395002a 0x1fd200ac055084a 0x2ec3fa42b394ae 0x4d409883de8177)) (q (w 0x24844c283b90ae6 0x1bdc51680bb00fe 0x1b4c34886c10e82 0x201c1f0866311f2) (w 0x17ac2b888411092 0x97200ac073002a 0x1fc13b821f10c6 0x1f8440288430c6a)))))) (q (q (q (q (q (w 0x35606a88008177 0x9dc41d83df1309 0x246c2b981350262 0x1fc1f88921145a) (w 0x1d0433188f90ae2 0x1f8405d80d50d82 0x1cc2b785710582 0xee43c440bb802a)) (q (w 0x7b434386b91d8a 0x31e41b4836701ba 0x12343378a570dc2 0x1b0437b87ef066a) (w 0x2c2a06ac6d30d22 0x1cea160c42316e6 0x125c160842902aa 0x14345168d7f0ce2))) (q (q (w 0x1de43a0856f072a 0x354376871b0d82 0x2124403857100e6 0x205c0cf80150176) (w 0x76c2a8800a802b 0xdac120878e8177 0x35636086f70256 0x3b4005814311a5)) (q (w 0x347c0b0833d0bf6 0x11fc5648d0b0cce 0x1a6c005416180aa 0xb0602a87a70483) (w 0x33426f826d0db9 0x15042a189d310f2 0x2b241608533168a 0x1eba136c05508fe)))) (q (q (q (w 0x4ac18888d301da 0x56c1f88a07024a 0x201c4248015072a 0x58413687e081db) (w 0x541ca807301da 0xa940fa87e080e7 0x209440380150ae2 0x199a039c84900e6)) (q (w 0x67c03940ed80aa 0x137c3b0894480e7 0xd9c466877f145a 0x3c3461a823f019a) (w 0x1fd418283e10dc2 0x1cc2b880ae82b7 0x2be424882509ce 0x5da0b0c8d31049))) (q (q (w 0xc1433a86e109be 0x1fd20adc7f502b6 0x56c41280af14ba 0x541ca8571100e) (w 0x560cf80731092 0x1543ad812513cd 0x18cc0a9875a80e7 0x54e1a382e6815f)) (q (w 0x200200ac015102d 0x3bb4485415b881e 0x263c3f04177831a 0x1b3432089d100ea) (w 0x198c34b828b0272 0x9b676f87e083eb 0x2242152c7a501c5 0x19c46bf8a2d09da))))) (q (q (q (q (w 0x1b2c13542c188a6 0xdae19d882e867b 0x15404886cb1835 0x5dc21982a4871f) (w 0x1fc1fa81350262 0x1f8451b89210772 0x1bb4482856d071e 0x20e400282d511f2)) (q (w 0x1bdc3318091001a 0x5de42480550d82 0xda40f681c31749 0xa2c52b86d506ce) (w 0x21241f088390fea 0x1bdc2f5880702ee 0x5436986910d82 0x1d043bc82c082ef))) (q (q (w 0x20e442488450d82 0x5de0bb80150b72 0x246c3b7826f0bb5 0x106c1dc807f1d8a) (w 0x1f847cb8d3513be 0x17ac048800d071e 0x1d9c41c88410ac2 0x11ba006c0551fca)) (q (w 0x125434781f50e4a 0xd9c1b481bb01b2 0x193c52986110c1a 0xc1452b8c791762) (w 0x1e1400687f50516 0x1b4c37f86e70eae 0x212442086630ac2 0x540bb88071072)))) (q (q (q (w 0x3ebc0638ed8801b 0x1e2a063c67109be 0x184433a80ff019a 0x1fd414583050c9e) (w 0x36cc53383b5018e 0x212442088450ac2 0x1d5c36087911072 0x201c00686d30f0a)) (q (w 0x277a006c177002a 0x18b41a085bf1e3a 0xda434787750f1a 0x31e369878506ce) (w 0x31c0f981ed0109 0x31e2b08a071376 0x3044276870b0ee5 0x21f432183c307b6))) (q (q (w 0x36006881682ef 0x47e229811f1afd 0x15ac32681130015 0x190c3238ed9045e) (w 0x6bc4ed85330a82 0x2cc2089c05508fe 0x23b4299852b08be 0x49408988251f5e)) (q (w 0x1bb439686c10e82 0x4ac3ed80551072 0x347be88071092 0x3840b04113802a) (w 0x9e47b04161819a 0x7b67f9807904f6 0x1c8a0fac0550679 0x1b2c66e8281131e))))))) (q (q (q (q (q (q (w 0x1fd2117c0550122 0x8bc03042a594ca 0x11240d28e9680c3 0x1844128557044a) (w 0x1d4048812f0fb6 0x1b043a0882f0d9a 0x201c02a86ed120a 0x1860898849002a)) (q (w 0x1843fa8117105d 0x902030c8071092 0x7d4599411780aa 0x24140c680751092) (w 0x2182097c1130dda 0x1dfc4e9856b0036 0x20943e2847f05ea 0x35407080d30fb6))) (q (q (w 0x1d6c06688070fea 0x44c0068015025e 0xf22006c05500c2 0x186421801b80aa) (w 0x35fc26f85330329 0x20c3f0411395ce 0xc1c34482e28107 0x18cc0538f64825f)) (q (w 0x3440b40a78c9e 0x7d653e8ee2801b 0x8962ea841d0bdd 0x1c32117c19f0019) (w 0x1a343774225844a 0x21d425f80790156 0x2ae39689050322 0x25342548bcb0405)))) (q (q (q (w 0x6e401a831f03a6 0x11240188a470b12 0x61c3fa8c9b14c6 0x2764334871b019a) (w 0x32a440681930dda 0x32fc412881509ce 0x165401ac0550012 0x36006822f002a)) (q (w 0x4945d3808f02fd 0x12bc3ad86090706 0x249453d80cd0596 0x241427c893509ae) (w 0x1db407a87310dda 0x5602a800d0cee 0x182c047c467105d 0x1b4c3c28a7b0c4a))) (q (q (w 0x3d426f880e81eb 0x544128e550abe 0x342cf89fb0892 0x2a3c5368a20802b) (w 0x5ac2b4848909ea 0x27ec00640f58cee 0xb5438b824e82d7 0x116c34f84f91136)) (q (w 0x5407a816b0e62 0x562b8800d0b3e 0x5ae366800f03d9 0x5fe39e85730a7d) (w 0xfc20c3c27b072d 0x5ac3ad41919efa 0x201c41787f51efa 0x5600a8191108a))))) (q (q (q (q (w 0x3bba0b5c301030d 0xc5c14b418780fa 0x74e02a8a428323 0x3bc158422f801a) (w 0x13dc1e983d081df 0x33400786b709b6 0x24bc3e084df0a6a 0x203c43e84b50d9a)) (q (w 0x21143768453120a 0x4e4258863b01e2 0x201c20687e100aa 0x906117800d002a) (w 0x2ae43468fb517c5 0x14d4022800f01b6 0x141425a86cd125e 0x1cb44038139024e))) (q (q (w 0x90441286ed0e72 0x209427282c2808b 0x116022882e8483 0x3afc1da811b0015) (w 0x33403a84df09b6 0x12d436686710eae 0x15442288390da6 0x10343f0411b81de)) (q (w 0x7fc338411b8236 0x211422986ed096a 0x49e41281270a6e 0x8bc00a88070236) (w 0x1adc10e4015808a 0x12d43388685120a 0x14dc03c807d0dda 0x2114229889d1562)))) (q (q (q (w 0xb54258813907d6 0x544038127100e 0x211200ac82f045e 0x3c3fa804583da) (w 0x46e40384b50d9a 0x3347bb81ed153d 0xf8c06e84df0e36 0x1fa4415880f0dda)) (q (w 0x8bc403811b153a 0x382a00ac055002a 0x271c26b411b83be 0x1541f984bd16ba) (w 0x7fe56a852c824f 0x199c32a81fb0175 0x1e0205dc05501e2 0x1fc13b85f51316))) (q (q (w 0x1f840ed80ba83f7 0x163c495845303f6 0x1d434a40bb801a 0x76c49b8a1f086e) (w 0x125c388421d80aa 0x156c1eb84190806 0xfc7b8844310ce 0x262c005871d0e9a)) (q (w 0x1fc13b801b0902 0x3de4422821d0fc2 0x8bc28680bb0236 0x10f205dc0150b72) (w 0x137c38e84d7111e 0x1542298ba3088a 0xed421b892b1db6 0x342b781db1aaa)))))) (q (q (q (q (q (w 0x876495800c8237 0x1f8410e845303f5 0x46e05d858f0236 0x1c747b883b50b09) (w 0x211422982771316 0x15bc46087e100fe 0x2ee11780bb0236 0xd0c045827b1dfd)) (q (w 0x2114526836706d2 0x201c2b8863b0b72 0x1e1436086f7045e 0x22e00683f10da6) (w 0x21041fc84230b81 0x138427283450e76 0x21143388a4d1afe 0x1b043a086f70a1a))) (q (q (w 0x22c41283f10256 0x5405d8fe50ece 0x21e2045c22f100e 0x2ee1d683af09fa) (w 0x1d403f8a1f0fc1 0x11fc0e988450036 0x11ec293411b801a 0x2c8c01583b31a7e)) (q (w 0x2c0ef89d70eca 0xcc202840b09ea 0x15a4538894f1212 0x3b432a8d0a8067) (w 0x24dc1a783ce83bf 0x90a0efc1db03be 0x21120a1c0550286 0x1f840fdc07f0212)))) (q (q (q (w 0x340e981df043b 0x77e00a808b0236 0x211422989231afd 0x90e0ed85331db6) (w 0x387c47f8323176d 0x27c424286190016 0x24dc1da83cb0486 0x1542d283ad1182)) (q (w 0xcc0e981df043a 0x54045811b001a 0x15423a8a8c8067 0x46e27e83a48117) (w 0x1a320efcfb50551 0x1d6c03e8bbb0f6a 0x2c744ea80cf031e 0x3f6427987ff094e))) (q (q (w 0x40400587b3007e 0x21f42b686ad01e2 0x24140ac880f09be 0x90436987850dda) (w 0x1d0438d872d0ece 0x1bb47f287e1092e 0x56c43e880f0d82 0x343fe880102b2)) (q (w 0x166c11240cf8a1a 0x1e942798831175e 0x40400587bb1fb2 0x9ec13c87e101e2) (w 0x103c6bf84df092e 0x18ec41982c9043e 0x1d0437b86ad0ada 0x19c20adc6c10ef2))))) (q (q (q (q (w 0x334422845307d2 0x154376871b0c66 0x1adc05789d4843b 0x21042b08b1d0f8a) (w 0x211433884df0202 0x3f6400540af83c6 0x87403e8079015e 0x1d9c356856d01e2)) (q (w 0x8bc067815b1fca 0x2be00680150066 0x9bc3df80d10c79 0x248448d827704e6) (w 0x1f844d5807f0772 0x3436086f7015e 0x54019822f019e 0x1c6c3548632815f))) (q (q (w 0x302c0ef40d18dda 0x15cc319818d01be 0xbb2078c6ed120a 0x6840ef81550896) (w 0x1bb439683bd16b2 0x114c1a982ec8203 0xef436087410202 0x3c403e80790d1a)) (q (w 0x1bb439683bd16b2 0x33c05788251072 0xcc00a850d045e 0x14cc43b8116815f) (w 0x19c46bf811309be 0xcc077884508fe 0x1d0400a80af03a6 0x3ed2067c00d0d82)))) (q (q (q (w 0x2a458580db161a 0x19c46bf8839077a 0x33c412884508a6 0x1b0437687410e36) (w 0x2bc0e980330a1a 0x1d6a019c00d002a 0xbec07d40a7814e 0x1fd41dd8507024e)) (q (w 0x7f2057c807001a 0x16e40708ff30dba 0x1a5c445856f0fea 0x1b4c33189050d22) (w 0x201c05788250dda 0x112c1a940af801a 0x1e4083868d073a 0x61c2728b5914be))) (q (q (w 0xef40708bb314ca 0x1d043fe87e30552 0x1bb439689050d82 0x4c40f78680819f) (w 0x384532819b14a6 0x1a4437689050516 0x8e442a40db8da6 0xffc0df8de716de)) (q (w 0xabc50b85bd010a 0x180c0dc85d30b1e 0x94c0af838515de 0x1aba077c7310cee) (w 0x164490827300ba 0x1f8403f81c311ea 0x2c3c3ff84a701de 0x18ec3fe87e30766)))))))) (q (q (q (q (q (q (w 0x15b436987570bd6 0x82c16b405d8116 0x20e450b8561018e 0x210436987850eae) (w 0x2c3c3fa83850ba6 0x19dc2f5863b0766 0x23d441c40c78ada 0x172078c20f01df)) (q (w 0x17608d808b018e 0x209406780db0fe9 0x2bc7f2876700ba 0x1760198015001a) (w 0x61c0f68c0b0319 0x5fa057c6ed120a 0x35fc0f680af092e 0x35436087410ce2))) (q (q (w 0x2be3768905030e 0x2112063c0330fe9 0x31c2868807015e 0x52a057c01500ba) (w 0x237c05a887f0a66 0x18bc43c89db024a 0x1d7c066857d070e 0x11fc286877f10ee)) (q (w 0x195a063c05505ea 0x1ecc4ed80d3024a 0x31c26f850116ba 0x1543fa847f02b2) (w 0x21140f6801a818f 0x11fc3768905030e 0x543fa81d3018e 0x31e00680af0066)))) (q (q (q (w 0x18cc03e8045100d 0x209411787f501c2 0x722022c033018e 0x165c58840c783de) (w 0x241433c86091bfe 0x15f41b940cf8dda 0x2da468689071ec6 0x1cdc4da81b9065e)) (q (w 0x39f426b84db08be 0x1ce433c803b1382 0x2aac02a80cd0dda 0x33c1f280d31082) (w 0x38406740d5900e 0xdaa06ac0d5104a 0x40606a80fb8076 0xa5408083a90ff5))) (q (q (w 0xcea06ac0d50076 0x1f8c23687b1157e 0x35601d80d50fd2 0x189432e832f0f89) (w 0x2aac26b845f0c1e 0x33433c86d30f0a 0x384069882500aa 0x33e06a828b019e)) (q (w 0x1a343308abf0f65 0x1bb448287c102f6 0x343405984a08203 0x1ecc26f832f09ae) (w 0x384069842f104a 0x1fec0c38101019a 0x1bb44828679019e 0x3ec067c05501aa))))) (q (q (q (q (w 0x19fc3de823481ab 0x61c3e083a902f6 0x20143fd8a2d1312 0x1d0448280cf01aa) (w 0x1fd401d86c10dda 0x15454440cf8076 0x274476a818c81ab 0x3ee3f086ed120a)) (q (w 0x2434080c6271091 0x183c2228ec5089e 0x135c26d845f076a 0x1b4c3c286ed0e36) (w 0x404307410780aa 0x113c6058bbb0e1a 0x41c26f880f0c86 0x3ec09a81890ae6))) (q (q (w 0x1e1414580dd019a 0x125c29f40fb8da6 0x8fc13f86711afe 0x240c4c288ad037a) (w 0x1cf436784870806 0x302c76281350e2a 0x1fc1dc85730fe2 0x1d0448288f901f6)) (q (w 0xa2c36086ed0cc6 0x3842868571071a 0x209440380dd01b2 0x31ca07dc0cf01c2) (w 0x40626b84db08ea 0x1a4403a81630fc1 0xa2c36986331242 0x40602a8100820f)))) (q (q (q (w 0x3ee07d8107100d 0x1dfc26f8d790611 0x3ec0678055019a 0x336a083c0e1104a) (w 0x11fc46985ab009a 0x52e02a8d790076 0x1f6c0a583291049 0x33c3ad81250256)) (q (w 0x14cc0d787f88297 0x1d6c726880f024a 0x35e40a5880502b2 0x3ec52c8055019e) (w 0x139c03940cf820e 0x4c406382e680e7 0x33a063c28b1c5a 0x33e1cc80551482))) (q (q (w 0x83c4ef868d0ac9 0x406430810081f7 0x2da2083cbc909e9 0x62c12e414b8a02) (w 0xe820adc66311f2 0x18320afc2550d4e 0x22b40ad85630576 0x6f4605875302be)) (q (w 0x1a5c17d819b0382 0x4c4348878511f2 0x1b4c331864f030a 0x64c2b8828b0f56) (w 0x209401d87f501c2 0x2eea0adc0cf0012 0xedc1df8ca30832 0x1bb439686690e3e)))))) (q (q (q (q (w 0x18944fb41638092 0xcbc09d865d051a 0x1fe425983bf0cf2 0x1240b18f7109be) (w 0x1eac376871b193e 0x1fc229819914ea 0x1fd4070815b1002 0x33c00488250076)) (q (w 0x5fe0dd86f082f7 0x1a4434b82fb0336 0xa2c36986630c9e 0xec3fa80e10326) (w 0x201c0c5c009104a 0x13840b941a1819e 0x1fc0ac8a330266 0x3840ad817b0f56))) (q (q (w 0x24412803b0fea 0x12740dc4159819e 0x3eac197832d064e 0x5640d087e082b7) (w 0x1a2c3a98a4a82b3 0xd240988c0b040e 0xa2c49e8c490456 0x198c34b86d30f0a)) (q (w 0x614478417b8382 0x57e0af817b04b2 0x38432782fb1f55 0x1fd41458009104a) (w 0x33c0ac867b0076 0x64c0af4159900e 0xbec331869711f2 0x66c14580e10c9e)))) (q (q (w 0x2441286d30d22 0x24320afc03b0fea 0xedc65183f909c2 0x1c942988ff108be) (w 0x3ec7628c0b07ea 0x4d409889850382 0x21040708125030a 0x198c47c86ed0e5a)) (w 0x1542868009104a 0x2441280e10f56 0x1fd43f081590ae2 0x7dc03b019e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12550856818),(1,220453289410566),(4,1761313),(6,16644571322),(10,981890284365815840),(13,986403774698618894),(14,8080642290365123182706),(15,16712081522),(16,7342497225312351914061631659786246),(18,67103463626397585247453299),(20,1058472920454586482),(25,864793395317973024),(26,9150620994037885698081),(29,1581239),(30,636374026459819421294994178112),(34,1040437079521632288),(37,1121499123834839191),(38,106113409409163),(39,1058472920454709362),(42,223),(44,35737349513248),(45,8855495628299160346738),(46,8892195436918758449184),(48,74962256239666164584939534),(49,1058472369222705325),(50,1040455773166428295),(51,9187564034427402395801),(53,8744743097464490475634),(56,292760367212527630),(57,986354844686352406),(65,9597673518),(66,517972787999858726),(67,36573363693077105463263255),(69,9187514497032605311176),(71,119854485659731),(72,1035949972367917177),(74,10402258976),(75,1035927976699158551),(76,1121511768084078706),(83,27202971015873524589101078),(84,4206321569051258912790),(85,1062187011413521077716557971478),(87,864793390754570272),(93,9187519000632232583282),(96,3800439154581228929030),(97,118211594469526),(99,51509917566327511716527197915302674438),(100,1035930730847658157),(103,127006546542624),(104,62128245702670),(106,1058466873409683661),(107,846823530906563873359207784503),(109,517961789863288864),(113,25993897478173524536410118),(115,1035946122064060530),(118,256),(119,1035858154019438606),(120,8485984191505806778382),(122,9187564045425673191538),(124,131954280898624),(125,70730683829612294283051067),(126,93469629595694),(127,13873068553793035894840),(128,8523382168583398432918),(129,131957100593166),(130,67103316034415754728292487),(131,9150643533480527052914),(132,508942495175147534),(133,77380403125892995612090540),(134,140750441750681),(135,7969961764346053001242),(136,116006262300722),(137,106394143082208534408863776),(138,1116998822071083160),(139,8634067138824708964486),(141,1121528812796452979),(143,871610743514892102018579824667),(145,534854782287988422920432197780),(147,75264524642103917632733299),(151,421970241867849670449804223631259066351634),(157,27202970889757340920266758),(159,2029376059480614297610),(160,102814740209757),(161,986401031759044747),(165,1121523864994062489),(167,3283912300070531317766),(168,16644964544),(169,93693927983656080322551830),(171,77380440032884794013974680),(172,127006546542707),(173,140754200043553),(174,842273747042017394),(175,7120961182488087355425),(176,986372988440338455),(177,4169360525259356692507),(178,2097266),(179,70730204191747825176412186),(180,14563549216),(181,11806425149669825126432),(183,11437769485874637225999),(185,3357699280767576850446),(187,7342531891865356576852158500405280),(190,58830448975883),(191,777484682131205255519124471847),(192,1396163716932059174),(193,101709188136992),(195,157233854021639),(197,869290943067938849),(200,1121514516997644435),(202,8670960626972531286130),(205,11437499287489785290790),(209,1040455773166362759),(211,1121499123834781831),(212,2398324453952643661847),(215,8191345281056015335538),(216,222104838832168),(227,6287836686234260446678971253407754),(233,2040049),(239,15053061134734829649952),(240,136352327729185),(242,7140235158587696201030211293863968),(243,71032952232041246404968562),(244,1035927981531652239),(250,117580801586356887660978199),(251,12618608874393092939858),(253,131945757794336),(255,72544220164527970246541466),(256,106115422855214),(262,102815948431406),(266,1121523314097201198),(267,32038231518424478720802822),(268,14905446625006609326090),(269,48384350355478),(270,131955824001038),(278,8634062633022300176498),(280,579423041849184350846082965619),(283,9150666051479267237934),(286,846779546632380530),(290,842266599142613106),(292,86446866914381592246206496),(293,96720965417101575888158752),(294,129205166784558),(296,108203325485551235583762519),(301,26391433527334),(306,6899870505871676227698),(310,93468018196519),(318,8855495628299160141870),(321,17833685210871661313736710),(323,36574249204355436173074464),(324,136355885252797),(327,6491128712119761822664052644716562),(328,1121520566727778418),(329,8338914727844826472562),(332,71032915284526946693070962),(334,102816485367922),(335,96722736381093845670412320),(337,102816619585650),(338,1288129554824822810),(339,102816350888050),(341,819754100241612915),(342,12214525975),(345,11806735928831110512672),(346,112443752355270242096283730),(347,75263602079690012673384598),(348,13355960682153648021546),(354,1842020077893992458),(355,61484056442545548688442607980019204146),(358,121508719665298),(360,62128313147424),(364,75263159303789047847223432),(367,36574138573430589816840248),(372,8486367031561141280801),(373,481918149437284378),(376,981886985562406939),(378,8338914727845095194738),(388,16106848288),(389,183625354657799),(391,128104447197230),(393,7018421895296153251793295267594266),(396,74962256307231160689164375),(397,1085496166010282144),(398,7896107292887120011378),(402,47832447057946),(409,8523287577596651708530),(410,9150666030035837517881),(411,7261716727097430492021553269448794),(412,74961886831840756607934496),(428,8892317028064202793099),(437,1117012566569607200),(438,842273745968218226),(440,2250764014361208225820),(447,1117016964952383602),(448,9150580471538992431218),(452,995413728706117746),(460,1581110),(461,47832447057934),(463,7932924208295196278922),(466,1121528812863561843),(467,136902151209120),(469,6936818045460558168178),(476,3154378778),(482,30830781604984325685723142),(490,40683473846279),(494,12618090910408098717711),(501,15705260107),(502,6198826668279202939014),(507,131957100593199),(510,190221619183627),(512,284758551195922937870190641181),(516,129661758684619613514498071),(519,62126769430560),(520,8523413684433464967307),(523,8523220017003292156018),(527,72846304000435343800205447),(528,1540278906014588953),(533,968391028141899890),(534,1067416340786896938),(536,6346400623067902591112),(538,614089292400828640248531665010),(541,1040455772025577518),(552,224307956056145),(554,4464625538324551630880),(558,105558485549103),(560,8191336271652905345139),(561,986391134678147211),(564,12766687287315840819219),(568,34457559077345613054541842),(569,311),(571,1747455485533708377),(573,120410819158130),(575,120410953375858),(577,118211661160562),(578,120410684416114),(583,25390246441301327309316143),(598,8634112154473641828406),(608,91277847448039477437923375),(610,9482743470853809397874),(611,986406525491798130),(613,71031291772857637833588850),(615,869297544567668850),(617,869297544567799922),(618,633900564269749862850587328626),(629,75264635128894884081279129),(635,36271058496239748084465688),(637,66526292607008),(641,193530153336864),(643,1121528813870309557),(644,2039841),(645,11409670190),(648,8597025012095827361942),(650,136902151200925),(651,8154397733216500940936),(654,1040455772965273766),(658,1080983763242188829),(663,1017931725836279922),(669,224306613780509),(670,824194469158314016),(675,1499169),(692,129208120270962),(694,15436898419),(695,15705333875),(697,5167644686),(704,792352958149339777467081490464),(714,12886179873),(715,136902151053469),(718,297139463225581012236298698758),(724,9150643533480057020530),(727,71031476294353117611524250),(729,10134544430),(731,136355549880457),(733,1157536165378867293),(741,1080993118353334442),(743,1085496717980573866),(744,74961739744345654419316850),(751,1121502422638174368),(752,127008760848519),(754,9150666051479267565703),(755,77380403125892995611984040),(756,9150666051479267647654),(758,130875701991586400339157024),(761,1657386792527724592),(763,824242854582960266),(764,136905640812658),(770,1157540563022454873),(777,134705409843314),(778,8670811987840976789619),(779,124258908258418),(780,124808731189362),(781,134154512908402),(782,842271545871089778),(783,62476170258213150600719049684406378540),(784,47832447180832),(789,1693419988130267192),(791,136905641074802),(793,2147663886),(799,1080993118353318063),(801,6174736416),(802,8338928240844812271730),(803,1117016966630621298),(805,9187478463285770469490),(807,30790016974870),(808,842273746773524594),(812,986394433817034909),(813,3394610785512663023642),(817,432),(820,48384350666807),(823,544971292731113504),(824,7584022560),(825,100953497278563251502424078),(831,213856219643910),(834,50032745381907),(835,213308745809960),(836,34456636623030742931537938),(837,222652312666118),(838,224851335921670),(839,224853617901608),(840,3449143),(841,1540297599927115798),(843,3547451),(845,8634076146574324023435),(848,1121496924475826326),(854,1035948325248360595),(857,409875400350056518),(858,3187043),(860,3186983),(864,413),(867,508942496047685664),(868,66528238829624),(869,999899734335611001),(872,8191345281055344517259),(873,420),(874,11437526296992653131814),(876,416),(877,8671010163816297185394),(878,157233317150742),(883,3547447),(886,428),(890,6936818045462168944774),(892,50032141525021),(895,3547457),(896,999917878962176135),(898,424),(900,3318099),(901,222656742391880),(908,58829979648070),(909,3514703),(916,3449175),(918,3514711),(920,16174973137),(922,3394610782210772647950),(924,3514715),(925,3431499767861029175324),(927,481941791085092944),(929,1499200),(931,981868283596857368),(932,1099002566443196530),(933,8191340772507713495179),(938,124259646742642),(939,3449191),(940,3481959),(941,2147696662),(943,986407080079966322),(947,3416427),(949,869297543762387097),(955,2351296),(957,8191345281055680061587),(959,986407080079573106),(961,3732409073848838952774638649884808),(962,3449203),(969,4464634533977927385120),(970,36573216069578322816008206),(973,140753663402189),(975,8633923006042299809964),(977,71032730817071915745009831),(980,544750443698991235197847158899),(981,3154329622),(982,70730351788229414482444444),(987,1017933926738862194),(992,157236269940747),(998,963856092365529116),(999,1017933926738837618),(1003,116010826260627),(1007,1121499123901980838),(1014,9445854480805909438578),(1031,5906235424),(1033,11409645614),(1036,1121520564580032626),(1037,7121285479051029528691),(1039,1117024663345430617),(1040,6899902034917157068915),(1041,136353804386393),(1054,108203104088588605979025455),(1059,8191327264458147045523),(1062,14832836817),(1064,17248952384),(1065,134705007009907),(1066,35738154827808),(1067,517972787932479526),(1068,846779544618819698),(1069,1540287703248683063),(1070,1098981675721973874),(1072,119311441690777),(1077,1035947773545725979),(1079,1117016964482875506),(1080,8671014676764995158130),(1082,157231907782663),(1083,986407080079450226),(1085,1099002568590942322),(1086,6174670880),(1088,842274297670066290),(1090,71031291813405979613388946),(1091,842274297670320242),(1092,1121523313761656947),(1094,1121511768487010418),(1095,3547423),(1097,1058448728514674830),(1098,11142297321521979711530),(1104,8338874179505261527154),(1107,986406527370879090),(1108,8523395679932774555783),(1111,1044962121572802695),(1113,8633918497494601515146),(1114,842273745229897842),(1116,75264524655623515695136942),(1122,8338770595064497520754),(1124,106115288629401),(1125,8670816494190054449266),(1126,3514721),(1128,3481935),(1129,986406526230118514),(1130,9482644370219249098866),(1131,986392234793754779),(1132,102814874558598),(1135,707150362641645626),(1137,127005875364010),(1138,77682154866345702977593458),(1139,3481903),(1140,1017933924859535474),(1141,1292563332980850710),(1143,1053958323832209555),(1146,463901001343385614),(1147,463901001410535438),(1148,3547439),(1149,134150553231474),(1150,1049465169229766826),(1152,1117010367546597430),(1154,3514655),(1158,213310893555784),(1159,8191345281054136230002),(1162,1504264404861640718),(1164,12618090917005437362198),(1166,116004315774998),(1167,517972787932512298),(1168,3154378774),(1171,3416411),(1172,1058472920119394418),(1175,50032946708506),(1176,132504104689821),(1177,1085494517078286505),(1180,103371644061172647422779414),(1182,517946946456313882),(1183,13208413754460270542886),(1185,594282251440225659523716825202),(1186,66527433523256),(1187,136355549790391),(1188,8191327264458348617875),(1193,1035930179346415643),(1194,986406527639314546),(1195,6936818041062914310258),(1196,990912328974811250),(1197,6899911046515867697290),(1200,6936818041063652671602),(1202,851280397144834163),(1203,127005338443918),(1204,1153054011463368876),(1205,6936818041062712983666),(1206,8486484158686758821927),(1210,102816753819802),(1212,77380439992346897661976690),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,129207784136843),(1220,193520154026016),(1221,15975173128199684227086),(1222,11437499269896189689875),(1224,3481963),(1225,103915594293390),(1227,1558374128561127450),(1228,517964540790104090),(1229,11437445227251558137903),(1230,905332938857848998),(1231,202317723664432),(1232,842273747041992818),(1233,579423041849184339849221587059),(1234,999917328870465671),(1235,8191349782456284315798),(1238,999917878961627271),(1240,995408228329308296),(1242,981884784526180375),(1243,6936818044912748806259),(1247,140750441848992),(1249,8523359628592948756595),(1250,869297544030929050),(1252,106115489931417),(1253,999917328266371207),(1254,75262532168530987465097330),(1256,517946396431958042),(1259,1058473471284396146),(1260,56630755123222),(1261,999919527894032538),(1262,50029926785038),(1263,58830449360938),(1264,846779546565034098),(1265,100617461899411),(1267,67103463356118930945212438),(1268,1745010702),(1269,119859653066785),(1270,6899902032168378056819),(1271,981904029939548275),(1274,9187464955233519591538),(1275,63779392602162),(1276,12215058455),(1281,1117024659184517152),(1283,35738154893344),(1284,481917599077490714),(1286,193530153369632),(1287,8670956105778502656114),(1289,950359589014364275),(1291,517973337956999210),(1292,8486484121854327742506),(1293,1117012560395837527),(1294,126451555590243),(1297,69823509827029160740732951),(1298,108203325485551235583762470),(1301,1085494518957400233),(1302,193522167259168),(1303,4243233054552609906714),(1304,343),(1305,517963990832963606),(1306,287),(1307,8670987639222433071242),(1309,100616656593031),(1310,1117016966629834835),(1312,16711925953),(1321,1396163716999209010),(1322,235851418894368),(1323,11806461178467179749408),(1324,11677204502),(1327,47834259308566),(1328,8486331036855090659496),(1330,1288077325875019802),(1331,13208413754460270772294),(1335,131954281152545),(1347,8634076146022420430995),(1353,869297544366366874),(1356,98416425255046),(1358,131956025802833),(1363,1085496717980688557),(1365,136903762042904),(1366,11141234734),(1372,3210111812980367835146),(1375,16711688345),(1388,96218677207186),(1391,1153027620029702304),(1396,999917328870269063),(1398,12323506033797517328398),(1400,1085494518957662409),(1402,136901614207129),(1407,132506722107585),(1415,1085496717980950733),(1423,1558374128561651738),(1425,127008761258150),(1431,1058449279075721355),(1435,1058452027854921882),(1442,121510733349021),(1446,8634076146022420242579),(1447,8560329705972183711912),(1454,136903762043084),(1455,1044962122311344342),(1463,17531343052985563827470346),(1480,1288059731944095769),(1494,8191340768109532520602),(1496,13208413748962376736809),(1497,1288077325875019790),(1513,8892389095555858817184),(1520,12618090910408166268950),(1531,157233317101590),(1534,8375664078813198925959),(1537,1058448728716075162),(1541,224854087524358),(1542,1747432393037717551),(1543,222657211752454),(1546,1819489987075645487),(1547,102816485294234),(1549,11745411207),(1550,1058449279075868826),(1553,124807925784691),(1554,1085494518957334697),(1567,127005338452137),(1568,106115557187752),(1571,1288079523354746894),(1575,8191327264457341853834),(1578,8523382168583801094294),(1582,8486502191235264069766),(1591,8523413684433464967302),(1594,869297544769151136),(1596,11437499272096421175334),(1599,8855495625550381531290),(1600,127008760782983),(1615,183626025746446),(1617,1540279456911474743),(1619,17531121683048928624328710),(1620,12886147105),(1622,103366643802282),(1628,8191340768108727459987),(1629,1040455773099180166),(1633,102816753819818),(1640,74961998034795331998515350),(1645,8634076146023963771018),(1647,14631010397),(1653,6789163015433339715732),(1655,12550791307),(1657,8670987648018593210506),(1660,136902151053472),(1663,127008761045127),(1664,11745435783),(1666,96218677297287),(1667,96218677321863),(1671,1085496717980590253),(1673,4132358931477682290728),(1689,1117024664621359272),(1692,1121523315976298665),(1699,1117024664621293736),(1701,136349643120727),(1715,999914576467411037),(1717,111611974221965),(1720,9150562451642387767445),(1724,16175055041),(1725,132504104698040),(1727,193521630543904),(1729,1277985),(1737,8523395679932774736007),(1744,15435751495),(1747,8855495625552462184620),(1753,136354877808745),(1754,9482684926257677164683),(1761,1153054011328569487),(1762,981870491076845706),(1763,129204361732262),(1765,102816485187731),(1768,9150638968851158327395),(1769,103366643605651),(1776,15503581319),(1777,842273747646120104),(1782,129205234262191),(1785,15090724712026558668814),(1789,8670969634171383144587),(1794,6899911046515666509959),(1796,74961592165889465115672726),(1800,1153058407831904440),(1805,999919527893614667),(1806,1747458235386396716),(1809,10470228001),(1810,986391134476779675),(1811,12765664863547799822362),(1814,11437499272096421175318),(1823,828762948898177171),(1833,117659959230487),(1838,508957338582122518),(1839,183623408468015),(1841,1396163716999208998),(1842,106115489857593),(1848,1572897),(1850,1819518574713471015),(1862,9445818461907917955247),(1881,129207784300683),(1884,106115221422141),(1888,3506368),(1892,1117012566838542363),(1894,1085496717511073962),(1899,864793943195303969),(1900,16644243545),(1905,213858702778378),(1906,132504104640691),(1915,767614100285683728870908674075),(1916,106115422945437),(1917,2176950012070290743302),(1918,869297543829495962),(1920,8195009592078595304595239553302568),(1922,222654258888719),(1937,1010267275345448851108805279782),(1941,986394433816969373),(1944,103916399558813),(1945,1085473625686319257),(1963,1288149352677900302),(1967,136902150955161),(1976,183623811121199),(1979,981902378725490711),(1982,14631256091),(1984,842273747645841542),(1989,761196308224655500),(1991,1058470170803527819),(2002,8117436690524915581076),(2004,1085496168560468137),(2007,16644751449),(2009,16711688216),(2012,14362288217),(2017,127005942538286),(2020,128650578813027),(2024,842269349062525062),(2031,126456722931745),(2034,3408064),(2036,1080983769819512859),(2044,7969822186296669536399),(2047,842273747780182166),(2053,126454038577185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570397 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20940708f7d0f55 0xec3fa80fb0012 0x7fa07dc7e1019e 0xd1c130417b80aa) (w 0xecc59181bb05ce 0x4940c2817b080a 0x23e4369869101c2 0x2fdc00488250cc6)) (q (w 0x24142b487e101c2 0x1fd400488250dda 0x56407d80cf0532 0x104451b41a18076) (w 0x327c7b883f5076a 0x61409c8fe9153a 0x241438d8bf70fc2 0xec3fa80e10dda))) (q (q (w 0x1f840678009104a 0x6840ac80fb0ad2 0x117c7d78ca281f7 0x20943fa84c51142) (w 0x68602a86670012 0x193c17382fb02fd 0x198c34b86d30d22 0x328c2708ab882ff)) (q (w 0xfe4298845f14be 0x3841a385c307ea 0x1b643b386ed0e5a 0x1540988135024a) (w 0x1cb442081a10abe 0x1fd400488250dda 0xd3417d8eb88343 0x9a40dd820505ca)))) (q (q (q (w 0x64c4f4807504d6 0x1a5c369869101c2 0x1fd400488250cc6 0x29040d041bf8076) (w 0x6fc0c980e102fe 0xec3fa8009104a 0x15406780fb02b2 0x327c50d81628343)) (q (w 0x6840768fe90cf2 0x1c6c0df81850272 0x209401d87f50dda 0x68607d80cf0012) (w 0x2cc651811d1045 0xbec494845f0172 0x1a4417382e50502 0x6ec37686d30e5a))) (q (q (w 0x41c2f286db0016 0x6842b48a411d66 0x1fd4070819301f6 0x33c00488250076) (w 0x1546bc805502b2 0x70c41c40b3900e 0x1fd41458a2f1dee 0x23e43698691041e)) (q (w 0x70c0cd40b98cc6 0x20943fa815f019f 0x2e207dc03b0012 0x2e642080b30076) (w 0x9d4138828305cd 0x4d441c84c10386 0x1b4c3488841108a 0x2994070866311f2))))) (q (q (q (q (w 0x1bb44828bb300f6 0x9c4141411d8fc2 0x4741cc415984ea 0x1f8405c82f5104a) (w 0x476059803b0ad6 0x20e40e18e6505c9 0x3c40c282eb06ca 0x1fd40c986d30d22)) (q (w 0x3c63fa80e10076 0xec17a8825023a 0x2e442080b30ad6 0x56412d40b98fc2) (w 0xb7403b8845041e 0x1d6c504818d01ba 0xe6437689051efa 0x2e605c87e11082))) (q (q (w 0x2e400480f11049 0x2104059803b0fc2 0xaf42c9897c8173 0x184430682c7014a) (w 0x1b4c3c287570696 0x3c606686630d2e 0x11ba08ec0b31071 0x57e308860d092a)) (q (w 0x302c392811d0ac2 0x1b4c3c280e101ba 0x66e14581310272 0x39d42eb820b142d) (w 0x1a2c06385610c1a 0x18cc71682e70022 0x1e1434882530336 0xa2c09881350da6)))) (q (q (q (w 0x3d7c41b4011908a 0x31e05989530f76 0x31c07081390151 0x38403989e709d2) (w 0xec00882f5104a 0xe6405c88410ad6 0x3df402a81250166 0x1c8450e815e8023)) (q (w 0xa2c4e882130006 0x1e1401d850d05ea 0x2122039c8250da6 0x3c43438aab1762) (w 0x84c3068ee3057a 0xa2c4e885610476 0x1b4c3c28757127a 0x31e3ad80d301ba))) (q (q (w 0x13b423881f51219 0x2afc424845509e2 0x31c41787c5125e 0x241453287391082) (w 0x1d6c06980d90dda 0x3740398839108a 0x29943ad882501b2 0x2414420856b0022)) (q (w 0x4605983990dda 0x14c410583f5123d 0x1844306845f038e 0x24412828b0ac2) (w 0x4d4092803b0fea 0x28f2039c0550262 0x14247d78ca30c8a 0xec3fa8009104a)))))) (q (q (q (q (q (w 0x21042b5807300aa 0x1e1434886ed0e5a 0x49405980110da6 0x440df8f7d023a) (w 0x62464f40118172 0x1ce1fa86ed0e36 0x1a44039816f0c65 0x4940bd828b0da6)) (q (w 0x211400880b30ada 0x1ce01d87f51efa 0x280c4e580e70015 0x1f6c0268533168a) (w 0x15452088d3035e 0x13419c8824809b 0x3df402a80b31482 0x1cc09c812b024a))) (q (q (w 0x85a026c03b0fea 0x274406c80430476 0x1fd4039c00f127a 0x1d6c3768905031a) (w 0x442dc8253009a 0x41462e40b98076 0x190c29989590b8e 0xbd423f877f09be)) (q (w 0xab441240c780aa 0x3340c68075018e 0x2e4376875b120a 0x4402680b30076) (w 0x15401d8a4106d6 0x1efc28084da809b 0x100c72f8c9f076a 0x34c2b98c0b0e2a)))) (q (q (q (w 0x1c6c066818901ba 0x2e602a81350dda 0xbfc15d811100c1 0x31e410381f112fa) (w 0x158c0e188f511ee 0x2e43a9872502be 0x4d409881891816 0x37428687850b72)) (q (w 0x4449080e1104a 0x1f8436986910516 0x1343f083b9009a 0x6ac2e583a080c3) (w 0x31e44da820505f6 0x4e44b682e71dee 0x1b4c34887e10076 0x2cc2b6866311f2))) (q (q (w 0x4403083b90516 0x2252030c04d0fc2 0x248205cc34702b2 0x31e1dc812502c2) (w 0x15dc764858f0295 0xb8477d856705fe 0xd1c10382750ea6 0x26d447a88f71816)) (q (w 0x1a440c480dd1eee 0x25b443586d30eae 0x3c609c803b0166 0x18cc173807b0171) (w 0x21ac7f4896d01e2 0x1a4401d8139026a 0x2cc33188f90da6 0x16e403080c70772))))) (q (q (q (q (w 0x4602687e10022 0xbc403f86731afd 0x18602a87e1024a 0xee203dc4f105a1) (w 0x1bb43a0871b00c2 0xec3f787e10d82 0x3ea008c011009a 0x1360c587e108e6)) (q (w 0x20dc2738163193d 0x245441240619066 0x2e6376871b0012 0x18405c881f13b1) (w 0x1c6c3fa882501c2 0x61401d80090dda 0x5fa05cc0551482 0x3840c983bd0156))) (q (q (w 0xec3fa8009104a 0x2e4055c8390dda 0x2cc008804d0a1a 0x38440b8809c809b) (w 0x2eb426f81230072 0xfd40b185310a5a 0x402c4a9832f193e 0x1fd441281931066)) (q (w 0xec00486ed0e36 0x19e40c281250166 0x54c47a403980aa 0xe4030409d8386) (w 0x1bb438d87f5104a 0x614059803b0012 0x20940708185013a 0x1b4c34887e10fea)))) (q (q (q (w 0xec0088009009a 0x18607087aa8073 0x209402687e10072 0xec00887f50012) (w 0x3ec0bf87e08073 0x209407081930516 0x2436986910fea 0x3df2026c03b0022)) (q (w 0x21d406040398072 0x1bb44828009104a 0x209407080ab1072 0x27601d87f50012) (w 0xe404e80610fc1 0x2441280b3009a 0x46008803b0fea 0x4401cc0551af1))) (q (q (w 0x1360d587c48023 0x124404ec4930c85 0x6c415d89f708de 0x23dc63c820703e2) (w 0x57c2b181c311ea 0x302c34587530e4a 0x4e414580dd0312 0x1e143488131026a)) (q (w 0x16e452c80e10da6 0x18441240ab8fc2 0x201a030c7f50012 0x1a2c10c40118022) (w 0x23d447b80470472 0x11e06c80dd0312 0x1e40c68049193d 0x76766801c80f3))))))) (q (q (q (q (q (q (w 0x2ce42484e70611 0x2e602a8481108d 0x277a078c0551151 0x1e14308845f1c36) (w 0x136a07dc0550da6 0x154296410580aa 0x47602a85308223 0x135a091c0550a51)) (q (w 0x154295412b80aa 0x4d602a89a48263 0x191209cc05513b5 0x154380414b80aa) (w 0x56602a877a82a7 0x313a0b0c0550e95 0x15462e416380aa 0x5c602a8cd082df))) (q (q (w 0x37ea0bdc05519b5 0x154574417f80aa 0x62602a8cb8830b 0x243a0c5c0551acd) (w 0x1544a1419b80aa 0x24602a80908343 0x11820dfc055128d 0x15434d41c780aa)) (q (w 0x78e02a86d08393 0x26b20f6c0551b25 0x1544e541ef80aa 0x7f602a823083eb) (w 0x192a0ffc0551345 0x1545a6420780aa 0x83e02a89488417 0x2902109c055150d)))) (q (q (q (w 0x154012421780aa 0xf602a803c804b 0x1b2a10cc0550ba1 0x1543d6421f80aa) (w 0x8ae02a8e08844b 0x6ba117c055134d 0x24fc06b405580aa 0x6be0e687e081af)) (q (w 0x1f820e6c2290fc1 0x7743f041d983b2 0x73e0e787e083bb 0x8ca114c2670fc1) (w 0x89c3f0423184a6 0x76e0ed87e0844f 0x1f82119c2630fc1 0x7443f040818102))) (q (q (w 0x8d64c987e083a3 0x2d3a120c25311dd 0x24cc3f0424384a6 0x9665fe87e0849f) (w 0x31ba12dc8210fc1 0x30fc3f0426384a6 0x9a665687e084cf 0x1f82135cd070fc1)) (q (w 0x33cc3f0427b95b2 0xa0e68787e084ff 0x2982145c8930fc1 0x30943f0428d84a6) (w 0xa5e71287e0852b 0x1f8214cccef0fc1 0x1bd43f042a992aa 0xaee1ac87e08563))))) (q (q (q (q (w 0x1f82160c2531171 0x25843f042c392ae 0xb2669c87e0858f 0x1f82165c2531165) (w 0x37843f041a38346 0x7b60f687e085a3 0x1f8216bc8af0fc1 0x23f43f042eb873e)) (q (w 0x7f612981fc85db 0x1f82178c95b0fc1 0x300c3f04301983a 0xc264e187e0860f) (w 0x1f8218fcbd30fc1 0x94c0f443299bda 0xcbe74687e083d3 0x1f82109c2530425))) (q (q (w 0x235c3f0433988c6 0xcf668087e08677 0x1f821a0ccff0fc1 0x105c3f043438996) (w 0xd1e31f87e0868b 0x1f821a4c5af0fc1 0x371c3f0434b91c6 0xd3e129879e869b)) (q (w 0x1f8210fc21f0fc1 0x288c3f043539fa2 0x32606487e086b3 0x1f821b3c96b0fc1) (w 0x259c3f043698f46 0x99613287e086d7 0x1f821b9cd050fc1 0x94c0f343839836)))) (q (q (q (w 0x18e03187e083cf 0x2092055c2530155 0x35c3e142538012 0x1ca43ab83bd0842) (w 0x251206bc2530da6 0x389c412438585f6 0x36008800c870f 0x44e08981e51049)) (q (w 0x2bc0f2c011102d 0x2ac1dc40af8022 0xe3e0088e708157 0x1cc3ad40af815e) (w 0x198c4478f571efa 0x33e067880c80e7 0x20e442281130ce1 0x1c6c36087410b72))) (q (q (w 0x54089c50d0dda 0xe4e0f280af0022 0x3021cac02d1559 0x204448a80e100fa) (w 0x1f6376871b04a6 0x1fda060c38f0725 0xeca02ec01100ba 0x22e5ae83a50116)) (q (w 0x2c3c04580db1049 0x304006805d0ada 0x172045c0111ce2 0x30404585b900e6) (w 0x2a2039c0111ce2 0x7a045c83901c2 0x1ce00680c100e6 0x176060805d0156)))))) (q (q (q (q (q (w 0x1fda054c6211049 0x198c3738011019e 0x174039819f04a6 0x36060800d003e) (w 0x90a02ec1c305cd 0x15a42db89d703f2 0x2ae26f864280e7 0x39c40088045102d)) (q (w 0x112006c00d0022 0x140405c40458022 0x137c1da81048173 0xbd404588248183) (w 0xb5400880150a1a 0x342b581e5015e 0x361c781e5008a 0x46c5ae820f0765))) (q (q (w 0x1162418098802b 0x44019800d0fe9 0x360088e7103ca 0x46048821f0705) (w 0xce376872d1271 0x20e44208da110ad 0x26619f800c8117 0x2be006856d068d)) (q (w 0xd0c183840b0341 0x6e41148297039e 0x340e6820109a6 0x542067c0af102e) (w 0xd0a067c0cf071a 0x44a06dc24d0106 0x51406d4113815e 0x3b46da81130b2a)))) (q (q (q (w 0x3406780af042e 0x10fc6f9853a815f 0x287407d40cf9afe 0x340a286590502) (w 0x299c06787f481b7 0x1b043a0856113be 0x1c143ac8663111e 0x211441c80cf80f6)) (q (w 0x1f6c42481990227 0x36e102884101b6 0x289405382dd01f5 0x205c41c83050ac2) (w 0x1c143ac850d0fea 0x1f6c0a288450132 0x3442088490226 0x3f7c1288a6e814f))) (q (q (w 0x210442480a704a6 0x1c143ac820501b6 0x36e795800c814f 0x18cc050817d194d) (w 0x8e407e8075031a 0x299c4cf81bb0032 0x1de42b08591144a 0x1d64331888f0d82)) (q (w 0x44c41c80990e0a 0x6644248019908a 0x29c42080db0fb6 0xacc40b40fb815e) (w 0x5ac03c8b6e8237 0xdbc41c87f5019e 0x51415787db102e 0x46c1b2835f136e))))) (q (q (q (q (w 0x198c44786c10dee 0x2104053870511a2 0x3f7a053c00d0132 0x1d64053825304a2) (w 0x211442488410e0a 0x56a053c0af01f6 0x145400640cf8cf2 0x2e4402683a681f7)) (q (w 0xfd4088812506aa 0x35fc2b0853313be 0x1d043fa88390fb6 0x814331888f0d82) (w 0x210407d8845001a 0x13605380af019e 0x1d6c15a8ee30f0d 0x444091812508be))) (q (q (w 0x14cc24b89df07ea 0x19c46bf80790ac2 0x1b043a087f51072 0x1c144688663111e) (w 0x5ea07dc6d30f0a 0x305c1b1825b1426 0x34c7d94111801a 0x444092875b0fea)) (q (w 0x29c05780cf009a 0x48e14d800c809b 0x320adc29d0019 0xdec006416b86ea) (w 0x83e111800c83cb 0x320e6c1cd0019 0x52400642238c3a 0x51e0a3800c8293)))) (q (q (q (w 0x320a2c1450019 0xde4006424386ae 0x4f609e800c84a3 0x3214dc35b0019) (w 0xd84006429d86be 0xad61ae800c8567 0x3217ac3630019 0x83400642a38546)) (q (w 0x89e113800c841b 0x3219fc3770019 0xa8400642a7854e 0xd461a8800c8543) (w 0x32110c2210019 0xd54006435786fa 0xd6e04c88de86ab 0x321aec6510019))) (q (q (w 0x2cbc00642418482 0xd8659b800c86bf 0x3212cc2590019 0x914006415982b2) (w 0xd8e63f800c848b 0x320b0c1610019 0x206c006436f9032 0x96e12d800c86eb)) (q (w 0x321bbc099194d 0x2164006426984d2 0xdee4e2800c86f3 0x3213fc27f0019) (w 0xa2c006437d90ba 0xe364ba800c8517 0x321c7ccc30019 0x5fc00643939bc6)))))))) (q (q (q (q (q (q (q (w 0xe5e702800c82ff 0x321ccc7490019 0x3104006439d910e 0x6260c4800c873f) (w 0x321d2c88d0019 0x231400643a79b6a 0xeb6465800c8753 0x321dbc8d50019)) (q (w 0x239400643bb9b96 0xf26474800c8787 0x3214bc2970019 0xa64006419b8336) (w 0xdc604c83708533 0x3209dc0990275 0x31d400643cb9df2 0xf4e56f800c87a3))) (q (q (w 0x32158c2b10019 0x3b5c00641e383c6 0xb0e161800c87b7 0x321efc8d90019) (w 0xb1c006424b8496 0xf863b5800c858f 0x32165c2cb0019 0x268400643e39f1e)) (q (w 0xbc6178800c87cb 0x32180c3010019 0x82c0064307860e 0xfa64e6800c8417) (w 0x321f8cf310019 0x2a4c00643f39dfa 0xc7e18f800c87f3 0x32194c3290019)))) (q (q (q (w 0x2784006432f865e 0x84e109800c8807 0x32206cdd30019 0x804006429f853e) (w 0xce619c800c8403 0x3219dc33b0019 0x12c00644118fbe 0xdb61b6800c8097)) (q (w 0x321d5c3ab0019 0x504006441793da 0x1066553800c8283 0x3220ecfff0019) (w 0xccc0064421916a 0x1096297800c8667 0x3218ec31d0019 0x133c00644299262))) (q (q (w 0x10ce269800c885f 0x3221bc9b70019 0xd0c006443d8a22 0x10fe507800c8687) (w 0x321a3c3470019 0x1964006424d849a 0xd261a4800c8883 0x32222c5df0019)) (q (w 0x305c006437f86fe 0x112e440800c888f 0x321a7c34f0019 0x1ea4006435386a6) (w 0x326064800c889f 0x321b3c3670019 0x9f4006431b8636 0xda61b4800c84fb))))) (q (q (q (q (w 0x3222acf810019 0x99400641a7834e 0x5760ae800c84cb 0x3222bc8850019) (w 0x185400642498492 0x16e02d800c88b7 0x82000c0010019 0x8f400640218132)) (q (w 0x8f604c828e801b 0x11a097c099025d 0x26434440478132 0xa3e05788408133) (w 0x18ec14780fb1089 0x1347388205014e 0x17cc42a80f8851f 0x1de42eb82390476))) (q (q (w 0x12b430840f98d82 0x28e06c80a3014a 0x3ec02180f906ed 0x634007863b1082) (w 0x1d6c0518663111e 0x1b4c3c28111024a 0x29c026828f108a 0x3e0268e71015e)) (q (w 0x10e3e782430459 0x5ec22f8da114bd 0x223c0708a65024a 0x10c41287f50cc6) (w 0x3c057856b044e 0xa4c10c800a8087 0x1d4136404d88fe 0x18e43aa81c8814b)))) (q (q (q (w 0x1edc43d847f009a 0x6e41f382d8809b 0xecc1ab816d0ebe 0x3cc166822516ba) (w 0x234c02a8139000a 0x15623f829d045a 0x524111816910ed 0x1edc026829100aa)) (q (w 0x15ac42282930f9e 0x29e021800f015e 0x3845d980a505cd 0xa043fa86e7111e) (w 0x49415240a585ea 0x198c4478825014a 0x1f62021c043014e 0x7dc6a584e707c2))) (q (q (w 0x5ec217845f0372 0x1f6a052c227041a 0x28c412980a5028a 0x3c02180af0332) (w 0x5ec070891c801f 0x3f7c0a280a5877a 0x94c113800f0b2a 0x3e02180af0fea)) (q (w 0x193a053c0db1b05 0x3841408035060a 0x7842ca814505ea 0x1fd4129800f014e) (w 0x3e02185090086 0x6bc2084035837e 0x35ac1f640438642 0x1f5c0d68233023a)))))) (q (q (q (q (q (w 0xc5c1dd89e31c7e 0x69c1a981470372 0xd4021803b041a 0x7641b940a7801e) (w 0xce40a3800b015f 0x3ce00780a705ea 0x281c17d829905e1 0xec14e8365102e)) (q (w 0x2bc22a404b8096 0x3cc053804b0292 0x3c2a3800f006a 0x139c42d8836801f) (w 0xd641281f71202 0x205a025c33d0371 0x6e40b5884914ae 0xcf436086f706ca))) (q (q (w 0xd4240800b0fea 0x5ec22f86ed0e5a 0x73411380c9056a 0x210421685fe814f) (w 0x2be40784491072 0x137c0f783950209 0x7341028171015e 0x299441240af8b66)) (q (w 0x3c19e87f5015e 0x51c0058663111e 0x29e0538125044e 0x2be22f8a310069) (w 0x15ac05387cf0c2e 0x374441b40a7839a 0x18447e4883881e7 0x5ec22f86d30f0a)))) (q (q (q (w 0x90c1408227039a 0xcf416340f9814e 0x90c1a880f90446 0xbd2053c227014e) (w 0x145a07cc29b0676 0x3ee57f838b02ea 0x2342a0831f0691 0x8a40fc80fb0e62)) (q (w 0x111c05f81b902b2 0x2361268301082e 0x32417680f9052e 0x3b207dc0a7001e) (w 0x9ec0e78343074e 0x56c15381b90452 0x29c06480fb01f2 0x29c14b811081f7))) (q (q (w 0x2bc0b040fb81f6 0x73c00582a900ae 0xa9c0dc82290a16 0x29c07d80f902b6) (w 0x2341a140a78192 0x142c041830705da 0x32a42ca81450576 0x3c06481cd063e)) (q (w 0xaec052408d8326 0x32a42ca8fdf028a 0x94c3fa808d0636 0x23600780a70326) (w 0x23604681d3001d 0x296331888f0549 0xf94114856d06d1 0x29e0e68297039a))))) (q (q (q (q (w 0x1ab41a981d90705 0x42c0d782ee815f 0x60c3eb40f98bce 0xac41b280f9007a) (w 0x7fc00382a10416 0x834113817b015e 0xf60e980a70076 0xf4424821f0451)) (q (w 0xea4437403d83a6 0x15ac01e81d30546 0x3c01d8e71014e 0x16cc17c400f811a) (w 0x9ec121835303b2 0x3e046800f028e 0xb40b189ef0269 0xb600381c7155a))) (q (q (w 0x20bc27884ed0801 0xf666f87db0c86 0x23651286d50fd5 0x108c39d82b91071) (w 0x35fc03d8a1909da 0x1b043a088450ce2 0x44c42487051322 0x3ddc019407b9092)) (q (w 0x94c01a84e708ce 0x212403d80338012 0xd1c376872d1082 0x1ee00782050ada) (w 0x64053c3f30fb5 0x1cb442080331092 0x21242b683470dda 0xce0dd82288033)))) (q (q (q (w 0xd941598281011a 0x1b9c37f811b108a 0x205c42487590cc6 0x15b41a388410e0a) (w 0x1ec00c8817033e 0x10bc0254019801e 0x10941a98151041a 0x15ac00c80b3104a)) (q (w 0xf843ed407b839a 0x402c7298692811b 0x6e2057c2530012 0x39c4106842f011a) (w 0x94c0cc8319015e 0x734376872d00f6 0x2a03dc019001e 0xdec0dc826b0532))) (q (q (w 0x6403d8447048a 0x205c1828a068033 0x21243fa80190167 0x6603d829d06ca) (w 0x640cc80a71ce1 0x260413f401980f6 0x63403a824c80f7 0x640928663111e)) (q (w 0x20bc2048996814f 0x21243ad86ed0e72 0x49400780a70fea 0xba40f040a78032) (w 0xcdc41540f984a6 0x3ee2b6846700f6 0x21240dc808d015d 0x6640e680630866))))))) (q (q (q (q (q (q (w 0xd407d87f501f2 0x1c143ac86ed0e5a 0x19a201ac00904a6 0xc6412984e71b42) (w 0x29c3fa8253006a 0x9fa00cc019001e 0x8201ac07b04b6 0xf5c2bd40638d0a)) (q (w 0x14d43ad84f705b6 0x19c46bf8989023e 0x198c447882f1072 0x1d64376871b0e82) (w 0xa7c18186c10e0a 0xd1c2af86630dfe 0x1fd431d88450962 0x640078217102e))) (q (q (w 0x209451a824880f7 0x11da03dc7f500f6 0x61c6bf86850cfe 0x21041f586710f82) (w 0x1b043a08663111e 0x1ec3fa8845105e 0x1f44f5407b801e 0x3c067819f1fbe)) (q (w 0x6603d87f50032 0x370a01ac56d0069 0x19ec126831f05da 0x1bfc14f407b839a) (w 0x212440b8663060a 0x7c00c807b0fea 0x1f600c800f006a 0x142c04183df0685)))) (q (q (q (w 0x1ec03e85951026 0x6400781cd006a 0x94401e8848806b 0x21040858d7b007b) (w 0x27741b8407b8cf6 0x7ac3158075057a 0x25a42f3858f061e 0x1b2415e837080fb)) (q (w 0x6e450981eb0c0a 0x5541ef83bb056a 0x1034337823f060a 0x198c37f8a5706ca) (w 0x15840bb8a168107 0x264466f88411072 0x20c1a9408d8e0a 0x814113808d005a))) (q (q (w 0x1f42f6824b104a 0xc143378a57047e 0x198c37f80c90bd6 0x20bc42486c10f22) (w 0x32403d88170fea 0x1ee01a800f0032 0x28b43428087025d 0x20e442083fb1312)) (q (w 0x1b043a086630dce 0xc143378a57047e 0x20bc42486630dfe 0x1ec01c88170fea) (w 0x1ee01a8019001e 0x21041f5856100c5 0x1f0438289911072 0x61c031c663111e))))) (q (q (q (q (w 0x20bc00f8663111e 0x64007807b0fea 0x1554334401f806a 0x3f7c4f5873f077a) (w 0x94c3fa88410636 0x6401a801f0326 0x27bc0614019801e 0x139c143401f820a)) (q (w 0xb6002802c806b 0x4600c80111091 0x104203dc1d3068d 0x83411981b9062e) (w 0xf04031407d8086 0x210441784530e32 0x1ec00788451072 0x10e2031c0110ada))) (q (q (w 0x11642f1806f0f36 0x2c0c880150372 0x19dc02182990826 0xc2c0104015805a) (w 0x1a1441c83fb0ac2 0x1ec00a402187f6 0xb140ef40158ada 0x20c440e891908d2)) (q (w 0x1f044c480210f82 0x1ce44c88015105e 0x223c3a0871b0e5a 0x198c36086ed0e0a) (w 0x3c031856d00f6 0x1aca00ac0190022 0x27ac1de846707f6 0x5412988411fbe)))) (q (q (q (w 0xec007856d00f6 0x6400080110032 0x4629c8998801f 0x7341a9848102f5) (w 0x63c4ee89b4802b 0xe8a00cc6ed120a 0x864b282ab057e 0xd4a016c0e111d5)) (q (w 0x6e2021c20d0096 0x12e106844519f2 0x18e41789191071 0x2ecc0e880751559) (w 0x8340b587f50372 0x1ee2208d8280df 0x20e0cc83f90fb5 0x15bc043c23706a5))) (q (q (w 0xf2046c00f060e 0x89c0378825002a 0x241415a8841001e 0x23400383070dda) (w 0x61c4be403d8106 0x7c417e827900f2 0x1fd45038855066a 0x1c6c4828365102e)) (q (w 0xf4046809f0dda 0x1bfc52b884880df 0x1bc15a40798cc6 0x283201ec03d1ce2) (w 0x277c46683f50b76 0x21042af81990dda 0x10bc1fc886f0fb6 0x592037c165060e)))))) (q (q (q (q (q (w 0xf403780838cfa 0x12140bd403d840a 0xfc40cb87da80df 0x1fd41cf881700f2) (w 0xf4159836504ce 0x21c007403d801e 0x1f6a03cc1cd0ade 0x394c00c822b1f4a)) (q (w 0x2ab403a86331392 0x2dc0bd81b903a2 0x1e405f80b10246 0xd44113820d039a) (w 0x10a00cc00f007a 0xf400c815b054e 0x7442f483a08033 0x8dc1a981230372))) (q (q (w 0x1e61a8820d001e 0x15bc132833d0445 0x64c0cc87db00f2 0xf411381cd0032) (w 0x8040dc401982a2 0x3c1338447007b 0x660a8801900f3 0xad2043c2670371)) (q (w 0x3ea40dc839f1dca 0x7341068019001e 0x29e3ca8816811b 0x3c1a981a303fd) (w 0x2be0e6856f044e 0xd9442480b30fe9 0x234064c2b50167 0x205c01a882e811b)))) (q (q (q (w 0x3e61688352806b 0x15bc14a81b90246 0x234106800f0032 0xc6c738408d839a) (w 0x73404680fb8326 0x29c412408d8032 0x160c06185950fea 0x6e422d834d0506)) (q (w 0x1d405f80b706ca 0xc04223841700f2 0x99c424824d060e 0x29e046800f0032) (w 0x3c133839f0165 0x1e2059c08d0566 0xcc17040bf811a 0x212418286630dce))) (q (q (w 0x2fc14088170fea 0x29c07d808d0166 0xe040cd40338032 0x9c127408d890a) (w 0xe4064402786d6 0x9c16340a78032 0x89c00783510446 0x27ac1fd89de8167)) (q (w 0x10c437806f0abe 0x29c2ca884103ca 0x73411380b3056a 0x640198039040a) (w 0x77440982228033 0xcc00c82f50452 0xc943f94019801e 0x10e05288248067))))) (q (q (q (q (w 0x29e0a383530346 0x642b78125001e 0x137c29240b3839a 0x2fe05e87db0256) (w 0x68c1a980b5027a 0x7342b78019001e 0xc4c41240c98166 0x241439c80b30192)) (q (w 0x73400c81250dda 0x1654121807a8167 0x23241e5407b828a 0x6741ee87db0f72) (w 0x326129820d0332 0x27a4064819f02cd 0x1bb4396807b01c2 0x2cc00482530fea))) (q (q (w 0x1ee0e68019024a 0x64007814701f1 0xd6400887c68167 0x46412875b01c2) (w 0x337c055c0ab0255 0xd4c05a813d017a 0x15bc00c800f0346 0x1e5a064c0b3039a)) (q (w 0x208c07f8cdf14aa 0xcbc17d858f0852 0xd5433d8d7b1e66 0x15bc14a81b90032) (w 0x2124106800f00f6 0x3ee0e680b30192 0x209407d80351091 0x3e201ac0b30192)))) (q (q (q (w 0x64c18d8595027a 0x64007807b006a 0xc3c6994035839a 0x1ee43b84c705ae) (w 0x3340c68075005d 0xbe376875b120a 0x3c0a3807b06a5 0xf342db802e80f7)) (q (w 0x2fa017c1dd05ae 0xbc1a982c3016a 0x641aa812500f6 0x140a017c035001e) (w 0x494412803309ce 0x6401786ed119a 0x184c1c282d2805f 0x137c6b88849030a))) (q (q (w 0x163c2d081ed04b2 0xd0401382d70372 0x90c1aa820d0586 0x3c01a802f0032) (w 0x1fd41828792804f 0x137c4248cdf102e 0x2f41be812b0c4a 0x89c013814d1b8a)) (q (w 0xbc01c801906aa 0x49402180b3006a 0x5146c140278032 0xb0c0ee8aac805f) (w 0x27a403a800f06aa 0x1fd4092825301c2 0xd40138d830032 0x5240a3800a804f))))))))) (q (q (q (q (q (q (q (q (w 0x8040b581b88067 0x2d405e80c2806b 0x99c01a81508087 0xd61948027001e) (w 0x142a03dc1dd06e5 0x64092818d00ea 0x2ce3768905004e 0x360c007823707bd)) (q (w 0x6401a80b30ade 0x2fe18f831a806b 0x2fc2ca813d04f5 0x640598193006a) (w 0x10cc01e4035804e 0x9ea01ec00f04ce 0xf6c05940bf800e 0x9c01a803d017e))) (q (q (w 0x17a47e140198032 0x734114402783b6 0x6401381db0ade 0xa2447d4027801e) (w 0x108418e800b075e 0xe340dc8aad0666 0x8341ce835d0806 0x89c0ed82a305d6)) (q (w 0x2c2108aac806b 0xd2c1138035068a 0x640ed8027006b 0xbac65d4027801e) (w 0x10ec1c9843d0056 0x89c2b78a2b0b0e 0x9c0ed81cd041a 0x76c114800f0032)))) (q (q (q (w 0x76c01a800f0032 0xe8a00cc00f0032 0x2bb44da4027864e 0x73437686330e36) (w 0xd65d987f48057 0x1d6c0098041029d 0xd41568a5f0976 0x1054376872d120a)) (q (w 0x6400785a50766 0x4c5af865e8027 0x5422f847d104a 0xe3404f822702f6) (w 0xd4c09182b5059e 0x642b782c90372 0x4e0e6820d001e 0x2a7426f812d021d))) (q (q (w 0x2a7200ac87d0a4a 0x4401ac87d025a 0x1f6c0098cdf002a 0x6e41a981230776) (w 0x640e6856f0592 0x297a009c20d001e 0xed43fa80e1011e 0x68c2c680af104a)) (q (w 0x15bc007800703ba 0x12c738403d839a 0x6401e80130326 0x7342b780a68027) (w 0xf60078013024a 0x1060e6856f0681 0x1f6c66f80150021 0x49401e804107be))))) (q (q (q (q (w 0x4600780130486 0xc406285e10231 0x165465483df15ea 0x3b433c80110326) (w 0x15bc16481b90026 0x6400781cd041a 0x241412487e48023 0x197c17d86ed140e)) (q (w 0xc242a5857f094a 0xd1c13381b907e2 0x3154429882502f6 0x284c1b281310272) (w 0xbd412d829d016e 0x6403c8447082e 0x922009c011001e 0x4b439a4015805a))) (q (q (w 0x5600a87e908ce 0x1fd2016c3f10539 0x99c016403d8302 0x2092016c011001e) (w 0x6ec61180c3002a 0x1f6c03a8cdf0452 0x96c1408a131532 0x441a38307049a)) (q (w 0x40a00ac02d0026 0xb60dc823500ea 0x440078267053a 0xf2009c013002a) (w 0x111c00940158502 0x52400540138022 0x308c021801e807b 0x3340c680750516)))) (q (q (q (w 0x494376875b120a 0x249c1c38f76803f 0x4947f2875b003e 0x7e10b8cdf068e) (w 0x4943768739163d 0x4c01983df003e 0x116c04340138032 0xaca00fc2170b2a)) (q (w 0x1b9c0dd83f1002a 0x165200ac2530cc6 0x99c65d8015019e 0x4c004801f0ade) (w 0x3c00c801100f6 0x7e10b83da802b 0x64008807b0026 0x7c00a4041801e))) (q (q (w 0x64008807b0026 0x1042234013801e 0x5e2008c0130022 0x1b41018aad0112) (w 0x18bc09583b3015a 0xf1c30d82070c92 0x8540b283890906 0x3c00c85a703a2)) (q (w 0x2bd403a802a8027 0x6e41068203155a 0x4c1e783e7041a 0x88c1c5806f0826) (w 0x9f410b835306ce 0x169c0e882270022 0x8340dc8215076a 0x6e419e800f0032)))))) (q (q (q (q (q (w 0x2041114013841a 0x44009850b05ea 0x4e007801300f6 0x1924095899d079d) (w 0x2d405e837d040e 0x90c1aa816506a6 0x3c0e88019042a 0x8340dc833d0022)) (q (w 0x74407e40158026 0xa6c11181b900a6 0x9a200fc00f0716 0x7c0d98297005a) (w 0x9f400c821707be 0x4400a8013001e 0x39c4007801500f6 0x292009c019042e))) (q (q (w 0x12144128cdf006a 0x89c1d2800b008a 0x6d413287db088e 0xb4400880190026) (w 0x196c4174015801e 0x3f42bf865f09be 0xcc0298141071e 0xdbc00783e906a6)) (q (w 0x2f4092845f0bf2 0xb44007401f874a 0x640098015003e 0x79427540158022) (w 0x17e400a8d831952 0x4410b801302b6 0x4600c81d30032 0x76c556807d0451)))) (q (q (q (w 0x3e008800f0032 0x3c3fa807f01dd 0x13a43a34011840a 0x64c10d875b0f9a) (w 0x165c0868cf91ca6 0xd8a009c8250cf2 0x33aa00ac0110ada 0x20f200cc32b0356)) (q (w 0x211441c88411b66 0x7e38287590fea 0x55a015c00f002a 0x64009815910a6) (w 0x2dc0b7832d0cf2 0x6e40038a130162 0xd8421b841705ea 0x20e4729805c800f))) (q (q (w 0x56409c822f0fea 0xb40558012805b 0x33e400c81930316 0x2dc12086d30d22) (w 0xbd40dc82810162 0x1c1f9837b082e 0x1e00780110056 0x4631980470319)) (q (w 0x1f92009c07f11ed 0x81414e402b881e 0x1b1c1b28839112a 0x1c14473881704ee) (w 0x1c00788450056 0x1832003c0071ce2 0x38c31486d7047a 0x19a001c97f0006))))) (q (q (q (q (w 0x1eec412802d8662 0x106c33f8e1c8067 0x98450b89df038a 0x4201ac70511ce) (w 0x1fc008c6ed120a 0x10e2dc800f0083 0xb82022c7f51072 0x6c2023c28505fe)) (q (w 0x8242b0868b1762 0x4405180dd0422 0x1c143ac863311ea 0x1a440e180470f0a) (w 0x11e007807f0da6 0x7cc108868d1e45 0x23dc47a80a301ba 0x15dc36987850c66))) (q (q (w 0x12e38287590386 0x11c079883f00fe 0x11e41c800f0bd6 0x14e00380450fea) (w 0xca02ec5b90081 0x24143198bb301a6 0x10c0dc807f0dda 0x1c0298419001e)) (q (w 0x158402540338ada 0x18ec2f5807f0022 0xcc41c800f0087 0x1672019c00700a6) (w 0x97c00b83d903e6 0x1fd200bc857010a 0x8e468940338066 0x23dc47a839103e2)))) (q (q (q (w 0xb9c142807f0bd6 0x1fd407081c305ca 0x3c369869104a6 0x1e01980071072) (w 0x7c0b58679004d 0x21142078816803f 0x1c0078045003e 0x1c14473825c803f)) (q (w 0xad409180208067 0x7c003867b02d6 0x203402c800e8043 0x303c0af404b8042) (w 0x2ecc0c680d905ba 0x1c240e082570c66 0x1b4c3c286ed120a 0x3c14771898c80a7))) (q (q (w 0x1a44029826100ee 0x158c38286d311ce 0x12c60a8c0d0d6a 0x16e400382af001e) (w 0x111a010c021101a 0x860038021040a 0x82025c0d91319 0x9a010c00f00ba)) (q (w 0x843fa402782d6 0x8440de813e8043 0xcc12f86330412 0x3c03f870511ce) (w 0x69415b4053855e 0x1eec09485010fa2 0x3340698ee3104a 0x24143198bb3031a))))))) (q (q (q (q (q (q (w 0x12c78240598dda 0x3054606805904ae 0x19dc0298027101a 0x7c00382af008e) (w 0x20c400786d30d22 0x10c02340278042 0x3c0138021003e 0x4c7ef401f8fea)) (q (w 0x64c33d89be8027 0x1fd400780130043 0x205a009c007003e 0x3f7c0e18e630722) (w 0x3c369869104a6 0x1fd400380130042 0xa72009c015003e 0x384031401582d6))) (q (q (w 0x39c40db801503fa 0x2412986ed0e5a 0x4c00f87f5000e 0x3c04a8007801e) (w 0x4941dc800e8027 0x7e01587ee802b 0x97a010c25705c9 0xe6c41240278352)) (q (w 0x38410e88248057 0x141c09340438c66 0x11e0158633019a 0x10c025c039102d) (w 0x98416e861080a7 0x4e42af820508be 0x198c47c8b0f1d9a 0x1f1202cc6d30f0a)))) (q (q (q (w 0x33400780590202 0xdc41428f0080b3 0x212437c8c0f14ae 0x9bc1398059105e) (w 0x1e140c68027024a 0x37448286ff11f2 0x1bb433186d301a6 0x16e42b8800f0c66)) (q (w 0x4c02980470056 0x9e007807f0086 0x21140848217102d 0xae007807f001e) (w 0x25f422883ff0885 0x27dc31486270d1e 0x98413a827105ba 0x4e4102845f0066))) (q (q (w 0x1c6c109810106ea 0x3c33188f90dda 0x1f1440b8103019a 0x36442088451092) (w 0x18cc0fd80dd01a6 0x6340928bb3104a 0x1fc00786ed120a 0x3c01380130056)) (q (w 0x2c01f8ee28057 0x137c27680f1121a 0x1f142b88a2d0c3e 0x105409c848101a6) (w 0x1f1406685eb0202 0x1f041e2403381a6 0xfac4178e5f0886 0x19bc1378032807f))))) (q (q (q (q (w 0x1bb4466800f060a 0xfc02586c10f22 0x2ecc38d85711092 0x18cc06e80d9001e) (w 0x1bb4482818d024a 0x10e4bf82608067 0x209400782c10065 0x15bc37689051766)) (q (w 0x3c009802b00fe 0x3ebc5f04013804e 0x4c3fa4027905e 0x117406680c08027) (w 0xae22989210ce2 0xe340ea820f0371 0xce17982f905ea 0x14f2023c02b1021))) (q (q (w 0x344404404b84ee 0xbda029c81100fe 0x11c0294059872e 0x3c009803b0096) (w 0x12e0e98047908a 0x5f401a8255002d 0x198c47c80a10ac2 0x1ae40e58042802f)) (q (w 0x183a021c273181a 0x1c2c31384ed013a 0x21242b98a2d1e02 0x1b4c3c286ed119a) (w 0x9bc13980330502 0xee429e80cd024a 0x16e403f85711242 0xfa019c00f0e86)))) (q (q (q (w 0x14e03f83eb07aa 0x3b643e283110c3d 0x137c7fc405d9092 0x14cc02f82fb0c86) (w 0x101c11080cb0b02 0x178c03481e30286 0x107408081b90762 0x14c109800b00ba)) (q (w 0x15c42f58849145a 0x233438d89051456 0x1b043c886ff0dda 0xee40508125019a) (w 0x14f413786631242 0x19457884b1001e 0x10a029c0330ade 0x3ee416f80df061a))) (q (q (w 0x23e44248841104a 0x14f4029807f0cc6 0x24841dc80a10e86 0x12c2f582d50066) (w 0x3c00980470ae2 0x10e3a180128067 0x14e3148627091d 0x1b240dc8a3b1db1)) (q (w 0x16417d838d00a6 0x4944668a2d00e2 0xee43768573019a 0x212420c80911242) (w 0x4c2b6800f00fe 0x10c019804b008e 0x262c137801680a7 0xee4490883f106e)))))) (q (q (q (q (q (w 0xa00bc66300fe 0x95442b808b0782 0x9bc139817d006a 0x20e4420898b0ac2) (w 0x24841dc80a1002e 0x1bfc2f582d500fe 0x3c36987850cc6 0xcc023801300a6)) (q (w 0x4ea001c0430096 0x1241df8025013e 0x114c64f845d07ea 0x94c004859502aa) (w 0x1c6c009c1250a1a 0x38400789e90dda 0x5ca00bc00304a6 0x158c305849908a2))) (q (q (w 0xefc345868d0ea2 0x4cc09b878514be 0x27a436984671466 0x3c03f80171016) (w 0x16e4001825301c2 0x1fd410b8a6f033e 0x2fda00bc5710006 0x241403f88110026)) (q (w 0x92009c6ed0e36 0x6ec59185c70312 0xa0422782e7168a 0x51422080db04a2) (w 0x360c3fa80090326 0x1b9c3fa80e10026 0x3c00182530cc6 0x1fd407080268027)))) (q (q (q (w 0x2412986ed0e5a 0x2ae42268172804b 0x1fc52f83fd09c6 0x21242338a3308d2) (w 0x1cb4482882f108a 0x92013c6ed0e72 0x67c00b80030026 0x38401340138006)) (q (w 0x6e200bc2530fea 0x7f2012c19307a6 0x51406d81ff0442 0x2440b8d830426) (w 0x4e00780030026 0x19e40c984450049 0x5c00188171112 0x67c00780030026))) (q (q (w 0x26fc01240138006 0x19ec0c98e23021a 0xc40b80178852 0x4e001819f0026) (w 0x49400780610005 0x1042003c013000e 0x151c00140138646 0xd5c1594003800e)) (q (w 0x4941b64007841e 0x3c36e818d019a 0x96007807f0006 0xebc0dc85a310e1) (w 0x15a420c86470b52 0xce490800e804f 0xb3c2e585cf0371 0xe74006845703aa))))) (q (q (q (q (w 0x24a41cc83b70fae 0xc15180ed0ad2 0xd651a8024801b 0x10e00789f91241) (w 0xd665480351952 0x11fc007807f0035 0xec021401b908a 0x10cc0dc4043806a)) (q (w 0x11fc09c84d4808f 0xdea024c0030176 0x75c28e404b8442 0x6840dc814b080a) (w 0xd4220814502b6 0x10d2029c0030ad2 0x2c0298da70762 0x24001856906fe))) (q (q (w 0xd4128835f0086 0x402c0e180d680a7 0xec3fa800f00a6 0x388c06781150852) (w 0x193a029c0350086 0xd3c14083cb05f6 0x394c3fa800f00a6 0x454128803b0012)) (q (w 0xd40218e23019e 0xa40bf8222806b 0xc2b4847f0f9e 0x3342998e5c8087) (w 0x3840194053832a 0x5fc0054059904a 0xd44fa847f0172 0x14c3bf405d8006)))) (q (q (q (w 0x6a029c003001e 0x16400f401b8006 0x3b433e805d001e 0x1760218058803f) (w 0xeca02fc40b07c5 0x9c018847b083e 0x13ec224805f0016 0x2c3c412805d0fe6)) (q (w 0x15a402181070792 0x7c33b80350006 0x16d42ff402781da 0x186c4268639036a) (w 0x74430824301aa 0x7d4469842b00d6 0x39c00580eb02a6 0x19dc01a800308fe))) (q (q (w 0x1fd200ec0ed074e 0x9c00e805d80b2 0x17dc350401d803e 0x19f400182a3006a) (w 0xd945038850803f 0xbec18a81b9075a 0x7c005844b1476 0x3b400e83c3087e)) (q (w 0x3a00ec0350006 0x7e02e88450056 0x15a401484250015 0x5741c540278006) (w 0xa3422b81b50366 0x4c07280e90756 0xd400786a10646 0x20c00680030546)))))))) (q (q (q (q (q (q (w 0x3d2006c01f0006 0x10440640138006 0x104413401f8fca 0x5400387d08057) (w 0x16e40088c470372 0x1fc0078ec1120a 0x33409589790056 0x140401687ed0066)) (q (w 0x4c33b8003006a 0x3c2dc801d001a 0x397a003c7f500b2 0x6ec17386e311a2) (w 0x6e414085a313ae 0xf8c2d4861707ea 0x98c00583b509a2 0x13c0148425019a))) (q (q (w 0xc2b48419001e 0x1c006800f0152 0x26436a400d8fea 0x9cc41c80118386) (w 0x281c34880d904de 0xc1436980330cde 0x1fd4001800f1092 0x342dc800f003e)) (q (w 0x39c40018001000e 0x2e401e80488003 0x19dc001803513ea 0x3c00d80a8800f) (w 0x3400380a8801b 0x109c2a54007801e 0x1f3c111811702c2 0xd44fa847f0172)))) (q (q (q (w 0x152006c0030522 0x341ad8223114e 0xd44fa80b90f9e 0x15ac148836f0a1a) (w 0x400380590006 0xfac72f40078fea 0xcc0668105076a 0x1c1446880350a02)) (q (w 0x1640038001001e 0xc06340078fea 0xfa006c7f5001e 0x1c1406e80d911a2) (w 0x241449084b100fe 0x342b8800f1d82 0x1fd400780a90002 0x3601086328003))) (q (q (w 0x1a440018011001d 0x9cc00680d91072 0xc143378a5704de 0x1b0437b88171092) (w 0x400786d30d22 0x92000c7f5000e 0x673880010eee 0x1e07583cd0185)) (q (w 0xcac0f38d470135 0x1cc01a81ab0242 0xec00780030072 0x41c2f08c810002) (w 0x85c1e4800d8016 0xe42b4805b0086 0x6e2008c0030002 0xdec02b80511f16))))) (q (q (q (q (w 0x5244538161085e 0xc23f80070016 0x40d5800f0426 0x2afc0004007806a) (w 0x10bc0dc4013806a 0x40018149002b 0x6c11880468037 0xc007810d07a6)) (q (w 0x7601a80010356 0xdc00c82510f05 0x12c00d88c91392 0x3dc0058149085e) (w 0x40d5803b0006 0x32040494019806a 0x5ec1bd8619048e 0x6ac00780030596))) (q (q (w 0x401a8031000a 0x320406d84308037 0x5ec00d86190462 0x6ac001800f0596) (w 0xd401880050002 0x6c09280a48037 0xec00388250032 0x44000800f0426)) (q (w 0x6400d81451b06 0x44003800f0426 0x21844d880d4800f 0x2c02984c70062) (w 0x39c01c817f108a 0x1c001800908fe 0x2601a80010356 0xc153808d06f1)))) (q (q (q (w 0x4841f785b08017 0x3c0f480230406 0x46000803b006a 0x6e400883cb0861) (w 0x6ac00280311192 0x62002c0350002 0x10bc005c0050016 0x46000800306c2)) (q (w 0x401d800900b9 0x7e4cd80968037 0x1c009802f0021 0x6c00b801b0012) (w 0xa0452940098002 0xcfc1e882b505f6 0x20943fa86630dce 0x4c001856b009a))) (q (q (w 0x1c01a81ab0012 0x10bc00580010076 0x1c2b58013009a 0x401d80090006) (w 0xa0400f82e28017 0x6dc1e8886f05f6 0xd40d58003001e 0x10ca008c0010076)) (q (w 0x6400880050462 0x198c373800b0292 0x209400782130fea 0x1c2b58013009a) (w 0x401d80090006 0x1433d801c800b 0x32002c0010012 0x16c10b837f004e)))))) (q (q (w 0x400180390ad2 0x1e000803b008a 0x27a409283610029 0x1fc07080010006) (w 0xec3fa8253001e 0x360c12889c90002 0xe0008035000e 0x1400183f7001d)) (w 0xc01c80008007 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2570397 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4061,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z1872,(R (R Z2909 u88 88) u119 119)⟩,⟨(R u72 Z329 72),Z1235,Z2103,Z3318⟩,⟨Z596,Z1399,Z2259,Z3620⟩,⟨Z723,Z1540,Z2630,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,(R u34 Z1918 34),(R Z2962 u123 123)⟩,⟨(R u1 Z417 1),Z1273,(R u98 Z2151 98),Z3460⟩,⟨Z616,Z1429,Z2306,Z3703⟩,⟨(R u48 Z793 48),(R (R Z1653 u88 88) u95 95),Z2679,Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4161 u62 62) u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3092 u59 59)⟩,⟨Z455,(R u82 Z1319 82),Z2197,Z3521⟩,⟨Z652,Z1452,Z2362,Z3758⟩,⟨Z934,(R u39 Z1765 39),(R (R Z2724 u55 55) u61 61),Z3937⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z1155 u31 31) u55 55),Z2065,(R Z3122 u123 123)⟩,⟨(R u15 Z531 15),(R (R Z1363 u31 31) u59 59),(R u48 Z2224 48),Z3575⟩,⟨Z702,(R Z1498 u125 125),Z2499,Z3794⟩,⟨(R Z964 u81 81),(R u98 Z1826 98),Z2789,(R (R Z4033 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z1888,Z2920⟩,⟨(R u72 Z384 72),Z1247,(R Z2114 u97 97),Z3324⟩,⟨Z600,Z1404,(R Z2271 u112 112),Z3637⟩,⟨(R u15 Z735 15),(R Z1551 u126 126),(R Z2644 u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1064,(R u98 Z1937 98),Z2969⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),(R u98 Z2158 98),Z3465⟩,⟨(R u15 Z620 15),Z1436,(R Z2323 u125 125),Z3719⟩,⟨(R u72 Z817 72),(R (R Z1657 u88 88) u95 95),Z2690,Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4167 u62 62) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2011,Z3109⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),Z2203,Z3540⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨(R Z940 u17 17),Z1781,(R (R Z2747 u119 119) u125 125),Z3945⟩⟩,⟨⟨Z283,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2077,Z3264⟩,⟨Z546,Z1369,(R u48 Z2230 48),Z3589⟩,⟨Z707,Z1502,Z2525,Z3805⟩,⟨(R Z969 u81 81),(R u98 Z1836 98),(R (R Z2805 u114 114) u126 126),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4075,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R (R Z1901 u97 97) u103 103),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u72 Z397 72),(R Z1259 u17 17),(R u34 Z2119 34),Z3333⟩,⟨Z607,Z1413,Z2283,Z3661⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1623,Z2652,Z3858⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4153,(R u72 Z172 72),(R u72 Z172 72)⟩,(R Z1071 u81 81),(R u98 Z1944 98),Z2995⟩,⟨(R u65 Z440 65),(R u18 Z1290 18),Z2170,Z3491⟩,⟨(R u15 Z630 15),Z1440,(R Z2328 u125 125),Z3726⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1739 98),(R Z2694 u114 114),Z3923⟩⟩,⟨⟨(R u65 Z227 65),(R Z1126 u88 88),(R u39 Z2017 39),Z3113⟩,⟨(R u15 Z517 15),(R u82 Z1334 82),Z2211,Z3546⟩,⟨(R Z668 u79 79),Z1478,(R u48 Z2446 48),Z3773⟩,⟨Z950,(R (R Z1795 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3955⟩⟩,⟨⟨Z293,Z1186,(R Z2088 u33 33),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z558,(R (R Z1389 u95 95) u123 123),(R u48 Z2240 48),Z3602⟩,⟨Z715,(R Z1525 u62 62),Z2594,Z3813⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R Z2881 u55 55),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1048 u17 17),(R u34 Z1910 34),Z2958⟩,⟨(R (R u72 Z403 72) u88 88),Z1265,(R u34 Z2131 34),Z3341⟩,⟨Z612,Z1425,(R (R Z2299 u47 47) u61 61),Z3684⟩,⟨(R u48 (R u15 Z781 15) 48),Z1644,(R Z2670 u50 50),Z3864⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4157 u62 62) u126 126),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u18 Z1077 18),Z1955,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u65 Z447 65),(R u18 Z1302 18),(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨(R u15 Z634 15),Z1444,(R u48 Z2333 48),Z3739⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1752 39),Z2700,Z3930⟩⟩,⟨⟨(R u65 Z237 65),Z1141,(R u72 Z2053 72),(R Z3118 u123 123)⟩,⟨(R u15 Z524 15),Z1344,(R Z2220 u123 123),Z3560⟩,⟨Z694,(R Z1494 u95 95),(R u48 (R Z2458 u47 47) 48),Z3789⟩,⟨Z960,(R u34 Z1802 34),(R (R Z2778 u50 50) u62 62),Z3959⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1197,Z2094,(R u127 Z3297 127)⟩,⟨Z565,(R (R Z1393 u95 95) u123 123),Z2252,Z3616⟩,⟨Z719,Z1529,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 Z999 82),(R u39 Z1855 39),Z2899,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4062,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1021 u88 88),(R Z1877 u33 33),(R (R Z2910 u88 88) u119 119)⟩,⟨(R u72 Z332 72),Z1236,Z2106,Z3319⟩,⟨Z597,Z1400,Z2265,Z3632⟩,⟨(R u15 Z725 15),(R Z1548 u126 126),Z2636,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1274,(R u98 Z2152 98),Z3462⟩,⟨Z617,Z1430,Z2313,Z3704⟩,⟨(R u48 Z796 48),(R (R Z1654 u88 88) u95 95),Z2680,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3093 u59 59)⟩,⟨Z486,(R u82 Z1322 82),Z2198,Z3524⟩,⟨Z653,Z1453,Z2364,Z3759⟩,⟨Z935,Z1766,(R (R Z2726 u55 55) u61 61),Z3938⟩⟩,⟨⟨(R u72 Z276 72),Z1167,Z2067,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z536,(R (R Z1364 u31 31) u59 59),Z2226,Z3577⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3800⟩,⟨(R Z965 u81 81),(R u98 Z1827 98),Z2795,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4069,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1032,Z1898,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u72 Z386 72),Z1248,(R Z2115 u97 97),Z3325⟩,⟨Z601,Z1406,(R Z2275 u112 112),Z3639⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1552 u126 126),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,(R u98 Z1938 98),(R (R Z2990 u50 50) u62 62)⟩,⟨(R u1 Z426 1),(R Z1285 u81 81),(R u98 Z2160 98),Z3467⟩,⟨(R u15 Z621 15),Z1437,(R Z2325 u125 125),Z3721⟩,⟨(R u72 Z820 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3885⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1119 82),(R u48 (R u39 Z2013 39) 48),Z3110⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),Z2205,Z3542⟩,⟨(R Z665 u79 79),(R (R Z1470 u31 31) u61 61),(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨(R Z941 u17 17),Z1782,(R (R Z2748 u119 119) u125 125),Z3946⟩⟩,⟨⟨(R u72 Z287 72),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2080,(R u63 Z3269 63)⟩,⟨Z547,Z1370,Z2233,Z3591⟩,⟨Z711,Z1503,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3806⟩,⟨Z970,(R u98 Z1837 98),Z2859,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4076,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R (R Z1904 u97 97) u103 103),Z2946⟩,⟨(R (R u72 Z400 72) u88 88),(R Z1260 u17 17),(R u34 Z2122 34),Z3335⟩,⟨Z608,Z1421,Z2285,Z3668⟩,⟨Z777,(R Z1629 u31 31),Z2654,Z3860⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4154,(R u72 Z173 72),(R u72 Z173 72)⟩,(R Z1072 u81 81),(R u98 Z1948 98),Z3001⟩,⟨(R u65 Z441 65),(R u18 Z1293 18),Z2172,Z3493⟩,⟨(R u15 Z631 15),Z1441,Z2329,Z3733⟩,⟨(R u82 Z906 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2696 u114 114),Z3924⟩⟩,⟨⟨(R u65 Z231 65),Z1129,(R u48 (R u39 Z2019 39) 48),Z3114⟩,⟨(R u15 Z518 15),Z1337,Z2214,Z3547⟩,⟨(R Z670 u79 79),Z1479,(R u48 Z2448 48),Z3774⟩,⟨Z951,Z1799,Z2753,Z3956⟩⟩,⟨⟨(R Z298 u66 66),Z1187,(R Z2089 u33 33),(R u63 Z3273 63)⟩,⟨(R Z559 u79 79),(R (R Z1390 u95 95) u123 123),(R u48 Z2241 48),Z3603⟩,⟨Z716,(R Z1526 u62 62),Z2598,Z3816⟩,⟨(R u18 Z983 18),Z1850,(R Z2883 u55 55),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R (R u72 Z404 72) u88 88),Z1267,(R u34 Z2134 34),Z3424⟩,⟨Z613,Z1426,(R (R Z2300 u47 47) u61 61),Z3686⟩,⟨(R u15 Z783 15),Z1645,(R Z2671 u50 50),Z3866⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4158,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u18 Z1081 18),(R u39 Z1962 39),Z3071⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨Z643,Z1445,(R u48 Z2342 48),Z3745⟩,⟨Z917,Z1754,Z2710,Z3934⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1151 u31 31) u55 55),(R u72 Z2056 72),(R Z3119 u123 123)⟩,⟨(R u15 Z525 15),Z1349,(R Z2221 u123 123),Z3561⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),(R u48 (R Z2459 u47 47) 48),Z3791⟩,⟨Z961,(R u34 Z1810 34),(R (R Z2779 u50 50) u62 62),(R (R Z3960 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z317 15),Z1200,Z2096,(R u127 Z3299 127)⟩,⟨Z593,Z1394,Z2253,Z3617⟩,⟨Z720,Z1532,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1000 82),(R u39 Z1866 39),(R Z2906 u119 119),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1886,(R Z2911 u88 88)⟩,⟨(R (R Z352 u79 79) u103 103),Z1239,Z2109,Z3321⟩,⟨Z598,Z1401,Z2269,Z3633⟩,⟨(R u15 Z726 15),(R Z1549 u126 126),(R (R Z2641 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4123 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1059,(R u98 Z1932 98),Z2965⟩,⟨(R u1 Z421 1),Z1277,(R u98 Z2154 98),Z3463⟩,⟨Z618,Z1432,Z2315,Z3706⟩,⟨(R u72 Z814 72),(R Z1655 u95 95),Z2681,Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4164 u62 62) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3094 u59 59)⟩,⟨Z497,(R u82 Z1323 82),Z2200,Z3536⟩,⟨Z654,Z1455,(R (R Z2376 u112 112) u126 126),Z3760⟩,⟨Z936,(R Z1770 u33 33),Z2733,(R (R Z3939 u62 62) u126 126)⟩⟩,⟨⟨Z281,(R (R Z1176 u88 88) u95 95),Z2070,(R u127 Z3251 127)⟩,⟨Z541,(R (R Z1366 u31 31) u59 59),(R u48 Z2228 48),Z3578⟩,⟨Z704,Z1500,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3801⟩,⟨(R Z966 u81 81),(R u98 Z1828 98),(R (R Z2801 u114 114) u126 126),Z4035⟩⟩⟩,⟨⟨⟨⟨Z88,Z4073,Z88,Z88⟩,Z1037,(R (R Z1899 u97 97) u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨(R u72 Z388 72),Z1251,(R Z2116 u97 97),Z3327⟩,⟨Z605,Z1407,Z2276,Z3641⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1606,(R (R Z2646 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,(R u98 Z1942 98),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u65 Z434 65),(R Z1286 u81 81),(R u98 Z2161 98),Z3488⟩,⟨(R u15 Z622 15),Z1438,(R Z2326 u125 125),Z3722⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),Z2692,Z3886⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1120 82),(R u39 Z2014 39),Z3111⟩,⟨Z512,(R u82 Z1331 82),Z2207,Z3543⟩,⟨(R Z666 u79 79),(R (R Z1471 u31 31) u61 61),(R u127 Z2420 127),Z3764⟩,⟨Z948,Z1792,(R (R Z2750 u119 119) u125 125),Z3950⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z1181 u95 95) u119 119),Z2083,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z548,Z1381,(R u48 Z2235 48),Z3595⟩,⟨Z713,Z1512,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3809⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),Z2878,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u17 17),Z1905,Z2947⟩,⟨(R u72 Z401 72),Z1262,(R u34 Z2125 34),Z3337⟩,⟨Z610,Z1423,Z2294,Z3670⟩,⟨(R u15 Z778 15),(R Z1630 u31 31),Z2655,Z3861⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,(R Z1074 u81 81),(R u98 Z1949 98),Z3007⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2174,Z3495⟩,⟨(R u15 Z632 15),Z1442,(R u48 Z2330 48),Z3735⟩,⟨(R u82 Z907 82),Z1746,(R Z2697 u114 114),Z3925⟩⟩,⟨⟨(R u65 Z232 65),Z1130,(R u48 Z2025 48),Z3115⟩,⟨(R u15 Z519 15),Z1341,(R Z2217 u123 123),Z3553⟩,⟨Z671,Z1481,(R u48 Z2453 48),Z3786⟩,⟨Z952,(R u34 Z1800 34),Z2756,Z3957⟩⟩,⟨⟨Z300,Z1189,Z2091,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R Z560 u79 79),(R Z1391 u123 123),(R u48 Z2242 48),Z3613⟩,⟨Z717,Z1527,(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u18 Z985 18),Z1852,(R Z2884 u55 55),(R (R Z4049 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4119,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R (R u72 Z405 72) u88 88),Z1268,(R u98 Z2145 98),Z3445⟩,⟨Z614,Z1427,(R (R Z2302 u47 47) u61 61),Z3688⟩,⟨(R u48 (R u15 Z784 15) 48),Z1648,(R Z2673 u50 50),Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4159,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u39 Z1965 39),Z3085⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z650,Z1446,(R u48 Z2344 48),Z3749⟩,⟨Z922,(R u39 Z1763 39),(R (R Z2721 u55 55) u61 61),Z3935⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1153 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),(R Z3120 u123 123)⟩,⟨(R u15 Z529 15),Z1355,(R Z2222 u123 123),Z3572⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),(R u48 (R Z2460 u47 47) 48),Z3792⟩,⟨Z962,(R u34 Z1811 34),Z2782,Z4018⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z1205 u8 8),Z2097,(R (R Z3316 u112 112) u126 126)⟩,⟨Z594,Z1395,Z2257,Z3618⟩,⟨Z721,Z1534,Z2623,Z3830⟩,⟨(R u82 Z1010 82),(R u39 Z1867 39),(R (R Z2907 u88 88) u119 119),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4064 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z1887,Z2912⟩,⟨(R u72 Z381 72),Z1242,(R Z2112 u97 97),Z3323⟩,⟨Z599,Z1403,(R Z2270 u112 112),Z3635⟩,⟨(R u15 Z729 15),(R Z1550 u126 126),(R (R Z2642 u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,(R u98 Z1936 98),Z2968⟩,⟨(R u1 Z423 1),Z1280,(R u98 Z2157 98),Z3464⟩,⟨(R u15 Z619 15),Z1433,Z2317,Z3716⟩,⟨Z815,(R (R Z1656 u88 88) u95 95),Z2682,Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4166 u62 62) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3096 u59 59)⟩,⟨Z498,(R u82 Z1325 82),Z2201,Z3539⟩,⟨Z663,Z1464,(R (R Z2378 u112 112) u126 126),Z3761⟩,⟨Z937,Z1780,Z2745,Z3944⟩⟩,⟨⟨Z282,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2076,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),(R u48 Z2229 48),Z3579⟩,⟨Z705,Z1501,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3803⟩,⟨(R Z967 u81 81),(R u98 Z1829 98),(R (R Z2804 u114 114) u126 126),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R (R Z1900 u97 97) u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨(R u72 Z394 72),(R Z1256 u17 17),Z2117,Z3328⟩,⟨Z606,Z1412,Z2281,Z3644⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1617,Z2647,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4132 u62 62) u126 126),Z139,Z139⟩,(R Z1070 u81 81),(R u98 Z1943 98),Z2994⟩,⟨(R u65 Z437 65),Z1288,(R u98 Z2163 98),Z3489⟩,⟨Z628,Z1439,(R Z2327 u125 125),Z3724⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2693,Z3918⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1121 82),(R u48 (R u39 Z2016 39) 48),Z3112⟩,⟨(R u15 Z513 15),(R u82 Z1332 82),Z2209,Z3545⟩,⟨(R Z667 u79 79),(R (R Z1473 u31 31) u61 61),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3765⟩,⟨Z949,(R (R Z1794 u97 97) u103 103),(R Z2751 u125 125),Z3951⟩⟩,⟨⟨(R u72 Z289 72),Z1184,(R Z2086 u33 33),(R u63 Z3271 63)⟩,⟨Z554,(R Z1388 u95 95),(R u48 Z2236 48),Z3596⟩,⟨Z714,Z1514,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3810⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R Z2880 u55 55),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4078 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u17 17),(R u34 Z1906 34),Z2948⟩,⟨(R (R u72 Z402 72) u88 88),Z1264,(R u34 Z2128 34),Z3339⟩,⟨Z611,Z1424,(R (R Z2297 u47 47) u61 61),Z3680⟩,⟨(R u15 Z780 15),(R Z1631 u31 31),Z2656,Z3863⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4156,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1076,(R u98 Z1950 98),(R (R Z3016 u114 114) u126 126)⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),Z2179,Z3496⟩,⟨(R u15 Z633 15),Z1443,(R u48 Z2331 48),Z3738⟩,⟨(R u82 Z910 82),(R u39 Z1751 39),(R Z2699 u114 114),Z3929⟩⟩,⟨⟨(R u65 Z233 65),Z1135,(R u48 Z2028 48),Z3117⟩,⟨Z522,Z1343,(R Z2219 u123 123),Z3559⟩,⟨Z681,Z1490,(R u48 (R Z2456 u47 47) 48),Z3787⟩,⟨Z953,(R u34 Z1801 34),Z2757,Z3958⟩⟩,⟨⟨(R u15 Z314 15),Z1191,Z2093,(R u127 Z3295 127)⟩,⟨(R Z564 u79 79),(R (R Z1392 u95 95) u123 123),Z2247,Z3614⟩,⟨Z718,Z1528,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u82 Z998 82),(R u39 Z1854 39),Z2897,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z406,Z1271,(R u98 Z2148 98),Z3452⟩,⟨Z615,Z1428,Z2303,Z3697⟩,⟨(R u48 (R u15 Z787 15) 48),Z1651,Z2678,Z3875⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,(R u18 Z1087 18),(R u39 Z1971 39),Z3091⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z651,Z1447,(R Z2354 u62 62),Z3756⟩,⟨Z926,(R u39 Z1764 39),(R (R Z2722 u55 55) u61 61),Z3936⟩⟩,⟨⟨Z244,(R (R Z1154 u31 31) u55 55),Z2064,(R Z3121 u123 123)⟩,⟨(R u15 Z530 15),(R Z1362 u31 31),Z2223,Z3574⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),Z2488,Z3793⟩,⟨Z963,(R u34 Z1813 34),Z2783,Z4032⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1208 u8 8),Z2102,Z3317⟩,⟨Z595,Z1398,Z2258,Z3619⟩,⟨Z722,Z1538,Z2624,Z3831⟩,⟨(R u82 Z1011 82),(R u39 Z1868 39),(R (R Z2908 u88 88) u119 119),Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
